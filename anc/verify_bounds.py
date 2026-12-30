"""Standalone certificate verifier. Python 3, exact integers, no optimizer."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if not (ROOT / "Pruefung").is_dir():
    ROOT = ROOT.parents[1]


def require(test, where):
    if not test:
        raise ValueError(where)


def verify(n, a, b, expected):
    # Reverse words are traversed in preorder. The stack generates the
    # required children independently of the certificate.
    pending, nodes, branches, terms, depth = [(0,)], 0, 0, 0, 0
    with (ROOT / "Pruefung" / ("baum%d.txt" % n)).open(encoding="ascii") as src:
        title = "BGT %d %d" % (n, a) + ("/%d" % b if b != 1 else "")
        require(src.readline().strip() == title, "header")
        for line in src:
            require(pending, "trailing row")
            w = pending.pop()
            nodes += 1
            depth = max(depth, len(w))
            sign, ds, *raw = line.split()
            d = int(ds)
            require(sign in ("+", "-") and d > 0 and len(raw) % 2 == 0, w)
            useful = [[] for _ in w]
            for j in range(0, len(raw), 2):
                k, i = divmod(int(raw[j]), n)
                q = int(raw[j+1])
                require(0 <= k < len(w) and q >= 0, (w, k, i, q))
                useful[k].append((i, b*q))
                terms += 1

            # Back-substitute one cut at a time. c holds the coefficients
            # of the post-cut heights and at the end those of the initial loads.
            r, c = [a*d] * n, [0] * n
            for k, winner in enumerate(w):
                c[winner] = 0    # resetting erases the later dependence
                if k == 0:
                    c[winner] -= b*d
                for i, weight in useful[k]:
                    c[i] += weight
                    c[winner] -= weight
                for i in range(n):
                    r[i] += c[i]  # pre-cut = previous post-cut + rates
            require(min(r) >= 0, ("negative rate coefficient", w))
            if n == 7:
                require(any(r[i] > 0 for i in w), ("strictness", w))
            if sign == "-":
                require(min(c) >= 0, ("negative initial coefficient", w))
            else:
                branches += 1
                for i in reversed(range(min(n, max(w)+2))):
                    pending.append(w+(i,))
    require(not pending, "truncated tree")
    require((nodes, branches, terms, depth) == expected, "statistics")
    print(n, "slots:", nodes, "nodes,", branches, "branches,", terms,
          "weighted comparisons, depth", depth)


def witness(r, word, unique, goal):
    h = [0]*len(r)
    for t, label in enumerate(word, 1):
        h = [x+y for x, y in zip(h, r)]
        j = ord(label)-ord('A')
        m = max(h)
        require(0 <= j < len(r) and h[j] == m, (t, h, j))
        require(not unique or h.count(m) == 1, ("tie", t))
        require(t == len(word) or m <= 2*sum(r) or not unique, ("early", t))
        h[j] = 0
    require((t, m, sum(r)) == goal, "witness")
    print("Step", t, "peak", m, "sum", sum(r))


if __name__ == "__main__":
    witness((11685,3187,2656,2274,1925,797,422,423),
            "AAABACADAEABACADABAEACAFABDACAEABADACABAEADACABAHAGAFEADCBA",
            True, (59, 46740, 23369))
    witness((855,285,228,190,30,30,30,30),
            "AAABACADABACADABACADABACADABACADABACADABACAHABADACABAGAFEADCBA",
            False, (62, 3420, 1678))
    require(46740 > 2*23369 and 3420*839 == 1710*1678, "scaling")
    verify(7, 2, 1, (27104, 3884, 112323, 33))
    verify(8, 1710, 839, (191250, 23964, 856355, 41))
