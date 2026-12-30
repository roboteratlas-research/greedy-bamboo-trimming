"""Recover the small witness from a recorded search hit. Standard Python 3."""
BIG = (990000,330002,264003,216922,73420,35095,31100,24466,13838)
SMALL = (1577,526,421,345,117,56,50,39,22)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def play(r, change=None):
    h = [0]*9
    seen = {tuple(h): 0} if change is None else {}
    winners, cuts, hits = [], [], []
    highest = 0
    for t in range(1, 5001):   # Failure to close is an error, never success.
        h = [v+d for v,d in zip(h,r)]
        m = max(h)
        require(h.count(m) == 1, ("tie", t))
        highest = max(highest, m)
        if m > 2*sum(r):
            hits.append(t)
        i = h.index(m)
        winners.append(i)
        if t == change:
            require(i == ({956:4,960:1}[change]), ("original choice", t))
            if t == 956:
                require((h[0],h[4]) == (3154,3159), "pre-cut heights")
            i = 0
        cuts.append(i)
        h[i] = 0
        if change is not None and t < change:
            continue
        state = tuple(h)
        if state in seen:
            return winners, cuts, (seen[state], t, highest, hits)
        seen[state] = t
    raise ValueError("No cycle confirmed")

def recover(word):
    # At step t, winner i of age p must beat j of age q.
    # Keep the strongest q/p for each ordered pair i,j.
    pairs = {}
    last = [0]*9
    for t,i in enumerate(word,1):
        p = t-last[i]
        for j in range(9):
            if i == j:
                continue
            q = t-last[j]
            oldq,oldp = pairs.get((i,j),(0,1))
            if q*oldp > oldq*p:
                pairs[i,j] = (q,p)
        last[i] = t
    r = [1]*9
    for sweep in range(1,10001):
        old = r.copy()
        for (i,j),(q,p) in sorted(pairs.items()):
            r[i] = max(r[i], q*r[j]//p + 1)
        r[0] = max(r[0], 1 + sum(r[1:]))
        if r == old:
            print("Comparisons, strongest pair constraints, sweeps:",
                  8*len(word), len(pairs), sweep)
            return tuple(r)
    raise ValueError("No fixed point confirmed")

w, _, b = play(BIG)
require(b[:2] == (316,1055) and b[3] == [961], b)
r = recover(w)
require(r == SMALL, r)
print("Recovered rates", r)
for change, expected in [(None,(316,1055,6308,[961])),
                         (956,(1062,1374,4734,[])),
                         (960,(1053,1792,6308,[1698]))]:
    winners, cuts, result = play(r,change)
    if change is None:
        require(winners == w, "the winner word changed")
        require(cuts[955:961] == [4,0,3,2,1,0], "critical cuts")
    require(result == expected,(change,result,expected))
    print("Override, equal post-cut steps, peak, hits:",change,*result)
print("Peak reduction: %.4f percent" % (100*(6308-4734)/6308))
