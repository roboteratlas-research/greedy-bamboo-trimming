"""Theorem 1 by integer last-cut times. Python 3, no external dependencies."""
R = (1577, 526, 421, 345, 117, 56, 50, 39, 22)
expected = (1577, 1052, 1684, 2070, 1170, 1344, 2350, 663, 0)
last = [0] * len(R)
hits, min_guard, largest_other = [], None, 0
if sum(R) != 3153 or min(R) <= 0:
    raise ValueError("rates")
for t in range(1, 1056):
    pre = [(t-s)*v for s, v in zip(last, R)]
    top = max(pre)
    if pre.count(top) != 1:
        raise ValueError("tie at", t)
    second = sorted(pre)[-2]
    guard = 4209*(top-second)-(top+second)
    if guard < 0:
        raise ValueError("relative order margin", t)
    if guard == 0 and min_guard is None:
        min_guard = (t,top,second)
    if top > 2*sum(R):
        hits.append((t, top))
        if top != pre[0] or top != 4*R[0]:
            raise ValueError("wrong crossing coordinate")
    else:
        largest_other = max(largest_other, top)
    last[pre.index(top)] = t
    if t == 316 or t == 1055:
        state = tuple((t-s)*v for s, v in zip(last, R))
        if state != expected:
            raise ValueError("state at", t, state)
        print(t, state)
if hits != [(961, 6308)]:
    raise ValueError("unexpected hits", hits)
if min_guard != (30,2105,2104) or largest_other != 4734:
    raise ValueError("guard or largest remaining peak")
print("Earliest tight ordering comparison:", min_guard, "largest non-hit:", largest_other)
print("Unique choices throughout. Hits through step 1055:", hits)
print("Post-cut states agree, giving period", 1055-316)
