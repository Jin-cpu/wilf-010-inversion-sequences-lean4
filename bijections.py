"""Executable bijections. No instance tables. Validate both directions directly."""
from itertools import combinations
from functools import lru_cache
import sys
from direct import extend


def segments(w):
    """x A_1 x ... A_{m-1} x R, split around the first value x."""
    x = w[0]
    p = [i for i, y in enumerate(w) if y == x]
    return x, [w[a+1:b] for a, b in zip(p, p[1:])] + [w[p[-1]+1:]]


def reflect(w):
    ans = []
    k = 0
    while k < len(w):
        j = len(w) - 1 - w[::-1].index(w[k])
        ans.extend(reversed(w[k:j+1]))
        k = j+1
    return tuple(ans)


def relabel_segments(w, increasing):
    if len(w) <= 1:
        return w
    x, parts = segments(w)
    labels = iter(sorted({y for y in w if y < x}, reverse=not increasing))
    out = []
    for part in parts:
        out.append(x)
        old = sorted({y for y in part if y < x})
        new = sorted(next(labels) for _ in old)
        renaming = dict(zip(old, new))
        block = tuple(renaming.get(y, y) for y in part)
        out.extend(relabel_segments(block, increasing))
    return tuple(out)


def threshold(w, kind, increasing):
    """Mark positions below the running threshold. Reassign whole runs."""
    high = -1
    runs, fixed = [], []
    for i, y in enumerate(w):
        if y < high:
            if i and w[i-1] == y:
                runs[-1][1] += 1
            else:
                runs.append([i, 1, high, y])
        else:
            if kind == '03':
                if y > 0:
                    high = max(high, y)
            elif kind == '22' and y in fixed:
                high = max(high, y)
            elif kind == '23':
                high = max([high] + [x for x in fixed if x < y])
            elif kind == '32' and any(x > y for x in fixed):
                high = max(high, y)
            fixed.append(y)
    unused = {r[-1] for r in runs}
    assert len(unused) == len(runs)
    out = list(w)
    for i, size, h, _ in runs:
        y = (min if increasing else max)(v for v in unused if v < h)
        unused.remove(y)
        out[i:i+size] = [y] * size
    return tuple(out)


def repeat(w, last):
    seen, out = set(), []
    for y in w:
        if y not in seen:
            out.append(y)
            seen.add(y)
        else:
            out.append(out[-1] if last else max(seen))
    return tuple(out)


def transform(w, p):
    if p in ('1101', '1011', '2012', '2102'):
        return reflect(w)
    if p in ('2021', '2120'):
        return relabel_segments(w, increasing=(p == '2021'))
    if p in ('0211', '0212'):
        return repeat(w, last=(p == '0211'))
    if p in ('0312', '0321'):
        j = next((i for i, x in enumerate(w) if x > 0), len(w))
        return w[:j] + threshold(w[j:], '03', p == '0312')
    return threshold(w, p[:2], increasing=p[-2:] == '01')


@lru_cache(None)
def pattern(t):
    return ''.join(str(sum(a < x for a in set(t))) for x in t)


def forbidden(w):
    return {pattern(t) for t in combinations(w, 4)}


def verify(n):
    pairs = [('1101', '1011'), ('2201', '2210'), ('2301', '2310'),
             ('2021', '2120'), ('2012', '2102'), ('3201', '3210'),
             ('0312', '0321'), ('0211', '0212')]
    layer = iter([()])
    for _ in range(n):
        layer = extend(layer)
    count = total = 0
    for w in layer:
        total += 1
        excluded = forbidden(w)
        for a, b in pairs:
            for p, q in ((a, b), (b, a)):
                if p in excluded:
                    continue
                v = transform(w, p)
                assert len(v) == n and all(0 <= x < i for i, x in enumerate(v, 1))
                assert not any(x == z < y for x,y,z in combinations(v, 3))
                assert q not in forbidden(v), (w, p, v, q)
                assert transform(v, q) == w, (p, w, q, v)
                count += 1
    print(n, "words", total, "directed tests", count, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable assertions")
    for n in range(1 + (int(sys.argv[1]) if len(sys.argv) > 1 else 8)):
        verify(n)
