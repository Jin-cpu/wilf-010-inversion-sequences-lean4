"""An independent explanation of the discrepancy 6 - 3 at length 12.

Standard library only. Run without flags to check all reduced profiles.
With --test N, also apply the pairing to all relevant words through length N.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby
import argparse

# A profile records the numbers of lower runs in the nonempty gaps and
# the numbers of distinct lower values strictly below the respective records.
NEGATIVE = ((1, 4), (4, 4))
POSITIVE = ((4, 1), (4, 4))
NEG_WORD = (1, 2, 4, 3, 4)
POS_WORD = (2, 4, 1, 4, 3)


def lower_bound(s, c):
    r = len(s)
    return max(c[i] + len(set(c[:i+1])) + 1 + sum(s[i:]) + (r-i-1)
               for i in range(r))


def profiles(n):
    for m in range(3, n-2):
        for d in range(3, m+1):
            for r in range(1, min(d, n-m-2)+1):
                for cuts in combinations(range(1, m), r-1):
                    s = tuple(b-a for a, b in zip((0,)+cuts, cuts+(m,)))
                    for prefix in combinations_with_replacement(range(1, d+1), r-1):
                        c = prefix + (d,)
                        if lower_bound(s, c) <= n:
                            yield s, c


def reduced_words(s, c):
    group = tuple(i for i, length in enumerate(s) for _ in range(length))
    m, d = len(group), c[-1]

    def build(w, seen, forbidden):
        j = len(w)
        if len(seen) + m-j < d:
            return
        if j == m:
            yield w
            return
        if j and group[j] != group[j-1]:
            forbidden = seen   # a record interrupts all earlier lower values
        for x in range(1, c[group[j]]+1):
            if x in forbidden or (j and x == w[-1]):
                continue
            # Closing a smaller letter later would create 010.
            yield from build(w+(x,), seen | {x}, forbidden | {t for t in seen if t < x})
    yield from build((), set(), set())


def cell(w, bounds):
    """1 for a 3012 occurrence, 2 for a 3201 occurrence, 3 for both."""
    a = b = False
    for i, j, k in combinations(range(len(w)), 3):
        x, y, z = w[i], w[j], w[k]
        a |= x < y < z <= bounds[i]
        b |= y < z < x
    return int(a) + 2*int(b)


@lru_cache(None)
def split(s, c):
    bounds = tuple(x for size, x in zip(s, c) for _ in range(size))
    parts = ([], [], [], [])
    for w in reduced_words(s, c):
        parts[cell(w, bounds)].append(w)
    return parts


def report(n):
    tally = Counter()
    errors = {}
    for s, c in profiles(n):
        parts = split(s, c)
        size = sum(map(len, parts))
        if not size:
            continue
        tally["profiles"] += 1
        tally["words"] += size
        gap = len(parts[2])-len(parts[1])
        if gap:
            errors[s, c] = tuple(map(len, parts))
    print(f"n <= {n:2}: {tally['profiles']:3} feasible reduced profiles, "
          f"{tally['words']:4} reduced fillings, {len(errors)} unbalanced")
    return tally, errors


def exceptional(sign, h):
    if sign == 1:
        return (0,)*5 + (5, 2, 4, 1, 4, h, 3)
    return (0,)*5 + (5, 1, h, 2, 4, 3, 4)


def check():
    for n, expected in zip(range(8, 13), [(5, 15), (15, 51), (36, 179),
                                            (82, 633), (184, 2292)]):
        tally, errors = report(n)
        assert (tally["profiles"], tally["words"]) == expected
        if n < 12:
            assert not errors
    assert errors == {NEGATIVE: (3, 10, 9, 10), POSITIVE: (3, 9, 10, 10)}
    assert POS_WORD in split(*POSITIVE)[2] and NEG_WORD in split(*NEGATIVE)[1]
    assert lower_bound(*POSITIVE) == lower_bound(*NEGATIVE) == 12
    print("Cells (neither, only 3012, only 3201, both)")
    for (s, c), vals in errors.items():
        print(f"  s={s} c={c} -> {vals}, lifts {2+s[0]}")
    print("Avoidance difference: 6*(10-9) + 3*(9-10) = 3.")


@lru_cache(None)
def pairing(s, c):
    """Lexicographic matching of the two one-sided cells, after reservations."""
    _, x, y, _ = split(s, c)
    if (s, c) == NEGATIVE:
        x = [w for w in x if w != NEG_WORD]
    if (s, c) == POSITIVE:
        y = [w for w in y if w != POS_WORD]
    assert len(x) == len(y)
    return {**dict(zip(x, y)), **dict(zip(y, x))}


def partner(w):
    """Involution on clean inversion sequences of length <=12.

    It swaps the two one-sided cells except for three explicitly fixed
    words, and fixes the intersection and the complement of the union.
    """
    if len(w) > 12:
        raise ValueError("The reduced pairing is proved only for n <= 12.")
    high = -1
    gaps = []
    for j, x in enumerate(w):
        if x >= high:
            high = x
        else:
            if w[j-1] == high:
                gaps.append((high, []))
            gaps[-1][1].append(j)
    alphabet = sorted({w[j] for _, gap in gaps for j in gap})
    if len(alphabet) < 3:
        return w
    runs = [tuple(tuple(g) for _, g in groupby(gap, w.__getitem__)) for _, gap in gaps]
    s = tuple(map(len, runs))
    c = tuple(sum(x < h for x in alphabet) for h, _ in gaps)
    indices = [group for block in runs for group in block]
    key = tuple(1+alphabet.index(w[group[0]]) for group in indices)
    if (s, c) == NEGATIVE and key == NEG_WORD:
        h = gaps[1][0]
        assert 5 <= h <= 7 and w == exceptional(-1, h)
        return exceptional(1, h)
    if (s, c) == POSITIVE and key == POS_WORD:
        h = gaps[1][0]
        assert 5 <= h <= 10 and w == exceptional(1, h)
        return exceptional(-1, h) if h <= 7 else w
    target = pairing(s, c).get(key)
    if target is None:
        return w
    result = list(w)
    for group, rank in zip(indices, target):
        for j in group:
            result[j] = alphabet[rank-1]
    return tuple(result)


def test(end):
    # Only the optional stress test imports the independent direct enumerator.
    from direct import extend, flags
    for n in range(1, end+1):
        words = [()]
        for _ in range(n):
            words = extend(words)
        fixed = set()
        checked = 0
        clean = 0
        for w in words:
            clean += 1
            a = flags(w)
            if a not in (1, 2):
                continue
            checked += 1
            v = partner(w)
            if w == v:
                assert a == 2
                fixed.add(w)
            else:
                assert all(0 <= x <= j for j, x in enumerate(v))
                assert not any(x == z < y for x, y, z in combinations(v, 3))
                assert flags(v) == 3-a and partner(v) == w
        assert fixed == ({exceptional(1, h) for h in (8, 9, 10)} if n == 12 else set())
        print(f"n={n}, clean={clean}, one-sided={checked}, unpaired={len(fixed)}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--test", type=int, choices=range(1, 13))
    args = ap.parse_args()
    check()
    if args.test is not None:
        test(args.test)
