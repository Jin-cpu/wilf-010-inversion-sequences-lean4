"""Exact prefix DP. No imports from the bijections or the direct census."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import sys


def standardize(w):
    ranks = {x: i for i, x in enumerate(sorted(set(w)))}
    return ''.join(str(ranks[x]) for x in w)


def contains010(p):
    return any(a == c < b for a, b, c in combinations(p, 3))


def transition_tables(n):
    # In integer B[x][y], bit n*z+t is set iff xyzt has the required pattern.
    tables = {}
    for w in product(range(n), repeat=4):
        p = standardize(w)
        if p not in tables:
            tables[p] = [[0]*n for _ in range(n)]
        x, y, z, t = w
        tables[p][x][y] |= 1 << (n*z + t)
    return tables


def census(n, B):
    # Seen values, forbidden one-letter extensions, forbidden two-letter endings.
    states = {(0, 0, 0): 1}
    digits = (1 << n) - 1

    @lru_cache(None)
    def new_pairs(seen, x):
        result = 0
        while seen:
            low = seen & -seen
            result |= B[low.bit_length()-1][x]
            seen ^= low
        return result

    counts = [1]
    for j in range(n):
        next_states = defaultdict(int)
        total = 0
        for (seen, ban, pairs), freq in states.items():
            available = ((1 << (j+1)) - 1) & ~ban
            total += freq * available.bit_count()
            if j + 1 == n:
                continue
            while available:
                bit = available & -available
                available ^= bit
                x = bit.bit_length() - 1
                # Append x. Earlier smaller values can never reappear.
                bad = ban | (seen & (bit - 1)) | ((pairs >> (n*x)) & digits)
                pre = pairs | new_pairs(seen, x)
                next_states[seen | bit, bad, pre] += freq
        counts.append(total)
        states = next_states
    new_pairs.cache_clear()
    return tuple(counts)


def classify(n=12):
    if n < 4:
        raise ValueError("use n >= 4")
    tables = transition_tables(n)
    groups = defaultdict(list)
    result = {}
    redundant = defaultdict(list)
    for p, B in sorted(tables.items()):
        if contains010(p):
            redundant[census(n, B)].append(p)
            continue
        result[p] = census(n, B)
        groups[result[p]].append(p)
    print("length-4 patterns:", len(tables), "nonredundant:", len(result))
    print("distinct vectors through n =", n, ":", len(groups))
    print("redundant:", sum(map(len, redundant.values())))
    for vec, labels in redundant.items():
        print(" ".join(labels), "=>", *vec[1:])
    vectors = set(groups) | set(redundant)
    print("distinct last coefficients:", len({v[-1] for v in vectors}))
    print("distinct vectors:", len(vectors))
    for seq, pats in sorted(groups.items()):
        print(" ".join(pats), "|", *seq[1:])
    p, q = result['3012'], result['3201']
    diff = next((i for i in range(n+1) if p[i] != q[i]), None)
    if diff is not None:
        print("first difference 3012 / 3201:", diff, p[diff], q[diff])
    return result


if __name__ == "__main__":
    classify(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
