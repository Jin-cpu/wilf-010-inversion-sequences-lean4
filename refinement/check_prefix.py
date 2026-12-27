"""Count the two avoidance classes separately, with and without avoiding 010.

Python 3.10+, standard library only. Run python check_prefix.py to check n <= 12.
The state follows the inequalities on the original word, with no tableaux.
"""
from collections import defaultdict
import sys


def count(n, pattern, avoid010, avoid100=False):
    """For a prefix, track all letters already forbidden as its next letter.

    For 3012, pairs[t] is the largest a from a pair a,b with b < t < a,
    or zero by default. For 3201, pairs is the largest b of a descent a>b,
    again with default zero. In both cases an appended t rules out every
    later letter strictly between t and this bound. For 3210, if t < b,
    rule out every letter less than t. Use the OLD pairs.
    """
    if n < 0 or pattern not in ("3012", "3201", "3210"):
        raise ValueError("require n >= 0 and pattern 3012, 3201 or 3210")
    left = pattern == "3012"
    start = (0,) * n if left else 0
    states = {(0, start, 0, 0): 1}
    totals = [1]
    for i in range(n):
        following = defaultdict(int)
        total = 0
        for (high, pairs, forbidden, seen), size in states.items():
            for t in range(i + 1):
                bit = 1 << t
                if forbidden & bit:
                    continue
                total += size
                if i + 1 == n:
                    continue
                bound = pairs[t] if left else pairs
                banned = forbidden
                if pattern == "3210":
                    if bound > t:
                        banned |= bit - 1
                elif bound > t + 1:
                    banned |= (1 << bound) - (2 << t)
                if avoid100 and high > t:
                    # high,t,t would realize 100. It is now illegal to repeat t.
                    banned |= bit
                if avoid010:
                    # An earlier u<t and this t forbid returning to u.
                    banned |= seen & (bit - 1)
                new_seen = ((seen | bit) & ~banned) if avoid010 else 0
                new_pairs = pairs
                if left and high > t + 1:
                    # high is largest, so each new pair (high,t) dominates
                    # all previous witnesses in the interval (t,high).
                    new_pairs = pairs[:t+1] + (high,) * (high-t-1) + pairs[high:]
                elif not left and high > t:
                    new_pairs = max(pairs, t)
                following[max(high, t), new_pairs, banned, new_seen] += size
        totals.append(total)
        states = following
    return totals


def main(n):
    a, b, c, d = [count(n, p, flag) for flag in (False, True)
                  for p in ("3012", "3201")]
    print("n\t3012\t3201\t010+3012\t010+3201\tdelta_avoid010\tdelta_contain010")
    for i, (x,y,u,v) in enumerate(zip(a,b,c,d)):
        print(i, x, y, u, v, u-v, (x-u)-(y-v), sep="\t")
    if a != b or (n >= 12 and (a[12], c[12], d[12]) != (420395292, 6751302, 6751299)):
        raise ArithmeticError("check failed")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 12)
