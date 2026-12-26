"""Independent streaming census of 010 avoidance and the pair 3012, 3201."""
from collections import Counter
from itertools import combinations
import sys


def extend(words):
    for w in words:
        # x makes 010 exactly if an earlier x is followed by a larger value.
        bad = set()
        high = -1
        for x in reversed(w):
            if x < high:
                bad.add(x)
            else:
                high = x
        for x in range(len(w) + 1):
            if x not in bad:
                yield w + (x,)


def flags(w):
    """Bits 1 and 2 mean contains 3012 and contains 3201, respectively."""
    found = 0
    high = 2
    for i in range(len(w) - 3):
        h = w[i]
        if h <= high:
            continue
        # A larger earlier record can replace any nonrecord first letter.
        high = h
        low = [v for v in w[i+1:] if v < h]
        for x, y, z in combinations(low, 3):
            if x < y < z:
                found |= 1
            elif y < z < x:
                found |= 2
            if found == 3:
                return found
    return found


def count(n):
    words = iter([()])
    for _ in range(n):
        words = extend(words)
    c = Counter(map(flags, words))
    return tuple(c[i] for i in range(4))


if __name__ == "__main__":
    end = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print("n total010 neither only3012 only3201 both avoid3012 avoid3201")
    for n in range(1, end + 1):
        a, b, c, d = count(n)
        print(n, a+b+c+d, a, b, c, d, a+c, a+b, flush=True)
