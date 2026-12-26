"""Consistency checks for the finite classification. Run from any directory."""
from itertools import combinations, permutations
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

import classify
import direct
import bijections


def reference(n):
    """Use the defining bijection with permutations, no forbidden extension scheme."""
    counts = Counter()
    total = 0
    for perm in permutations(range(n)):
        w = tuple(sum(y > x for y in perm[:j]) for j, x in enumerate(perm))
        if any(a == c < b for a, b, c in combinations(w, 3)):
            continue
        total += 1
        counts.update(bijections.forbidden(w))
    return total, counts


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    root = Path(__file__).resolve().parent
    output = StringIO()
    with redirect_stdout(output):
        vectors = classify.classify(12)
    assert output.getvalue() == (root / 'census.txt').read_text(encoding="ascii")
    assert len(vectors) == 60 and len({v[-1] for v in vectors.values()}) == 52
    assert next(i for i in range(13) if vectors["3012"][i] != vectors["3201"][i]) == 12
    # Compare the complete human-readable table to the DP output.
    html = (root / 'wilf010.html').read_text(encoding="utf8")
    data = re.findall(r'<tr><td><code>([0-3 /]+)</code></td><td>([0-9,]+)</td>', html)
    listed = {p: int(v.replace(',', '')) for labels, v in data for p in labels.split(' / ')}
    assert len(data) == 52 and listed == {p: v[-1] for p, v in vectors.items()}
    print("DP and printed table agree.")
    for n in range(9):
        total, counts = reference(n)
        assert all(v[n] == total - counts[p] for p, v in vectors.items())
        assert sum(direct.count(n)) == total
    print("Independent permutation test through n=8 passed.")
    for n in range(13):
        a, b, c, d = direct.count(n)
        assert (a+c, a+b) == (vectors["3012"][n], vectors["3201"][n])
    assert a+b+c+d > max(v[-1] for v in vectors.values())
    print("Direct check through n=12 passed.", a+b+c+d, a+c, a+b)
    for n in range(10):
        bijections.verify(n)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
