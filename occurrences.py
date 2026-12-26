"""Independent positional frequency check for all 75 four-letter patterns.

Every ordered choice of four positions is visited, including overlaps. At n=10
there are 159958 * 210 choices in the clean inversion sequences.
"""
from pathlib import Path
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from csv import DictReader
from direct import extend

ROOT = Path(__file__).resolve().parent


@lru_cache(None)
def normalized(t):
    ordered = sorted(set(t))
    return "".join(str(ordered.index(x)) for x in t)


PATTERNS = tuple(sorted(set(map(normalized, product(range(4), repeat=4)))))


def histograms(n):
    hist = {p: Counter() for p in PATTERNS}
    total = 0
    stream = [()]
    for _ in range(n):
        stream = extend(stream)
    for w in stream:
        total += 1
        hits = Counter(map(normalized, combinations(w, 4)))
        for p, m in hits.items():
            hist[p][m] += 1
    for h in hist.values():
        h[0] = total - sum(h.values())
    return total, hist


def signature(h):
    return 2 * h[1] + h[2]


def power_checks(hist):
    # Vectors store coefficients starting at k=0 and end at the last nonzero k.
    series = {p: tuple(h[k] for k in range(max(h)+1)) for p,h in hist.items()}
    with (ROOT / "hist10.tsv").open(encoding="utf-8", newline="") as f:
        table = {r["pattern"]:tuple(map(int,r["coefficients_from_zero"].split(",")))
                 for r in DictReader(f, delimiter="\t")}
    assert series == table
    order = sorted(set(series.values()), key=lambda h: (len(h),h[::-1]))
    assert len(order) == 59
    assert series["3012"] == (159288,492,160,8,10)
    assert series["3201"] == (159288,492,159,10,9)
    assert series["3021"][3:] == series["3120"][3:] == (9,9)
    # Equal numbers of occurrences, different distributions.
    def summation(a, f):
        return sum(f(i)*x for i,x in enumerate(a))
    def power(a, r):
        return summation(a, lambda i: i**r)
    assert power(series["3012"], 1) == power(series["3201"], 1) == 876
    assert len({summation(a,lambda i: i*(i-1)//2) for a in order}) == 59
    for r in range(2,79):
        assert len({power(a,r) for a in order}) == 59
    # Summation by parts propagates the 79th-power test to every r >= 79.
    for a,b in zip(order,order[1:]):
        delta = 0
        for i in range(len(b)-1,0,-1):
            delta += i**79*(b[i]-(a[i] if i < len(a) else 0))
            assert delta >= 0
        assert delta > 0
    print("All 75 polynomials agree. Distinct positive power sums at r=2..78.")
    print("Verified all 58 adjacent tail inequalities at r=79 and strict totals.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with (ROOT / "classes.tsv").open(encoding="utf-8", newline="") as f:
        tab = {row["pattern"]: row for row in DictReader(f, delimiter="\t")}
    assert tuple(sorted(tab)) == PATTERNS and len(PATTERNS) == 75
    import json, re
    data = (ROOT / "explore.html").read_text(encoding="utf8")
    embedded = json.loads(re.search(r'<script id="records" type="application/json">(.+?)</script>',data).group(1))
    for n in range(11):
        total, hh = histograms(n)
        for p, h in hh.items():
            assert embedded[p]["h"][n] == [h[k] for k in range(max(h)+1)]
        if n <= 9:
            assert hh["3012"] == hh["3201"]
        else:
            assert hh["3012"][2] == 160 and hh["3201"][2] == 159
        print(f"n={n} clean={total} checked", flush=True)
    assert total == 159958
    power_checks(hh)
    groups = defaultdict(list)
    for p, h in hh.items():
        r = tab[p]
        assert [h[0], h[1], h[2], signature(h)] == [
            int(r[k]) for k in ("avoid10", "once10", "twice10", "score10")
        ]
        groups[signature(h)].append(p)
    assert len(groups) == 59
    assert Counter(map(len, groups.values())) == {1: 56, 2: 2, 15: 1}
    assert {tuple(v) for v in groups.values() if len(v) == 2} == {
        ("1011", "1101"), ("2012", "2102")
    }
    assert len({(h[1], h[2]) for h in hh.values()}) == 59
    for v in groups.values():
        assert all(hh[p] == hh[v[0]] for p in v)
        assert all(tab[p]["strong_class"] == "/".join(v) for p in v)
    assert all(len({h[k] for h in hh.values()}) < 59 for k in range(211))
    print("59 classes by full histogram, by the pair (N1,N2), and by 2*N1+N2.")
    print("No single multiplicity suffices at n=10 (independent finite check).")


if __name__ == "__main__":
    main()
