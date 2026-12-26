"""Optional independent census of every occurrence distribution through 12.

Stream all 010-avoiding inversion sequences. At each prefix, enumerate every
triple of old positions, batching all possible fourth letters in a single
integer. Count overlaps. There are no merges of states and no tests based on
a pattern-specific avoidance recurrence. Uses Python 3.10+, standard library.
"""
from __future__ import annotations
from collections import defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse
import json
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent


def reduce4(letters):
    ranks = {v:str(j) for j,v in enumerate(sorted(set(letters)))}
    return "".join(ranks[v] for v in letters)


def census(n):
    assert 4 <= n <= 12 and comb(n,4) < 2**16
    patterns = sorted(set(map(reduce4,product(range(4),repeat=4))))
    assert len(patterns)==75
    index = {p:i for i,p in enumerate(patterns)}
    # 75 little-endian unsigned 16-bit slots per potential last letter.
    bits = 16*len(patterns)
    group = (1 << bits)-1
    table = {abc:sum(1 << (bits*x+16*index[reduce4(abc+(x,))]) for x in range(n))
             for abc in product(range(n),repeat=3)}
    lookup = table.__getitem__
    hist = [[[0]*(comb(i,4)+1) for p in patterns] for i in range(n+1)]
    count = [0]*(n+1)
    start = monotonic()
    byteorder=sys.byteorder
    big = byteorder == "big"

    def visit(w,counts):
        j=len(w)
        count[j]+=1
        if j==n and count[j]%1000000==0:
            print(f"{count[j]:,} at n={j}, {monotonic()-start:.1f}s",flush=True)
        buf=memoryview(counts.to_bytes(bits//8,byteorder)).cast('H')
        if big:
            buf=buf[::-1]
        for a,k in zip(hist[j],buf):
            a[k]+=1
        if j==n:
            return
        # An appended letter x is forbidden precisely if some old pair x<y
        # has already occurred in this order.
        banned={x for x,y in combinations(w,2) if x<y}
        # Recompute all contributions involving the new position directly.
        increments=sum(map(lookup,combinations(w,3)))
        for x in range(j+1):
            if x not in banned:
                extra=(increments>>(bits*x)) & group
                visit(w+(x,),counts+extra)
    visit((),0)
    all_data={}
    for i,h in enumerate(hist):
        assert all(sum(a)==count[i] for a in h)
        assert sum(k*f for a in h for k,f in enumerate(a)) == comb(i,4)*count[i]
        all_data[str(i)]={p:a[:max(k for k,f in enumerate(a) if f)+1] for p,a in zip(patterns,h)}
        print(f"n={i}  clean={count[i]}  choices={count[i]*comb(i,4)}")
    print(f"elapsed={monotonic()-start:.1f}s")
    return all_data


def compare(data):
    # All comparisons occur after enumeration. No file is used to generate a word.
    import re
    text = (ROOT/"explore.html").read_text(encoding="utf8")
    base = json.loads(re.search(r'<script id="records" type="application/json">(.+?)</script>',text).group(1))
    for s,rows in data.items():
        n=int(s)
        assert rows.keys()==base.keys()
        for p,a in rows.items():
            assert a[0]==base[p]["a"][n],(n,p)
            if n<=10:
                assert a==base[p]["h"][n],(n,p)
        if n>=10:
            group=defaultdict(list)
            for p,a in rows.items():
                group[tuple(a)].append(p)
            assert len(group)==59
    print("All available avoidance counts and all coefficients through n=10 agree.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n",nargs="?",type=int,choices=range(4,13),default=12)
    ap.add_argument("--save",type=Path,help="Write fresh counts as JSON")
    args=ap.parse_args()
    data=census(args.n)
    compare(data)
    if args.save:
        args.save.write_text(json.dumps(data,indent=None,separators=(',',':'))+"\n",encoding="ascii")
    elif args.n==12 and (ROOT/"histograms.json").exists():
        assert data==json.loads((ROOT/"histograms.json").read_text(encoding="ascii"))
        print("All 975 distributions match histograms.json.")


if __name__=="__main__":
    main()
