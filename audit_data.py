"""Cross-check the Lean source tables, TSV files and offline reader.

This script checks transcription. It is not a substitute for compiling Lean.
"""
from pathlib import Path
from csv import DictReader
import json
import re
from itertools import product
from collections import defaultdict, Counter

from check_table1 import census, verify
from occurrences import PATTERNS

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean" / "Wilf"


def read(path):
    return path.read_text(encoding="utf8")


def records(stem):
    with (ROOT/(stem+".tsv")).open(encoding="utf8",newline="") as stream:
        data = list(DictReader(stream,delimiter="\t"))
    assert len(data)==75
    result = {row["pattern"]:row for row in data}
    assert sorted(result) == list(PATTERNS)
    return result


def classes(data):
    blocks=defaultdict(list)
    for p in PATTERNS:
        blocks[data[p]].append(p)
    return {p:"/".join(group) for group in blocks.values() for p in group}


def lean_rows(stem):
    template=r'⟨⟨([0-3],[0-3],[0-3],[0-3])⟩,\[([⟨⟩,0-3]*)\],([0-9,]+)⟩'
    for p,rest,args in re.findall(template,read(LEAN/(stem+".lean"))):
        group = [p.replace(",","")]+[v.replace(",","") for v in re.findall("⟨([0-3,]+)⟩",rest)]
        yield group,list(map(int,args.split(",")))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
    lower=census()
    redundant=list(map(int,read(ROOT/"census.txt").split("=>")[1].splitlines()[0].split()))
    assert len(redundant)==12
    values = {p:[1]+lower.get(p,redundant) for p in PATTERNS}
    htab = {p:list(map(int,r["coefficients_from_zero"].split(",")))
            for p,r in records("hist10").items()}
    classes_tab=records("classes")
    plain=classes({p:v[-1] for p,v in values.items()})
    strong=classes({p:tuple(v) for p,v in htab.items()})
    assert Counter(len(s.split("/")) for s in set(plain.values()))=={15:1,2:8,1:44}
    assert Counter(len(s.split("/")) for s in set(strong.values()))=={15:1,2:2,1:56}
    reader=read(ROOT/"explore.html")
    obj=json.loads(re.search(r'<script id="records" type="application/json">(.+?)</script>',reader).group(1))
    assert sorted(obj)==list(PATTERNS)
    for p in PATTERNS:
        t=classes_tab[p]
        assert t["ordinary_class"]==plain[p] and t["strong_class"]==strong[p]
        assert [int(t[f"avoid{n}"]) for n in range(10,13)]==values[p][10:]
        h=htab[p]+[0,0]
        assert [int(t[name]) for name in ("once10","twice10","score10")]==[h[1],h[2],2*h[1]+h[2]]
        assert obj[p]["a"]==values[p] and obj[p]["h"][10]==htab[p]
        assert [sum(a) for a in obj[p]["h"]]==[1]+redundant[:10]
        assert [a[0] for a in obj[p]["h"]]==values[p][:11]
    ordinary_rows=list(lean_rows("Table"))
    assert len(ordinary_rows)==53
    assert {"/".join(g) for g, _ in ordinary_rows}==set(plain.values())
    for g,args in ordinary_rows:
        assert all([values[p][12]]==args for p in g)
    vectors = read(LEAN/"Data.lean").split("rows.zip ",1)[1].split("\n\ndef Accurate",1)[0]
    assert json.loads(vectors)==[values[g[0]] for g,_ in ordinary_rows]
    dist_rows=list(lean_rows("StrongTable"))
    assert len(dist_rows)==59
    assert {"/".join(g) for g,_ in dist_rows}==set(strong.values())
    raw = "\n".join(read(p) for p in sorted(LEAN.glob("Dist*.lean")))
    listed = re.findall(r'^def hist([0-3]{4}) : List Nat := (\[[0-9,]+\])$',raw,re.M)
    assert len(listed)==59
    polys={p:json.loads(a) for p,a in listed}
    for g,args in dist_rows:
        assert all((htab[p]+[0,0])[1:3]==args for p in g)
        assert all(polys[g[0]]==htab[p] for p in g)
    for p,q in product(PATTERNS,repeat=2):
        a,b=obj[p],obj[q]
        assert (a["a"]==b["a"])==(a["a"][12]==b["a"][12])==(plain[p]==plain[q])
        assert (a["h"]==b["h"])==(strong[p]==strong[q])
    print("OK: all 75 patterns, 975 avoidance counts, 75 complete n=10 histograms.")
    print("OK: Lean tables, offline reader, TSV files, all 5625 ordered pairs.")


if __name__=="__main__":
    main()
