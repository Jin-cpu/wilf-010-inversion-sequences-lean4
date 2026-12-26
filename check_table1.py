"""Verify the numerical entries in Yıldırım's Table 1 against the local census.
The core checks need Python 3.10+. Passing --pdf additionally needs PyMuPDF.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from csv import DictReader

ROOT = Path(__file__).resolve().parent
SOURCE_HASH = "fd11ec3730ab97499d4346cce647b761c35c74d712e4d2048977e2d6ea7d030f"


def census():
    rows = {}
    for line in (ROOT / "census.txt").read_text(encoding="ascii").splitlines():
        if " | " not in line:
            continue
        pats, vals = line.split(" | ")
        for p in pats.split():
            assert p not in rows
            rows[p] = list(map(int, vals.split()))
    assert len(rows) == 60 and all(len(v) == 12 for v in rows.values())
    return rows


def source_rows(path):
    import pymupdf
    raw = Path(path).read_bytes()
    print("Source SHA-256", sha256(raw).hexdigest())
    if sha256(raw).hexdigest() != SOURCE_HASH:
        print("This source file differs from the edition used for the comparison.")
    rows = {}
    with pymupdf.open(stream=raw, filetype="pdf") as doc:
        assert len(doc) == 11
        assert "10.15672/hujms.1785478" in doc[0].get_text()
        assert "may be Wilf-equivalent" in doc[8].get_text()
        for i in [9, 10]:
            text = doc[i].get_text().split("References")[0]
            for p, vals in re.findall(r"^([0-3] [0-3] [0-3] [0-3])\s*\n([0-9, ]+)$", text, re.M):
                key = p.replace(" ", "")
                assert key not in rows
                rows[key] = (1677+i, list(map(int, vals.strip().split(","))))
    assert len(rows) == 57
    return rows


def verify(pdf=None):
    local = census()
    known, present = {}, set()
    with (ROOT / "table1.tsv").open(encoding="utf-8", newline="") as f:
        for row in DictReader(f, delimiter="\t"):
            p = row["pattern"]
            n = int(row["published_through"])
            assert p not in present and p in local
            present.add(p)
            values = [int(row["n"+str(i)]) for i in range(1, 13)]
            assert values == local[p], p
            if n:
                known[p] = (int(row["page"]), values[:n])
            else:
                assert not row["page"]
    assert present == set(local)
    if pdf:
        extracted = source_rows(pdf)
        assert extracted == known, (set(extracted) ^ set(known),
                                    [p for p in known if extracted.get(p) != known[p]])
    assert Counter(len(seq) for _,seq in known.values()) == {10: 35, 11: 18, 12: 4}
    assert set(local) - set(known) == {"1022", "1032", "1203"}
    assert known["3012"] == known["3201"] == (1687, local["3012"][:11])
    assert sum(len(seq) for _,seq in known.values()) == 596
    print("57 rows, 596 published counts, complete agreement.")
    print("35 rows through n=10, 18 through n=11, 4 through n=12.")
    print("Additional patterns: 1022, 1032, 1203. Extended table: 60 x 12 = 720 counts.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pdf", type=Path, help="Yıldırım (2026), DOI 10.15672/hujms.1785478")
    verify(ap.parse_args().pdf)
