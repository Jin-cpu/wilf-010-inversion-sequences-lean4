"""Check the four rows by occurrence of 010 and 100 (Table 3).

python -B refinement/check_cells.py
python -B refinement/check_cells.py --rust  # independent exhaustive check
"""
from pathlib import Path
from itertools import combinations
from csv import DictReader
import argparse
import os
import subprocess
import tempfile

from conservative import verify

HERE = Path(__file__).resolve().parent
PATS = ('3012', '3201', '3210')
NAMES = ('neither', 'only100', 'only010', 'both')


def occurrence(e, p):
    for v in combinations(e, len(p)):
        ranks = {a:str(i) for i,a in enumerate(sorted(set(v)))}
        if ''.join(ranks[a] for a in v) == p:
            return True
    return False


def examples():
    a,b = (tuple(map(int, word)) for word in ('0003112','0003121'))
    def maxima(w):
        return [(i,x) for i,x in enumerate(w) if x == max(w[:i+1])]
    assert sorted(a) == sorted(b) and maxima(a) == maxima(b)
    assert not occurrence(a,'010') and occurrence(b,'010')
    for h in (8,9,10):
        w = (0,)*5 + (5,2,4,1,4,h,3)
        assert all(0 <= x <= i for i,x in enumerate(w))
        assert not occurrence(w,'010') and occurrence(w,'100')
        assert not occurrence(w,'3012') and occurrence(w,'3201')


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust',action='store_true')
    args = parser.parse_args()
    saved = (HERE/'by-010-100.tsv').read_text(encoding='utf8').splitlines()
    assert saved[0].split('\t') == ['n','avoided',*NAMES]
    computed = verify()
    rows = [saved[0]]
    for n in range(13):
        for p in PATS:
            rows.append('\t'.join(map(str,(n,p,*computed[p][n]))))
    assert rows == saved
    with (HERE.parent/'table1.tsv').open(encoding='utf8',newline='') as f:
        tables = {r['pattern']:r for r in DictReader(f,delimiter='\t')}
    for p in PATS:
        for n in range(1,13):
            assert sum(computed[p][n][:2]) == int(tables[p]['n'+str(n)])
    a,b = computed['3012'][12],computed['3201'][12]
    assert sum(a) == sum(b) == 420395292
    assert tuple(x-y for x,y in zip(a,b)) == (0,3,0,-3)
    examples()
    print('Prefix counts and saved data agree for all 39 rows and 156 cells.')
    print('Checked against position choices through n=8 and the 010 census through n=12.')
    print('Nonconservative example and all three unmatched words checked.')
    for name,x,y in zip(NAMES,a,b):
        print(f'{name:10} {x:12,d} {y:12,d} {x-y:+d}')
    if args.rust:
        with tempfile.TemporaryDirectory() as temp:
            target = Path(temp)/('direct_cells.exe' if os.name=='nt' else 'direct_cells')
            subprocess.run(['rustc','--edition=2021','-O',str(HERE/'direct_cells.rs'),
                            '-o',str(target)],cwd=temp,check=True,timeout=360)
            out = subprocess.check_output([str(target)],cwd=temp,timeout=360)
            assert out.decode('utf8').splitlines() == saved
        print('Independent Rust traversal through all 12! inversion sequences agrees.')
    print('PASS Table 3')


if __name__ == '__main__':
    main()
