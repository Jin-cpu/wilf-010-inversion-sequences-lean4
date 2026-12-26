"""Read back the actual manuscript PDFs. Optional dependency: PyMuPDF."""
from pathlib import Path
from csv import DictReader
import sys, json, re
import pymupdf

def check(root):
    with (root/'classes.tsv').open(encoding='utf8',newline='') as f:
        data=list(DictReader(f,delimiter='\t'))
    records={r['pattern']:tuple(int(r[x]) for x in ('avoid12','once10','twice10'))
             for r in data if int(r['avoid12'])!=6890723}
    assert len(records)==60
    pages={}
    for stem,n in [('manuscript',12),('wilf010',10)]:
        with pymupdf.open(root/(stem+'.pdf')) as doc:
            assert len(doc)==n
            assert [l.get('uri') for p in doc for l in p.get_links()]==['https://doi.org/10.15672/hujms.1785478']
            assert all(abs(p.rect.width-595.28)<2 and abs(p.rect.height-841.89)<2 for p in doc)
            t=[p.get_text(sort=True) for p in doc]
            assert all('\ufffd' not in z and len(z)>300 for z in t)
            pages[stem]=t
            for i,z in enumerate(t,1):
                s=' '.join(z.split())
                assert s.endswith(f'{i} / {n}') or s.endswith(f'{i:02d} / {n}')
            print(stem,'pages',n,'A4, numbered, article DOI link present')
    en=pages['manuscript']
    intro=' '.join(en[0].split())
    text1='Our independent enumeration confirms that all 596 numerical entries in the 57 rows of Table 1 of Yıldırım (2026) are accurate.'
    text2='We complement Table 1 by including three omitted patterns and resolve the six open pairs.'
    assert text1+' '+text2 in intro
    assert '1022, 1032 and 1203' in intro
    assert 'to the best of our knowledge' in ' '.join(en[1].split())
    def num(s):return int(s.replace(',',''))
    x={}
    for line in en[-1].splitlines():
        cols=line.split()
        if len(cols)==8 and re.fullmatch(r'[0-3]{4}',cols[0]):
            for i in [0,4]:
                assert cols[i] not in x
                x[cols[i]]=tuple(map(num,cols[i+1:i+4]))
    assert records==x
    z=pages['wilf010'][5].split('15 元类')[0]
    y={}
    for line in z.splitlines():
        if re.match(r'^\s*[0-3]{4}\s',line):
            items=re.findall(r'([0-3]{4}(?: / [0-3]{4})?)\s+([0-9,]+)',line)
            assert len(items)==2
            for label,value in items:
                for p in label.split(' / '):
                    assert p not in y
                    y[p]=num(value)
    assert y=={p:t[0] for p,t in records.items()}
    print('PDF read-back passed for 60 x 3 English cells and all 60 Chinese avoidance values.')
    print('Acknowledgment, requested sentence, added patterns and priority qualifier present.')
    tex=(root/'manuscript.tex').read_text(encoding='utf8')
    assert text2 in tex and 'to the best of our knowledge' in tex
    assert tex.count('{')==tex.count('}') and tex.count('$')%2==0
    assert tex.count(r'\[')==tex.count(r'\]')
    env=[]
    for typ,v in re.findall(r'\\(begin|end)\{([a-zA-Z*]+)\}',tex):
        if typ=='begin':env.append(v)
        else:assert env.pop()==v
    assert not env
    tab={p:(num(a),num(b),num(c)) for p,a,b,c in re.findall(
        r'\\texttt\{([0-3]{4})\} & ([0-9,]+) & ([0-9,]+) & ([0-9,]+)',tex)}
    assert tab==records
    print('LaTeX structural and 60-row appendix checks passed. PDF typeset from HTML.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    check(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent)
