"""Validate the delivered PDF text and links against the accompanying tables.
Run with Python 3.10+ and PyMuPDF (tested with the supplied English PDF).
"""
from pathlib import Path
import re
import csv
import sys
import unicodedata
import pymupdf


def integers(txt):
    return tuple(map(int, re.findall(r'-?[0-9]+', txt.replace(',','').replace('−','-'))))


def read(path):
    return path.read_text(encoding='utf8')


def tsv(path):
    with path.open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def check(root):
    data = root
    records = {r['pattern']:r for r in tsv(data/'classes.tsv')}
    target = {k:tuple(int(r[c]) for c in ('avoid12','once10','twice10'))
              for k,r in records.items() if int(r['avoid12'])!=6890723}
    assert len(records)==75 and len(target)==60
    git = 'https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4'
    dois = ('10.23638/DMTCS-21-2-6','10.37236/11603','10.46298/dmtcs.1323','10.37236/10948',
            '10.1515/puma-2015-0016','10.37236/13750','10.5281/zenodo.25649643',
            '10.23638/dmtcs-22-1-23','10.15672/hujms.1785478')
    mail = '220261020419@ncepu.edu.cn'
    with pymupdf.open(root/'manuscript.pdf') as doc:
        assert len(doc)==13 and doc.metadata['author']=='Jing Wang'
        links = [a for p in doc for a in p.get_links()]
        assert {a['uri'] for a in links if a.get('uri')} == {
            git,git+'/releases/tag/v1.2.0','mailto:'+mail,*('https://doi.org/'+d for d in dois)}
        assert all(0<=a.get('page',-1)<len(doc) for a in links if not a.get('uri'))
        fonts={f[0] for p in doc for f in p.get_fonts()}
        assert all(doc.extract_font(i)[3] for i in fonts)
        en=[]
        for i,p in enumerate(doc,1):
            assert abs(p.rect.width-595.28)<1 and abs(p.rect.height-841.89)<1
            t=unicodedata.normalize('NFKC',p.get_text(sort=True))
            assert len(t)>500 and t.strip().splitlines()[-1].strip()==str(i)
            assert '\ufffd' not in t and '??' not in t
            assert all(70<=box[0] and box[2]<526 for box in p.get_text('blocks'))
            en.append(t)
    assert re.findall(r'^\s*\[(\d+)\]', en[-2], re.M) == list('123456789')
    print(f'English PDF: {len(en)} A4 pages, page numbers, embedded fonts, internal links,')
    print(f'{len(dois)} DOIs, GitHub repository, v1.2.0 release, and mailto verified.')
    print('All nine references on page 12; Appendix A on page 13.')
    txt=' '.join(' '.join(en).split())
    for k in ('Jing Wang','North China Electric Power University',mail,
              '2020 Mathematics Subject Classification. 05A05, 05A15.',
              'to the best of our knowledge','Data and code availability',
              'Declaration of generative AI use','v1.2.0','Lean 4.36.0','leanchecker',
              'Zenodo Concept DOI (all versions)', 'left inversion counts',
              '1,239 tuples, 1,055 admit no valid filling', '184 profiles are feasible',
              'almost-bijection between the two avoidance subclasses',
              'ordered pairs of distinct occurrences in the same sequence',
              'Wilf-010-code-data.zip','Callan, Jelínek and Mansour'):
        assert k in txt,k
    ack = ('Our independent enumeration confirms that all 596 numerical entries in the 57 rows '
           'of Table 1 of Yıldırım [9] are accurate. We complement Table 1 by including three '
           'omitted patterns and resolve the six open pairs. The additional patterns are 1022, 1032 and 1203.')
    assert ack in txt and 'example.org' not in txt
    rows = {}
    for line in en[-1].splitlines():
        items=line.split()
        if len(items)==8 and re.fullmatch('[0-3]{4}',items[0]):
            for i in (0,4):
                assert items[i] not in rows
                rows[items[i]]=tuple(int(v.replace(',','')) for v in items[i+1:i+4])
    assert rows==target
    tex=read(root/'manuscript.tex')
    for phrase in (r'0\le j<12', r'R_{wx}(v)=R_w(v)+R_w(xv)\qquad (|v|<4)',
                   r'For $n=0$, the empty sequence', 'fixing the empty sequence',
                   r'\RepositoryURL/releases/tag/v1.2.0', '10.5281/zenodo.25649643'):
        assert phrase in tex, phrase
    source={p:tuple(int(v.replace(',','')) for v in (a,b,c)) for p,a,b,c in
            re.findall(r'\\texttt\{([0-3]{4})\} & ([0-9,]+) & ([0-9,]+) & ([0-9,]+)',tex)}
    assert source==target
    print('Acknowledgment and priority qualifier verified. All 180 appendix values match in TeX and PDF.')
    full_en = '\n'.join(en[:-1])
    pairs = re.findall(r'^\s*([0-3]{4}),\s*([0-3]{4})\s+.*?\s+(Yes|No)\s*$',full_en,re.M)
    assert len(pairs)==8 and len({p for a,b,_ in pairs for p in [a,b]})==16
    for p,q,y in pairs:
        assert records[p]['ordinary_class']==records[q]['ordinary_class']
        assert (records[p]['strong_class']==records[q]['strong_class'])==(y=='Yes')
    joint = [integers(s) for s in full_en.splitlines() if re.fullmatch(r'\s*(?:8|9|10|11|12)(?:\s+[0-9,]+){4}\s*',s)]
    cells_source=read(data/'lean'/'Wilf'/'Cells.lean')
    assert len(joint)==5
    for n,*v in joint:
        assert '('+','.join(map(str,v))+')' in cells_source
    cell_counts = {r['avoided']:[int(r[f]) for f in ['neither','only100','only010','both']]
                   for r in tsv(data/'refinement'/'by-010-100.tsv') if r['n']=='12'}
    newtable=[line.split() for line in full_en.splitlines()
              if re.match(r'^\s*(Absent|Present)\s+(Absent|Present)\s+',line)]
    assert len(newtable)==4
    for i,(s,t,a,b,c) in enumerate(newtable):
        assert 2*(s=='Present')+(t=='Present')==i
        x,y=cell_counts['3012'][i],cell_counts['3201'][i]
        assert integers(' '.join((a,b,c)))==(x,y,x-y)
    assert 'Total 420,395,292 420,395,292 0' in txt
    log=read(data/'evidence'/'checks'/'05_pairing.txt')
    prof=[integers(s) for s in full_en.splitlines() if re.fullmatch(r'\s*(?:8|9|10|11|12)(?:\s+[0-9,]+){3}\s*',s)]
    orig=[tuple(map(int,row)) for row in re.findall(r'n <=\s*(\d+):\s*(\d+) feasible reduced profiles,\s*(\d+) reduced fillings, (\d+) unbalanced',log)]
    assert len(prof)==5 and prof==orig
    exceptional = [tuple(map(int,re.findall(r'\d+',line))) for line in full_en.splitlines() if re.match(r'^\s*\([14],\s*[14]\)\s+',line)]
    assert len(exceptional)==2
    for i,j,u,v,w,z,lifts in exceptional:
        assert f's=({i}, {j}) c=(4, 4) -> ({u}, {v}, {w}, {z}), lifts {lifts}' in log
    split=re.findall(r'^\s*([0-3]{4}),\s*([0-3]{4})\s+\((\d+),\s*(\d+)\)\s+\((\d+),\s*(\d+)\)',full_en,re.M)
    assert len(split)==6
    for p,q,a,b,c,d in split:
        assert tuple(map(int,(a,b,c,d)))==target[p][1:]+target[q][1:]
    print('Six numbered tables match the class data, Lean joint cells, refinement and pairing records.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent)
