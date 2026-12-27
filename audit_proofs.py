"""Compare the shipped Lean sources, replay logs and axiom reports.

Run python -B audit_proofs.py from a clean copy. This validates the recorded
run. To build and replay the proofs again, use python -B lean/check.py --replay.
"""
from pathlib import Path
from csv import DictReader
from zipfile import ZipFile
import subprocess
import sys
import re

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE/'evidence'
LEAN = HERE/'lean'


def table(name):
    with (EVIDENCE/name).open(encoding='utf8', newline='') as f:
        return list(DictReader(f,delimiter='\t'))


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    plan = subprocess.check_output([sys.executable,'-B','check.py','--plan'],
                                   cwd=LEAN, timeout=60).decode('utf8').splitlines()
    modules = plan[2].split()
    status = (EVIDENCE/'status.txt').read_text(encoding='utf8').splitlines()
    assert status[0] == plan[0].split()[-1]
    assert len(modules) == len(set(modules)) == 109 and modules[-1] == 'Wilf'
    assert status[1].startswith('PASS 109 targets, 223 axiom reports, replay=True')
    assert (LEAN/'lean-toolchain').read_text().strip().endswith('v4.36.0')
    steps = [(m,k) for m in modules for k in (('build',) if m=='Wilf' else ('build','replay'))]
    run = table('run.tsv')
    assert len(steps) == 217 and steps == [(x['module'],x['operation']) for x in run]
    found = {}
    with ZipFile(EVIDENCE/'module-logs.zip') as z:
        assert z.testzip() is None and len(z.namelist()) == len(steps)
        for r in run:
            m,k = r['module'],r['operation']
            assert r['exit']=='0' and 0<float(r['MiB'])<=4096 and 0<float(r['seconds'])<=360
            log = z.read(f'{m}.{k}.log').decode('utf8').replace('\r\n','\n')
            assert 'status=OK exit=0' in log and 'limit=4096MB' in log
            if k=='replay':
                assert 'replaying '+m+'\n' in log
            else:
                assert 'Built '+m+' ' in log and 'Build completed successfully' in log
                assert not re.search(r'(?im)^(?:warning|error):|\bsorryAx\b',log)
                for decl,lst in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
                    axioms = sorted(a.strip() for a in lst.split(',') if a.strip())
                    assert decl not in found or found[decl] == axioms
                    found[decl] = axioms
                for decl in re.findall(r"'([^']+)' does not depend on any axioms",log):
                    assert decl not in found or not found[decl]
                    found[decl] = []
    reports = table('axioms.tsv')
    assert len(found)==len(reports)==223
    assert {r['declaration']:sorted(r['axioms'].split(', ')) if r['axioms'] else []
            for r in reports}==found
    assert {a for group in found.values() for a in group} == {'propext','Classical.choice','Quot.sound'}
    queries = set(re.findall(r'^#print axioms (\S+)',(LEAN/'Wilf.lean').read_text(encoding='utf8'),re.M))
    assert len(queries)==27 and queries<=set(found)
    print(plan[0])
    print('Recorded run verified: 109 builds, 108 replays and 217 logs.')
    print('223 distinct declarations including all 27 entry-point queries.')
    print('Axiom union: Classical.choice, Quot.sound, propext.')
    print('Peak MiB:',max(float(r['MiB']) for r in run),'Longest step (s):',max(float(r['seconds']) for r in run))


if __name__=='__main__':
    main()
