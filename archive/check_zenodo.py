"""Audit the Zenodo v1.0.0 ZIP as deposited, with no network access or extraction.

Pass the original Zenodo ZIP as a single argument. No downloaded code is run.
The companion SHA-256 list records the 163 deposit files, including metadata.
"""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import sys

HERE = Path(__file__).resolve().parent
EXPECTED = '1519e1eb91b80d69be2c8f1fcbd571c8cd9d711e4a97dc334008579877d5c703'


def digest(b):
    return sha256(b).hexdigest()


def parse(raw):
    table = {}
    for line in raw.decode('utf8').splitlines():
        h,name = line.split('  ',1)
        assert name not in table
        table[name] = h
    return table


def proof_digest(entries):
    # Same normalization and order as lean/check.py --plan.
    modules = {k[5:-5].replace('/','.'):v for k,v in entries.items()
               if k.startswith('lean/') and k.endswith('.lean')}
    assert len(modules) == 109
    h = sha256()
    def lf(b):
        return b.replace(b'\r\n',b'\n').replace(b'\r',b'\n')
    for key in sorted(modules):
        h.update(key.encode() + b'\n' + lf(modules[key]) + b'\n')
    for s in ('lakefile.toml','lean-toolchain','lake-manifest.json'):
        h.update(lf(entries['lean/'+s]))
    return h.hexdigest()


def audit(archive):
    if not __debug__:
        raise RuntimeError('Run without -O.')
    assert digest(Path(archive).read_bytes()) == EXPECTED, 'Use the original v1.0.0 Zenodo ZIP.'
    with ZipFile(archive) as z:
        assert z.testzip() is None
        files = [s for s in z.namelist() if not s.endswith('/')]
        assert len(files) == 163 and len({s.split('/')[0] for s in files}) == 1
        entries = {s.split('/',1)[1]:z.read(s) for s in files}
    actual = {k:digest(v) for k,v in entries.items()}
    assert actual == parse((HERE/'zenodo-v1.0.0-SHA256SUMS.txt').read_bytes())
    print('Zenodo v1.0.0: ZIP and all 163 deposited file hashes verified.')
    orig = parse(entries['SHA256SUMS.txt'])
    assert len(orig) == 159
    changed = [k for k in orig if actual[k] != orig[k]]
    assert len(changed) == 23
    print('Original embedded manifest: 136 of 159 byte matches.')
    for k in changed:
        raw = entries[k]
        normalized = raw.replace(b'\r\n',b'\n')
        candidates = {normalized, normalized.replace(b'\n',b'\r\n')}
        if orig[k] not in {digest(v) for v in candidates}:
            # Some deposited text may have used mixed newline conventions.
            crlf_info = parse((HERE/'original-endings.txt').read_bytes())
            restored = normalized.split(b'\n')
            for idx in map(int,crlf_info[k].split(',')):
                restored[idx] += b'\r'
            assert digest(b'\n'.join(restored)) == orig[k], k
    print('All 23 mismatches are attributable to line endings alone.')
    sig = proof_digest(entries)
    assert sig == entries['evidence/status.txt'].decode('utf8').splitlines()[0]
    print('109 Lean targets, normalized source SHA-256:',sig)
    print('PASS deposit verification. No new Lean compilation performed.')


if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python -B check_zenodo.py downloaded-zenodo-v1.0.0.zip')
    audit(sys.argv[1])
