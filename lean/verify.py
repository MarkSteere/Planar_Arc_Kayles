"""Run after lake build with lake env python3 -I -B verify.py
Add --quick to omit the longer kernel replay.
"""
from pathlib import Path
from hashlib import sha256
import os,subprocess,sys

def run(*args):
    print('+',' '.join(args),flush=True)
    subprocess.run(args,check=True)

def main():
    if sys.argv[1:] not in ([],['--quick']):
        raise SystemExit(__doc__)
    os.chdir(Path(__file__).resolve().parent)
    for line in Path('SHA256SUMS').read_text().splitlines():
        digest,filename=line.split('  ',1)
        if sha256(Path(filename).read_bytes()).hexdigest()!=digest:
            raise ValueError('File changed since release: '+filename)
    print('Release digests passed.',flush=True)
    run(sys.executable,'-I','-B','review/check_sources.py')
    run(sys.executable,'-I','-B','review/check_target7.py')
    flags=['lean','-j1','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true']
    for f in ['review/Statement7.lean','review/Audit7.lean']:
        run(*flags,f)
    if '--quick' not in sys.argv:
        run(*flags,'--run','review/Replay7.lean')
    print('All requested checks passed.')

if __name__=='__main__':main()
