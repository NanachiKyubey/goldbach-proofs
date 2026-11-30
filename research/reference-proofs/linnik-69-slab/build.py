"""Run from the archive root as: lake env python3 build.py"""
import hashlib, os, subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
source_root=root/'src'
out=root/'build'
env=dict(os.environ, LEAN_PATH=str(out)+os.pathsep+os.environ.get('LEAN_PATH',''))
for line in (root/'lean-source.sha256').read_text().splitlines():
    checksum, path=line.split('  ',1)
    if hashlib.sha256((source_root/path).read_bytes()).hexdigest()!=checksum:
        raise SystemExit('Checksum mismatch: '+path)
for i, name in enumerate((root/'lean-build-order.txt').read_text().splitlines(),1):
    path=Path(*name.split('.'))
    source=source_root/path.with_suffix('.lean')
    target=out/path.with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    if target.is_file() and target.stat().st_size and name != 'GBLinnikLinnikComplete':
        continue
    print(f'{i}: {name}',flush=True)
    subprocess.run(['lean','-j1','--root='+str(source_root),'-o',str(target),str(source)],
                   cwd=root,env=env,check=True)
