#!/usr/bin/env python3
"""Fetch the pinned RH481 source and apply only the local port edits."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
REV = '40e56bab026552e089d7afcfeff08d2defb9c005'
UPSTREAM = 'https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def restore(item):
    name, entry = item
    path = PurePosixPath(name)
    if path.is_absolute() or '..' in path.parts or path.suffix != '.lean':
        raise ValueError(f'Invalid module path: {name}')
    dst = ROOT / 'src' / name
    if not dst.resolve().is_relative_to(ROOT):
        raise ValueError(f'Invalid destination: {dst}')
    if dst.exists():
        if digest(dst.read_bytes()) == entry['ci_sha256']:
            return
        raise ValueError(f'Refusing to replace a different file: {dst}')
    with urllib.request.urlopen(f'{UPSTREAM}{REV}/src/{name}', timeout=30) as response:
        source = response.read()
    if digest(source) != entry['upstream_sha256']:
        raise ValueError(f'Upstream checksum mismatch: {name}')
    lines = source.decode().splitlines(keepends=True)
    for start, end, replacement in reversed(entry['edits']):
        lines[start:end] = [replacement]
    output = ''.join(lines).encode()
    if digest(output) != entry['ci_sha256']:
        raise ValueError(f'Port checksum mismatch: {name}')
    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=dst.parent) as f:
        f.write(output)
        f.flush()
        # A concurrent restore must not overwrite an existing source file.
        os.link(f.name, dst)


def main():
    recipe = json.loads((ROOT / 'source-edits.json').read_bytes())
    if recipe['revision'] != REV or len(recipe['files']) != 481:
        raise ValueError('Unexpected revision or module count')
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for _ in pool.map(restore, recipe['files'].items()):
            pass
    print('Verified 481 source files. No Lean build ran.')


if __name__ == '__main__':
    main()
