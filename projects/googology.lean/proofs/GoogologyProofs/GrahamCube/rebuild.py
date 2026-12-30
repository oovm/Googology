"""Recreate Slice.res from the pinned public data, without running archive code.

Usage: python rebuild.py [path-to-archive.zip] [--write]
Checking or regenerating this data is optional; Lean builds offline.
"""

import argparse
import gzip
import hashlib
import io
import json
import urllib.request
import zipfile
from itertools import combinations
from pathlib import Path

URL = 'https://zenodo.org/records/25009523/files/Coordinate_Symmetries_and_Monochromatic_Planar_Cliques_v1.zip'
DIGEST = 'c1e5053bd2df2372bae125b9d98019470ffc8ec60b0c0302cb8da4d13cf9daa8'


def resolve(db, target, hints):
    # Assume the negation of the target. Follow unit propagation to conflict.
    values = {-i for i in target}
    trace = []
    for k in hints:
        rest = [i for i in db[k] if -i not in values]
        if not rest:
            start = k
            break
        if len(rest) == 1 and rest[0] not in values:
            trace.append((rest[0], k))
            values.add(rest[0])
    else:
        raise ValueError('no conflict')

    # Resolve only the propagated units still needed in the conflict.
    clause = db[start].copy()
    ops = [start]
    for literal, k in reversed(trace):
        if -literal in clause:
            clause = (clause - {-literal}) | (db[k] - {literal})
            ops.extend([k, literal])
    if not clause <= target:
        raise ValueError('wrong resolvent')
    return ops


def convert(cert, rup):
    orbits = [None] + list(map(tuple, cert['orbits']))
    index = {orb: i for i, orb in enumerate(orbits)}

    def orbit(x, y):
        return index[min(x // 8, y // 8), max(x // 8, y // 8), (x ^ y) % 8]

    def pivot(literal):
        a, b, s = orbits[abs(literal)]
        return 2 * ((16 * a + b) * 8 + s) + int(literal < 0)

    if cert['axioms'][0] != [0, 1] or orbits[1] != (0, 0, 1):
        raise ValueError('unexpected normalization')
    db = [set(), {1}]
    rows = []
    for sign, x, a, b, c in cert['axioms'][1:]:
        y, z, w = next((y, z, w) for y, z, w in ((a, b, c), (a, c, b), (b, c, a))
                       if (x ^ y) & (x ^ z) == 0 and x ^ y ^ z == w)
        db.append({sign * orbit(i, j) for i, j in combinations((x, y, z, w), 2)})
        rows.append(f'{int(sign > 0)} {x} {y} {z} {w}')

    for line in rup.splitlines():
        nums = list(map(int, line.split()))
        end = nums.index(0)
        target = set(nums[:end])
        ops = resolve(db, target, nums[end + 1:-1])
        # The next RUP hint uses the original, possibly weaker target.
        # Lean instead keeps the actual resolvent throughout the proof.
        db.append(target)
        rows.append('2 ' + ' '.join(str(pivot(t) if i and i % 2 == 0 else t)
                                   for i, t in enumerate(ops)))
    if db[-1] or len(rows) != 9599:
        raise ValueError('unexpected final clause or record count')
    return '\n'.join(rows) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.archive:
        data = args.archive.read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=30) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError('archive digest mismatch')
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        result = convert(json.loads(archive.read('certificate.json')),
                         gzip.decompress(archive.read('slice.rup.gz')))
    path = Path(__file__).with_name('Slice.res')
    if args.write:
        path.write_bytes(result.encode('ascii'))
    elif path.read_text(encoding='ascii') != result:
        raise ValueError('Slice.res differs')
    print('Slice.res matches the conversion of Zenodo 25009523')


if __name__ == '__main__':
    main()
