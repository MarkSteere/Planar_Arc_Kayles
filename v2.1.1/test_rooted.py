"""Regression tests for check_rooted. No certificate files are modified.
Run python3 test_rooted.py [path/to/trees.txt] after compiling the checker.
"""
from pathlib import Path
from collections import defaultdict
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'trees.txt'
base = [list(map(int, s.split())) for s in path.read_text().splitlines()]


def changed(*edits):
    data = [row[:] for row in base]
    for h, q, column, old, new in edits:
        row, = [r for r in data if r[:2] == [h, q]]
        if row[column] != old:
            raise ValueError('unexpected input data')
        row[column] = new
    return data


def run(label, data, reason=None):
    text = ''.join(' '.join(map(str, row)) + '\n' for row in data)
    result = subprocess.run([str(here / 'check_rooted')], input=text, text=True,
                            capture_output=True)
    if reason is None:
        if result.returncode != 0:
            raise ValueError(label + ' ' + result.stderr)
        print(label, 'accepted')
    else:
        if result.returncode != 1 or reason not in result.stderr:
            raise ValueError(label + ' unexpected status ' + str(result.returncode) +
                             ' ' + result.stderr)
        print(label, 'rejected as expected.', result.stderr.strip())
    return result.stdout


def check_carriers(log):
    """Compare the reported supply against the row offsets and private list."""
    rows = re.findall(r'h=(\d+) q=(\d+) .*?exit_offsets=([\d,]+) OK', log)
    if len(rows) != 8:
        raise ValueError('missing a shared tree in the log')
    shared = defaultdict(set)
    for h, q, offsets in rows:
        for t in offsets.split(','):
            shared[int(h), int(t)].add(int(q))
    private = {4: (3, 9, 11, 11, 14, 15), 8: (3, 12, 12, 14, 15, 15)}
    for h in (4, 8):
        for t in range(4, 16):
            if (t & ~3) == h:
                continue
            p = private[h].count(t)
            rows = sorted(shared[h, t])
            values = ','.join(map(str, rows)) or '-'
            line = f'h={h} t={t} exit_only={p} shared_indices={values}'
            if p + len(rows) < 2 or log.splitlines().count(line) != 1:
                raise ValueError('incorrect coverage. Expected ' + line)
    # Two marks in (8,3) have offset 5. That row counts only once.
    if shared[8, 5] != {1, 3}:
        raise ValueError('unexpected supply of offset 5 at label 8')
    print('Confirmed all 16 private copy counts and sets of shared indices.')


normal = run('Original table', base)
check_carriers(normal)
run('Rows reversed', list(reversed(base)))
run('Alternative valid entrance mark', changed((8, 5, 3, 0, 1)))
run('Row removed', base[:-1], 'missing rows')
run('Row repeated', base + [base[0]], 'repeated (h,q)')
run('Self-parent', changed((4, 8, 4, 0, 1)), 'invalid parent')
run('Repeated mark', changed((4, 0, 4, 40, 21)), 'repeated exit')
run('Joint offsets permuted', changed((4, 0, 4, 40, 31), (4, 0, 5, 31, 40)),
    'incorrect joint offset')
run('Change x keeping the entry offset', changed((4, 9, 3, 15, 10)),
    'forbidden remnant root offset')
run('Incorrect omitted slot', changed((4, 0, 7, -1, 22)), 'incorrect missing exit slot')
run('Second omitted slot', changed((4, 0, 6, 1, -1)), 'invalid or repeated exit')
run('Opposite parity with unchanged offsets', changed((8, 0, 5, 9, 16)),
    'marks in different bipartition classes')
run('Entrance and exit at distance two', changed((8, 0, 4, 18, 0)),
    'entry and exit too close')
run('Two exits at distance six with unchanged offsets', changed((4, 0, 4, 40, 38)),
    'two exits too close')
# These changes pass the local tree tests. They remove one of two
# available carriers and must fail the final coverage test.
run('Only one private copy left for offset 14', changed((8, 0, 4, 18, 20)),
    'insufficient coverage for h=8, t=14')
run('Only one shared index left for offset 13', changed((8, 2, 7, 17, 21)),
    'insufficient coverage for h=8, t=13')
