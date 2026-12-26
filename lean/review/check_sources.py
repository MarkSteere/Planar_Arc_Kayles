"""Compare all bundled dependency files to their recorded upstream digests.
Reverse two proof edits and their modification notices in memory
so that the original source digests can be verified.
"""
from hashlib import sha256
from pathlib import Path
import re

root=Path(__file__).resolve().parents[1]
replacements={
    'Lax429075Proofs/Tseitin.lean':(b'simp_rw [gate_correct]', b'simp_rw [GateCorrect.correct]'),
    'Lax783278Proofs/QuantifiedCNF.lean':(b'List.all_eq_true, Lax429075Proofs.gate_correct]',
                                          b'List.all_eq_true, GateCorrect.correct]')
}

notices={
    'Lax429075Proofs/Tseitin.lean':b'-- Modified for Planar Arc Kayles on 26 December 2026. The Tseitin proof now uses the proved gate_correct lemma.\n',
    'Lax783278Proofs/QuantifiedCNF.lean':b'-- Modified for Planar Arc Kayles on 26 December 2026. The CNF proof now uses the proved Lax429075Proofs.gate_correct lemma.\n',
}

def verify():
    seen=set()
    for line in (root/'provenance/upstream.sha256').read_text().splitlines():
        digest,source=line.split()
        if source in seen:raise ValueError('Duplicate source '+source)
        seen.add(source)
        data=(root/source).read_bytes()
        if source in replacements:
            if not data.startswith(notices[source]):raise ValueError('Missing change notice in '+source)
            data=data[len(notices[source]):]
            newer,older=replacements[source]
            if data.count(newer)!=1:raise ValueError('Unexpected edit in '+source)
            data=data.replace(newer,older)
        if sha256(data).hexdigest()!=digest:raise ValueError('Upstream digest mismatch for '+source)
    upstream={p.relative_to(root).as_posix() for p in root.glob('Lax*/**/*.lean')}
    if seen!=upstream or len(seen)!=412:raise ValueError('Bundled module list differs from source manifest')
    print('412 upstream files verified against the recorded digests after reversing two proof references and their notices.')
    files=[root/'PAK.lean']+list((root/'PAK').rglob('*.lean'))+[root/p for p in seen]
    names={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in files}
    visited=set()
    pending=['PAK']
    while pending:
        m=pending.pop()
        if m in visited:continue
        visited.add(m)
        text=names[m].read_text()
        pending+=re.findall(r'^import ((?:PAK|Lax)\S+)',text,re.M)
    if visited!=names.keys():raise ValueError('Extra sources outside root import closure')
    print(f'Root PAK reaches {len(visited)} bundled modules including the root.')
    for m,p in names.items():
        if m=='PAK' or m.startswith('PAK.'):
            if re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s',p.read_text(),re.M):
                raise ValueError('Unexpected token in '+m)
    print('Local proof source scan passed.')

if __name__=='__main__':verify()
