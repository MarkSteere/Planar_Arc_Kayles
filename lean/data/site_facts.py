"""Split kernel checks so that each proof uses a single slot."""
from pathlib import Path
import sys
def emit(n,text):
    p=Path('PAK/'+n+'.lean')
    if '--check' in sys.argv:
        if p.read_text()!=text:raise ValueError(str(p))
    else:p.write_text(text)
keys=[]
for h in (4,8):
    for base,stop in [(0,12),(12,24),(24,32),(32,38)]:
        n=f'SiteC{h}_{base}'
        keys.append(n)
        txt='import PAK.SiteCheck\nnamespace PAK.Geometry.Site\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8192\n'
        for k in range(base,stop):
            txt+=f'theorem good{h}_{k} : valid {h} {k} = true := by decide +kernel\n'
        emit(n,txt+'end PAK.Geometry.Site\n')
s=''.join('import PAK.'+n+'\n' for n in keys)
s+='''import Mathlib.Tactic.FinCases
namespace PAK.Geometry.Site
theorem all_valid {h : ℕ} (hh : h = 4 ∨ h = 8) (k : Fin 38) : valid h k = true := by
  rcases hh with rfl|rfl
'''
for h in (4,8):
    s+='  · fin_cases k\n'
    for k in range(38):s+=f'    · exact good{h}_{k}\n'
emit('SiteData',s+'end PAK.Geometry.Site\n')
print('76 site verification goals match SiteData and its eight imports')
