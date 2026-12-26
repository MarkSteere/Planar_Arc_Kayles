"""Check the historical target in a separate namespace after building PAK."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess

root=Path(__file__).resolve().parent
source=(root/'Target.lean').read_text()
if source.count('PAK.Target') != 2:
    raise ValueError('Unexpected target file')
body=source[source.index('namespace PAK.Target'):].replace('PAK.Target','PAK.Original7')
checks='''
namespace PAK.Original7
example : @Degenerate = @Target.Degenerate := rfl
example : Bounded = Target.Bounded := rfl
example : Exact = Target.Exact := rfl
example : reductionStatement = Target.reductionStatement := rfl
example : promiseStatement = Target.promiseStatement := rfl
example : mainStatement = Target.mainStatement := rfl

theorem reduction : reductionStatement := PAK.Print.polynomial_reduction
theorem promised : promiseStatement := PAK.Completeness.promise

#check @reduction
#check @promised
#print axioms reduction
#print axioms promised
end PAK.Original7
'''
with TemporaryDirectory() as d:
    p=Path(d)/'Original7.lean'
    p.write_text('import PAK\n\n'+body+'\n'+checks)
    subprocess.run(['lean','-j1','-DautoImplicit=false','-DwarningAsError=true',
                    '-DElab.async=false',p],check=True)
