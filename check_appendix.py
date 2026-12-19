from pathlib import Path
import re
if not __debug__:
    raise RuntimeError('Run without -O to enable checks.')
s=Path("Planar_Arc_Kayles.tex").read_text()
r=Path("arms.txt").read_text().splitlines()
trees={k:list(map(int,re.findall(r'\d+',line))) for line in s.splitlines() for k in ('I','II','III') if line.startswith('\\noindent '+k+'\\')}
for h in [4,8]:
 tab=s.split(f'$h={h}$, index $q$ &')[1].splitlines()[:3]
 q=list(map(int,re.findall(r'\d+',tab[0])))
 codes=re.findall(r'\bI{1,3}\b',tab[1])
 xs=list(map(int,re.findall(r'\d+',tab[2])))
 assert len(q)==len(codes)==len(xs)==8
 for a,b,c in zip(q,codes,xs):
  p=trees[b]
  r.remove(' '.join(map(str,[h,a,len(p)+1,c]+p)))
for row in s.splitlines():
 if not re.match(r'^[48]&[0123]&',row):continue
 h,q,l,a,b,x,*ys=row.strip('\\').split('&')
 p=[-1]
 for i,S in enumerate((l,a)):
  if i:
   for j in range(int(b)):p.append(0 if j==0 else len(p)-1)
  center=len(p)-1
  for z in map(int,S.split(',')):
   for j in range(z):p.append(center if j==0 else len(p)-1)
 r.remove(' '.join(map(str,[h,q,len(p),x]+ys+p[1:])))
assert not r
print("The printed appendix reproduces all 24 rows exactly.")
