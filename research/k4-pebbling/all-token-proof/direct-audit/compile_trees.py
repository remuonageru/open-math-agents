"""Translate the universal proof's public model into integer C++ expressions."""
import json
from pathlib import Path
here=Path(__file__).resolve().parent
rules=json.loads((here/'../rules.json').read_text())
def tree(n):
    if isinstance(n,bool):return 'true' if n else 'false'
    (cs,b),a,d=n
    vals=['r[0]','r[1]','r[2]','r[3]'] if b=='E' else ['k','r[0]','r[1]','r[2]','r[3]']
    branch='('+ '+'.join(f'{v}*({c})' for v,c in zip(vals,cs) if c)+')'
    branch+= '%2==0' if b=='E' else '<='+str(b)
    return '('+branch+'?'+tree(a)+':'+tree(d)+')'
out=['bool tree(int qcode,int k,const Four& r){','    switch(qcode){']
for rank,tuples in rules.items():
 for q,n in tuples.items():
    code=sum(int(c)*8**j for j,c in enumerate(q.split(',')))
    out.append(f'    case {code}: return '+tree(n)+';')
out+=['    default: throw std::logic_error("missing row");','    }','}']
(here/'trees.hpp').write_text('\n'.join(out)+'\n')
