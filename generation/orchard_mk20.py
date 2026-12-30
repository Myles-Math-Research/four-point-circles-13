# SPDX-License-Identifier: MIT
"""Build the five Lean certificates from the supplied partial triple systems."""
from orchard_orientation import read, proof, replay, D

def entry(t):
    return '('+','.join(map(str,t))+')'

def show(ts):
    blocks = [','.join(map(entry,ts[i:i+5])) for i in range(0,len(ts),5)]
    return '[\n    '+',\n    '.join(blocks)+']'

def make(n,rows):
    out=['/- SPDX-License-Identifier: MIT -/','import orchard_verify','namespace Orchard',
         'set_option maxHeartbeats 4000000','set_option maxRecDepth 8192']
    for i,t in rows:
        ts = read(t)
        pr = proof(ts)
        if not pr or not replay(ts,pr): raise ValueError(i)
        out.extend([f'def t{i} : List Triple := {show(ts)}',
                    f'def cert{i} : List Row := {show(pr)}',
                    f'theorem forbid{i} : Claim t{i} := impossible t{i} cert{i} (by rfl)',
                    f'#print axioms forbid{i}',''])
    out.append('end Orchard')
    (D/f'orchard{n}.lean').write_text('\n'.join(out)+'\n',encoding='ascii')

if __name__=='__main__':
    lines = (D/'classify20.txt').read_text('ascii').splitlines()
    if len(lines)!=5: raise ValueError('classify20')
    make(20,enumerate(lines,1))

