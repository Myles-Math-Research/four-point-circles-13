# SPDX-License-Identifier: MIT
"""Read back generated Lean source and compare with the labelled input tables.

No project module is imported. Run from this directory with assertions enabled.
"""
from pathlib import Path
from collections import Counter
import ast,json,re,sys
def texts(prefix):
    jobs=Path(prefix+'.jobs').read_text().splitlines()
    assert jobs[0]==prefix+'Base' and jobs[-1]==prefix
    for j,name in enumerate(jobs[1:-1]):
        assert name==prefix+str(j)
        yield name,Path(name+'.lean').read_text(encoding='utf8')
def entries(prefix):
    for name,source in texts(prefix):
        for line in source.splitlines():
            if not line.startswith('  (0x'):continue
            item=line.strip().removesuffix(',').removesuffix(']')
            match=re.fullmatch(r'\(0x([a-f0-9]+),\.(keep|alg|sign)(.*?)\)',item)
            assert match,line
            key,kind,args=match.groups()
            yield int(key,16),kind,args
def check_axioms():
    actual=[]
    for name,_ in texts('auditRows'):
        msg=Path(name+'.log').read_text(encoding='utf8')
        assert not any(bad in msg for bad in ['error','native_decide','sorryAx'])
        actual.extend(re.findall(r"'Audit\.Screen\.part(\d+_\d+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",msg))
    assert actual==[f'{n}_{j}' for n in [19,18] for j in range(0,{18:9805,19:511}[n],128)]
    print('All 81 proof blocks report only standard axioms.')
def table(text,var):
    matches=re.findall(r'def '+var+r' : List Nat := \[(.*?)\]',text,re.S)
    assert len(matches)==1,var
    return [(int(i),int(key,16)) for i,key in re.findall(r'-- index (\d+)\s+0x([0-9a-f]+)',matches[0])]
def check(native):
    raw=list(entries('auditRows'))
    if native:assert raw==list(entries('auditFast'))
    assert len(raw)==10316
    residual=Path('auditRowsBase.lean').read_text(encoding='utf8')
    if native:assert residual==Path('auditFastBase.lean').read_text(encoding='utf8')
    kept=Path('auditRetained.lean').read_text(encoding='utf8')
    charts=Path('auditCharts.lean').read_text(encoding='utf8')
    assert charts.count('#print axioms covered')==17
    for n in [19,18]:
        source=Path(f'classify{n}.txt').read_text(encoding='ascii').splitlines()
        records,raw=raw[:len(source)],raw[len(source):]
        assert len(source)=={18:9805,19:511}[n]
        keys=[]
        for line,(key,_,_) in zip(source,records,strict=True):
            payload=f'{key:0{3*n}x}'
            assert ' '.join(reversed([payload[i:i+3] for i in range(0,len(payload),3)]))==line
            keys.append(key)
        assert len(set(keys))==len(keys)
        left=[(i,k) for i,(k,kind,_) in enumerate(records,1) if kind=='keep']
        assert left==table(residual,f'residual{n}')
        js=[json.loads(v) for v in Path(f'audit{n}_exact.jsonl').read_text(encoding='utf8').splitlines()]
        keep=[(d['id'],keys[d['id']-1]) for d in js]
        assert keep==table(kept,f'retained{n}') and set(keep)<=set(left)
        for d in js:
            k=d['id']
            section=charts.split(f'namespace C{n}_{k}\n')[1].split(f'end C{n}_{k}\n')[0]
            lines=ast.literal_eval(section.split('def T : List Row := ')[1].splitlines()[0])
            assert ' '.join(''.join(f'{v:x}' for v in t) for t in lines)==source[k-1]
            block=section.split('def table (t : K) (i : I) : V K :=')[1].split('theorem raw_eq')[0]
            parsed=re.findall(r'\| ([\d_]+) => \((.*?)\)',block)
            assert [i for i,_ in parsed]==[str(i) for i in range(11)]+['_']
            text=[[v.replace('^','**') for v in line.split(',')] for _,line in parsed]
            assert text==[[v.replace(' ','') for v in p] for p in d['pts']]
            cond=section.split('theorem covered : Claim (K:=K) T table (fun ')[1].split(') := by')[0]
            expect='t => '+d['eq'][0].replace(' ','').replace('**','^')+' = 0' if d['eq'] else '_ => True'
            assert cond==expect
        print(n,dict(Counter(kind for k,kind,arg in records)),len(js),'labelled charts aligned')
    assert not raw
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    check('--native' in sys.argv)
    if '--logs' in sys.argv:check_axioms()
