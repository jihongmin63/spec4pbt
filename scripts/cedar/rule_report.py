"""Compare advisory rule exports under both preserved historical budgets."""
import argparse
import json
from pathlib import Path
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.cedar.observe import digest, jsonl
from scripts.cedar.rust_replay import select_groups


def summarize(source, exports, matched=933):
    if matched <= 0: raise ValueError('positive finite valid target required')
    groups,seeds=select_groups(json.loads((source/'summary.json').read_text()),'all-versions')
    targets={}
    catalog=None
    for run,version,_ in groups:
        key='P0' if run=='P0' else run+'-'+version
        base=source/'baseline-property/.runs' if run=='P0' else source/run/'staged-property/.runs'
        target={'fixed_attempts':{'rules':set(),'complete':True},'equal_valid':{'rules':set(),'complete':True},'per_seed':{}}
        for seed in seeds:
            batch=base/f'benchmark-{version}-{seed}'
            path=exports/f'{run}-{version}-{seed}'/'result.json'
            if not path.exists():
                target['per_seed'][str(seed)]={'status':'unmeasured','reason':'export not completed'}
                for dest in ['fixed_attempts','equal_valid']:target[dest]['complete']=False
                continue
            r=json.loads(path.read_text())
            if r['verdicts_sha256']!=digest((batch/'verdicts.jsonl').read_text()):
                raise ValueError('verdict export hash mismatch')
            if catalog is None:catalog=r['catalog']
            if catalog!=r['catalog']:raise ValueError('different rule denominator')
            lookup={item['input_sha256']:set(item['rules']) for item in r['records']}
            # Rule sets commute with duplicate rows, but selection still retains them.
            verdicts = {v['id']: v for v in jsonl(batch/'verdicts.jsonl')}
            valid_hashes = []
            attempts = list(jsonl(batch/'attempts.jsonl'))
            for row in attempts:
                v = verdicts[row['id']]
                if v['overall'] == 'valid':
                    h = digest(row['input_coq'])
                    if h != v['input_sha256']: raise ValueError('input/verdict mismatch')
                    valid_hashes.append(h)
            seed_stats={}
            for dest,k in [('fixed_attempts',None),('equal_valid',matched)]:
                selected = valid_hashes if k is None else valid_hashes[:k]
                wanted = set(selected)
                found=wanted & lookup.keys()
                rules=set().union(*(lookup[h] for h in found)) if found else set()
                complete=(not wanted-lookup.keys() and len(attempts)==10000 and
                          (k is None or len(selected)==k))
                seed_stats[dest]={'rules':sorted(rules),'observed':len(rules),'witnesses_missing':len(wanted-lookup.keys()),'complete':complete}
                target[dest]['rules']|=rules;target[dest]['complete'] &= complete
            target['per_seed'][str(seed)]=seed_stats
        for dest in ['fixed_attempts','equal_valid']:
            target[dest]['observed']=len(target[dest]['rules']);target[dest]['rules']=sorted(target[dest]['rules'])
        targets[key]=target
    return {'meaning_status':'draft','meaning':'constructor-head observations from independent positive witnesses; not all applicable rules or execution paths',
            'catalog':catalog,'denominator':len(catalog) if catalog else None,'matched_valid_per_seed':matched,'targets':targets}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['source','exports','output']:p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--matched',type=int,default=933)
    a=p.parse_args()
    r=summarize(a.source,a.exports,a.matched)
    with a.output.open('x') as f:json.dump(r,f,indent=2);f.write('\n')
