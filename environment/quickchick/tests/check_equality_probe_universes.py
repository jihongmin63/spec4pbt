#!/usr/bin/env python3
"""Measure native equality probes, then kernel/audit their real composition."""
import argparse,datetime,fcntl,json,os,shutil,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from run import invoke,sha

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',type=Path)
    parser.add_argument('--engine-source',type=Path)
    args=parser.parse_args()
    os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:int(os.environ.get('QC_CPU_LIMIT','2'))])
    state=ROOT/'_opam-testing-theorems/engine-extension'
    engine=(args.engine_source or ROOT/'_opam-testing-theorems/sources/qc3-engine').resolve()
    engine.relative_to(ROOT/'_opam-testing-theorems')
    build=(args.build or sorted((state/'builds').glob('*.json'))[-1]).resolve()
    identity=json.loads(build.read_text())
    for category in ['source_files','theories','plugins']:
        for name,digest in identity[category].items():
            if sha(engine/name)!=digest:raise RuntimeError('Engine identity mismatch: '+name)
    stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    directory=state/'runs'/(stamp+'-equality-probe-universes');directory.mkdir()
    report={'build_identity':str(build),'build_sha256':sha(build),'inputs':{},'records':[],'expectations_met':False}
    with (state/'coq.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        for name in ['EqualityProbeUniverses.ml','EqualityProbeUniverses.v']:
            shutil.copy2(HERE/name,directory/name);report['inputs'][name]=sha(directory/name)
        package=directory/'findlib/coq-quickchick-equality-probe-universes';package.mkdir(parents=True)
        library=package/'equality_probe_universes.cmxs'
        (package/'META').write_text('version = "1"\nrequires = "coq-quickchick.plugin"\nplugin(native) = "equality_probe_universes.cmxs"\n')
        findlib=engine/'_build/install/default/lib'
        prefix=ROOT/'_opam-testing-theorems/qc3-switch/_opam/lib'
        env=['bash',str(ROOT/'environment/env.sh'),'qc3','env','OCAMLPATH='+os.pathsep.join(map(str,[directory/'findlib',findlib,prefix]))]
        mapping=['-R',str(engine/'_build/default/src'),'QuickChick','-Q',str(directory),'Followup']
        commands=[('compile',env+['ocamlfind','ocamlopt','-thread','-rectypes','-shared','-package','coq-quickchick.plugin,rocq-runtime.vernac','-I',str(engine/'_build/default/plugin/.quickchick_plugin.objs/byte'),'EqualityProbeUniverses.ml','-o',str(library)]),
          ('EqualityProbeUniverses',env+['coqc','-q','-bt',*mapping,'EqualityProbeUniverses.v']),
          ('kernel',env+['coqchk','-silent',*mapping,'Followup.EqualityProbeUniverses']),
          ('assumption-audit',env+['python3',str(HERE/'check_assumptions.py'),str(directory),'--require-module','EqualityProbeUniverses'])]
        for label,argv in commands:
            r=invoke(directory,label,argv,120);r['label']=label;report['records'].append(r)
            (directory/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
            print(label,r['returncode'],flush=True)
            if r['returncode'] or r['resources']['termination_reason']:break
        else:
            mappings=report['records'][1]['mapped_plugins']
            expected=set(identity['plugins'].values())
            loaded=[digest for path,digest in mappings.items() if Path(path).name=='quickchick_plugin.cmxs']
            report['expectations_met']=bool(loaded) and all(d in expected for d in loaded) and all(r['identity_complete'] for r in report['records'])
        report['artifacts']={str(p.relative_to(directory)):sha(p) for p in directory.rglob('*') if p.is_file() and p.suffix in ('.vo','.cmxs')}
        report['validator_sha256']=sha(Path(__file__))
        (directory/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
    print(directory,flush=True)
    return 0 if report['expectations_met'] else 1
if __name__=='__main__':raise SystemExit(main())
