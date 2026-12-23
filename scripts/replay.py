"""Recheck a fresh JL01 build using the Lean distribution and a strict axiom allowlist."""
import os, sys, subprocess as sp, re, json, concurrent.futures as cf
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
os.chdir(Path(__file__).resolve().parents[1])
out=Path(sys.argv[1] if len(sys.argv)>1 else 'replay')
out.mkdir(exist_ok=True,parents=True)
def run(name, args):
    with (out/(name+'.log')).open('w') as log:
        sp.run(args,stdout=log,stderr=sp.STDOUT,check=True)
    print(name,'ok',flush=True)
mods=sorted('JL01.'+f.stem for f in Path('JL01').glob('*.lean'))+['JL01']
if '--built' not in sys.argv: run('build',['lake','build','JL01'])
run('audit',['lake','env','lean','scripts/AuditAll.lean'])
a=(out/'audit.log').read_text()
assert 'AUDIT OK' in a and 'axioms declared in the package: []' in a
loaded=re.search(r'modules of the package \(\d+\): \[([^\]]*)\]',a)[1]
assert sorted(re.split(r',\s*',loaded))==sorted(mods)
print('Exact on-disk / loaded module match',len(mods),flush=True)
goals=['JL01.'+m for m in ['main','Dstar_4','Dstar_5','Dstar_6','ex6_before','ex6_after']]
f=out/'main.export'
with f.open('wb') as o: sp.run(['lake','env','leanexport','JL01','--',*goals],stdout=o,check=True)
allowed=['propext','Classical.choice','Quot.sound']
print('export_bytes',f.stat().st_size,flush=True)
cfg={'export_file_path':str(f),'use_stdin':False,'num_threads':1,'stack_size_bytes':268435456,
     'permitted_axioms':allowed,'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
     'pp_declars':['JL01.'+m for m in 'main TargetA TargetB TargetC TargetD F IsRule FlipOf Dstar C K L ratios Dstar_4 Dstar_5 Dstar_6'.split()],
     'pp_output_path':str(out/'statements.txt'),'pp_to_stdout':False,'print_success_message':True}
(out/"statements.txt").write_text("")
conf=out/'nanoda.json'
conf.write_text(json.dumps(cfg,indent=2))
run('nanoda',['nanoda_bin',str(conf)])
s=(out/'nanoda.log').read_text()
assert 'with no errors' in s and (out/'statements.txt').stat().st_size>0
print(s.strip(),flush=True)
# In Lean 4.37 the checker takes module prefixes. Do not replay every module twice.
assert Path("JL01.lean").read_text().split()==['import','JL01.Audit','import','JL01.Examples','import','JL01.Small']
env=os.environ.copy()
env['LEAN_PATH']=sp.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
def replay(m):
    with (out/(m+'.log')).open('w') as log: sp.run(['leanchecker','-v',m],env=env,stdout=log,stderr=sp.STDOUT,check=True)
    assert re.findall(r'replaying (\S+)', (out/(m+'.log')).read_text())==[m]
    print(m,'ok',flush=True)
with cf.ThreadPoolExecutor(max_workers=int(os.getenv('REPLAY_JOBS','1'))) as ex: list(ex.map(replay,mods[:-1]))
print('REPLAY OK',flush=True)
