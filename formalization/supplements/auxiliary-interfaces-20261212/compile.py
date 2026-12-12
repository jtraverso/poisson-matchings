from pathlib import Path
import os, subprocess, sys, hashlib, json, datetime, re, time

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / 'formal-closure-20261210'
LEAN = BASE / 'runtime/lean-4.35.0-rc3-linux/bin/lean'
BUILD = HERE / '.build'
NUMERICAL = HERE.parent / 'numerical' / '.build'
BUILD.mkdir(exist_ok=True)
(HERE/'logs').mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(map(str, [BUILD, NUMERICAL,
    BASE/'lean/.lake/build/lib/lean',
    *sorted((BASE/'lean/.lake/packages').glob('*/.lake/build/lib/lean'))]))
env['PATH'] = str(LEAN.parent) + os.pathsep + env.get('PATH', '')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

module = sys.argv[1].removesuffix('.lean')
source = HERE/(module+'.lean')
obj = BUILD/(module+'.olean')
previous = sorted((HERE/'logs').glob(module+'-attempt-*.log'))
attempt = len(previous)+1
log = HERE/'logs'/f'{module}-attempt-{attempt:03d}.log'
command = [str(LEAN), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)]
before = sha(source)
start = time.monotonic()
with log.open('w') as stream:
    p = subprocess.run(command, cwd=HERE, env=env, stdout=stream, stderr=subprocess.STDOUT, text=True)
assert sha(source) == before
warnings = len(re.findall(r'(?m)^.*: warning:', log.read_text()))
success = p.returncode == 0 and warnings == 0
receipt = {'status':'PASS' if success else 'FAIL', 'exit_code':p.returncode,
    'warnings':warnings, 'module':module, 'source_sha256':before,
    'command':command, 'log':str(log.relative_to(HERE)), 'log_sha256':sha(log),
    'elapsed_seconds':round(time.monotonic()-start,3),
    'time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
if success:
    receipt['olean_sha256'] = sha(obj)
(HERE/(module+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt), flush=True)
if not success:
    print(log.read_text(), flush=True)
sys.exit(p.returncode or (0 if success else 1))
