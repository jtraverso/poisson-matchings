#!/usr/bin/env python3
"""Verify this source package; a PASS here is not a Lean build receipt."""
import hashlib,json,re
from pathlib import Path,PurePosixPath

ROOT=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def require(condition,message):
    if not condition:raise ValueError(message)
def relative(name):
    p=PurePosixPath(name)
    require(bool(name) and not p.is_absolute() and '..' not in p.parts and p.as_posix()==name and '\\' not in name,'Unsafe package path: '+name)
    return Path(name)

def main():
    expected=json.loads((ROOT/'MANIFEST.json').read_text())['files']
    actual={p.relative_to(ROOT).as_posix():sha(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file() and p.name!='MANIFEST.json' and '__pycache__' not in p.parts}
    require(actual==expected,'Package file list or hash differs from MANIFEST.json')
    spec=json.loads((ROOT/'SOURCE-MANIFEST.json').read_text())
    originals={e['path']:e['sha'] for e in json.loads((ROOT/'evidence/ORIGINAL-SOURCE-BLOBS.json').read_text())['blobs']}
    seen=set()
    for name,e in spec['modules'].items():
        require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',name) is not None,'Invalid module name')
        path=ROOT/relative(e['path'])
        require(path.resolve().is_relative_to(ROOT),'Source link escapes package')
        data=path.read_bytes()
        require(sha(data)==e['sha256'] and len(data)==e['bytes'],'Module source mismatch: '+name)
        require(e['path']=='lean/'+name.replace('.','/')+'.lean','Module path mismatch: '+name)
        seen.add(e['path'])
        for origin in e['origins']:
            if origin.get('repository')=='jtraverso/poisson-matchings':
                require(origin['commit']==spec['original_commit'],'Wrong original source commit')
                computed=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
                require(computed==origin['git_blob_sha']==originals[origin['path']],'Original Git blob mismatch: '+name)
            if origin.get('repository')=='jtraverso/lovasz-theta':
                require(origin['commit']==spec['paper_iv_source_commit'],'Wrong source-A commit')
                computed=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
                require(computed==origin['git_blob_sha'],'Source-A Git blob mismatch: '+name)
    require(seen=={p.relative_to(ROOT).as_posix() for p in (ROOT/'lean').rglob('*.lean')},'Unlisted or missing Lean source')
    for name,entry in spec.get('historical_sources',{}).items():
        data=(ROOT/relative(entry['path'])).read_bytes()
        computed=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        require(sha(data)==entry['sha256'] and computed==entry['git_blob_sha']==originals[entry['original_path']],'Historical template differs from original tag: '+name)
        require(name not in spec['modules'] and not entry['path'].startswith('lean/'),'Historical template entered the certified source scope')
    for key,component in spec['components'].items():
        path=ROOT/relative(component['receipt'])
        require(sha(path.read_bytes())==component['receipt_sha256'],'Component receipt changed: '+key)
        require(json.loads(path.read_text())['status']=='PASS','Component is not certified: '+key)
    names=spec['named_endpoints']
    require(len(names)==len(set(names)),'Duplicate selected public endpoint')
    require(set(spec['census_modules'])=={m for m,e in spec['modules'].items() if e['role']=='mathematics'},'Mathematics census scope is incomplete')
    require(set(spec['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'},'Unexpected axiom policy')
    require((ROOT/'lean/lean-toolchain').read_text().strip()==spec['lean_toolchain'],'Toolchain pin mismatch')
    print(json.dumps({'status':'PASS_PACKAGE_INTEGRITY','files':len(actual),'source_modules':len(spec['modules']),'census_modules':len(spec['census_modules']),'selected_endpoints':len(names),'pending_claims':spec['pending_claims']}))

if __name__=='__main__':main()
