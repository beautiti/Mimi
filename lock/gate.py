#!/usr/bin/env python3
"""Lock of the hook, the gate and the certificates.
  gate.py static ROOT          every file is listed in lock/MANIFEST.tsv, unchanged, of a legal kind, and really covered
  gate.py full ROOT [CERT]     static, then rerun everything; CERT = the certificate file, written only if all passed
  gate.py guard REPO BASE HEAD a change must not touch the lock itself (run from BASE, never executes anything of HEAD)
Kinds. script, proof, formula, certificate, output: must be covered by a rerun. data, record, tool: fingerprint only, never evidence for a claim.
Coverage comes from lock/RUNS.tsv (engine, folder, file, arguments, expected output) and from the two chains below."""
import csv, hashlib, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
A = 'Asa’s/'; T2 = 'Tryy/Tryy2/'
PROTECTED = ('.github/', '.githooks/', '.claude/', 'QWERTY/', 'lock/gate.py', A + 'LOCKED_SPEC.md', 'claude_sources/gates.sh', 'claude_sources/verify.sh',
  'claude_sources/install_hooks.sh', 'claude_sources/install_tools.sh', 'claude_sources/lean/Check.lean', T2 + 'gate.sh', T2 + 'external/check.sh')
RERUN = {'script', 'proof', 'formula', 'certificate', 'output'}; FINGER = {'data', 'record', 'tool'}
OPEN = {T2 + 'external/audit.sh'}          # known scripts that no gate runs; nothing can be added here without the owner
CODE = ('.py', '.sh', '.lean', '.v', '.thy', '.tla', '.smt2', '.mzn', '.als', '.js', '.ipynb')
KIND = {'.lean': {'proof', 'tool', 'output'}, '.cnf': {'formula'}, '.lrat': {'certificate'}, '.drat': {'certificate'}}
MAN, RUNS = 'lock/MANIFEST.tsv', 'lock/RUNS.tsv'
D = os.environ.get('TOOLDIR') or os.path.expanduser('~/t')
LEAN, CAKE = D + '/lean-4.15.0-linux/bin/lean', D + '/cake_lpr/cake_lpr'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def tsv(p):
    with open(p, encoding='utf-8', newline='') as f: return [r for r in csv.reader(f, delimiter='\t', quoting=csv.QUOTE_NONE) if r and not r[0].startswith('#')]
def files(root):
    o = []
    for d, ds, fs in os.walk(root):
        if d == root: ds[:] = [x for x in ds if x != '.git']
        for x in fs + [x for x in ds if os.path.islink(os.path.join(d, x))]: o.append(os.path.relpath(os.path.join(d, x), root))
    return sorted(o)
def side(out): return [out] + [out[:-len('stdout.txt')] + s for s in ('stderr.txt', 'exitcode.txt')] if out.endswith('.stdout.txt') else [out]
def chains(fs):
    L = 'claude_sources/lean/'
    return {'chain:verify': {L + x + '.lean' for x in ('Definition', 'Species', 'Example', 'Patterns')} | {A + x for x in ('LEAN_OUTPUT.txt', 'RUN.txt', 'forb.lrat', 'forb.cnf')} | {'claude_sources/forb_cnf.py'},
            'chain:tryy2': {f for f in fs if f.startswith((T2 + 'external/gen_', T2 + 'external/out/', T2 + 'output/'))} | {T2 + 'verify_answers_4558.py'}}
def static(root):
    bad, fs = [], files(root); rows = tsv(os.path.join(root, MAN)); M = {}
    for r in rows:
        if len(r) != 4: bad.append(f'malformed row {r}'); continue
        if r[0] in M: bad.append(f'listed twice: {r[0]}')
        M[r[0]] = r[1:]
    for f in fs:
        if f not in M and f != MAN: bad.append(f'NOT LISTED: {f}')
        if os.path.islink(os.path.join(root, f)): bad.append(f'link: {f}')
    cover = {}
    for k, v in chains(fs).items():
        for f in v: cover.setdefault(f, set()).add(k)
    runs = tsv(os.path.join(root, RUNS))
    for i, r in enumerate(runs, 1):
        if len(r) != 5 or r[0] not in ('py', 'lean', 'lrat'): bad.append(f'RUNS row {i} malformed'); continue
        e, d, f, a, out = r; j = lambda x: os.path.normpath(os.path.join(d, x))
        for x in [j(f)] + ([j(a)] if e == 'lrat' else side(out)):
            if x not in M: bad.append(f'RUNS row {i}: {x} is not listed')
            cover.setdefault(x, set()).add(f'run:{i}')
    made = {x for r in runs if len(r) == 5 and r[0] == 'py' for x in side(r[4])} | chains(fs)['chain:tryy2'] | chains(fs)['chain:verify']
    for f, (h, kind, ev) in M.items():
        p = os.path.join(root, f)
        if not os.path.isfile(p): bad.append(f'MISSING: {f}'); continue
        if sha(p) != h: bad.append(f'CHANGED: {f}')
        x = os.path.splitext(f)[1]
        if kind in RERUN:
            if ev not in cover.get(f, ()): bad.append(f'NOT COVERED: {f} claims {ev}')
        elif kind == 'open':
            if f not in OPEN: bad.append(f'OPEN is not allowed: {f}')
        elif kind not in FINGER or ev != 'fingerprint': bad.append(f'illegal kind or evidence: {f} {kind} {ev}')
        code = x in CODE or open(p, 'rb').read(2) == b'#!'
        if code and kind not in RERUN | {'open'} and not (kind == 'tool' and f.startswith(PROTECTED)): bad.append(f'CODE WITHOUT A GATE: {f} listed as {kind}')
        if x in KIND and kind not in KIND[x]: bad.append(f'illegal kind for {x}: {f}')
        if kind == 'tool' and not f.startswith(PROTECTED): bad.append(f'tool outside the lock: {f}')
        if kind == 'formula' and f not in made: bad.append(f'FORMULA WITHOUT ITS SOURCE: {f}')
        if kind == 'data' and f in cover: bad.append(f'an output is listed as data: {f}')
    return bad, M, runs
def one(root, i, r):
    e, d, f, a, out = r; cwd = os.path.join(root, d)
    if e == 'lrat':
        ck = lambda c: subprocess.run([CAKE, f, c], cwd=cwd, capture_output=True, text=True).stdout.strip().split('\n')[-1] == 's VERIFIED UNSAT'
        if not ck(a): return f'run {i}: certificate rejected: {a}'
        with tempfile.NamedTemporaryFile(suffix='.lrat') as t:
            b = open(os.path.join(cwd, a), 'rb').read(); t.write(b[:len(b) // 2]); t.flush()
            return f'run {i}: a damaged certificate was accepted' if ck(t.name) else None
    env = {k: os.environ[k] for k in ('PATH', 'HOME', 'LANG') if k in os.environ}; env['PYTHONHASHSEED'] = '0'; env['PYTHONIOENCODING'] = 'utf-8'
    if e == 'lean':
        s = open(os.path.join(cwd, f), encoding='utf-8').read()
        if re.search(r'\b(sorry|admit|native_decide|ofReduceBool)\b|^\s*axiom\b', s, re.M): return f'run {i}: forbidden word in {f}'
    p = subprocess.run(([sys.executable, '-I'] if e == 'py' else [LEAN]) + [f] + a.split(), cwd=cwd, env=env, capture_output=True)
    got = [p.stdout, p.stderr, f'{p.returncode}\n'.encode()]
    if e == 'lean':
        t = p.stdout.decode(); n = len(re.findall(r'^(?:private |protected )?(?:theorem|lemma)\b', s, re.M)); ax = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
        if p.returncode or 'sorryAx' in t: return f'run {i}: Lean rejected {f}'
        if not n or len(ax) + t.count('does not depend on any axioms') < n: return f'run {i}: {f}: not every theorem prints its axioms'
        if any(set(re.split(r',\s*', x)) - {'propext', 'Classical.choice', 'Quot.sound'} for x in ax): return f'run {i}: {f}: extra axiom'
    elif not out.endswith('.stdout.txt') and p.returncode: return f'run {i}: {f} exit {p.returncode}'
    for x, g in zip(side(out), got):
        w = open(os.path.join(root, x), 'rb').read()
        if x.endswith('.stderr.txt'): w, g = (re.sub(rb'File "[^"]*/', b'File "', y) for y in (w, g))   # only the folder's address may differ
        if w != g: return f'run {i}: OUTPUT DIFFERS: {x}'
def chain(root, name, w):
    log = f'{w}/{name[6:]}.log'; env = {**os.environ, 'TOOLDIR': D, 'LEAN': LEAN, 'CAKE': CAKE, 'CADICAL': D + '/cadical/build/cadical', 'DRAT': D + '/drat-trim/drat-trim', 'PYTHONDONTWRITEBYTECODE': '1'}
    cmd = {'chain:verify': 'bash claude_sources/verify.sh "$W/v" && for f in LEAN_OUTPUT.txt forb.cnf forb.lrat; do cmp "$W/v/$f" "Asa’s/$f" || exit 1; done; diff <(sed "3,4d;2d" "$W/v/RUN.txt") <(sed "3,4d;2d" "Asa’s/RUN.txt")',
           'chain:tryy2': 'bash Tryy/Tryy2/gate.sh Tryy/Tryy2 && bash Tryy/Tryy2/external/check.sh "$W/t" && diff -r -x accepted.lrat "$W/t" Tryy/Tryy2/external/out && "$CAKE" Tryy/Tryy2/external/out/accepted.cnf Tryy/Tryy2/external/out/accepted.lrat | grep -qx "s VERIFIED UNSAT"'}[name]
    with open(log, 'w') as f: r = subprocess.run(['bash', '-c', cmd], cwd=root, env={**env, 'W': w}, stdout=f, stderr=subprocess.STDOUT).returncode
    return None if r == 0 else f'{name} failed: ' + ' | '.join(open(log, errors='replace').read().strip().split('\n')[-4:])
def full(root, cert=None):
    bad, M, runs = static(root)
    if bad: return bad
    before = {f: sha(os.path.join(root, f)) for f in files(root)}
    with tempfile.TemporaryDirectory() as w, ThreadPoolExecutor(int(os.environ.get('LOCK_JOBS', 3))) as p:
        jobs = [p.submit(chain, root, c, w) for c in ('chain:tryy2', 'chain:verify')] + [p.submit(one, root, i, r) for i, r in enumerate(runs, 1)]
        bad = [b for j in jobs if (b := j.result())]
    if {f: sha(os.path.join(root, f)) for f in files(root) if '__pycache__' not in f and not f.endswith('.olean')} != before: bad.append('a rerun changed the tree')
    if bad or not cert: return bad
    n = lambda *k: sum(M[f][1] in k for f in M)
    with open(cert, 'w', encoding='utf-8') as o:
        o.write(f"# CERTIFICATE. commit {os.environ.get('GITHUB_SHA', 'local')} ; run {os.environ.get('GITHUB_RUN_ID', 'local')} ; {time.strftime('%FT%TZ', time.gmtime())} ; manifest {sha(os.path.join(root, MAN))}\n")
        o.write(f'# rerun and identical: {n(*RERUN)} ; fingerprint only, not evidence: {n(*FINGER)} ; no gate runs it: {n("open")}\n')
        W = {'proof': 'PROVED by the Lean kernel, from its definitions', 'certificate': 'CERTIFICATE accepted by cake_lpr', 'formula': 'formula, regenerated identically', 'script': 'script, rerun; a computation, not a proof',
             'output': 'output, reproduced byte for byte; a computation, not a proof', 'open': 'NO CERTIFICATE: no gate runs it', 'data': 'unchanged; not evidence', 'record': 'unchanged; not evidence', 'tool': 'unchanged; part of the lock'}
        for f in sorted(M): o.write('\t'.join([f, *M[f], W[M[f][1]]]) + '\n')
    return []
def guard(repo, base, head):
    g = lambda *a: subprocess.run(['git', '-C', repo, *a], capture_output=True, check=True).stdout.decode()
    ch = [f for f in g('diff', '--no-renames', '--name-only', '-z', f'{base}...{head}').split('\0') if f]
    return [f'THE LOCK WAS TOUCHED: {f}' for f in ch if f.startswith(PROTECTED)]
if __name__ == '__main__':
    m, a = sys.argv[1], sys.argv[2:]
    bad = static(a[0])[0] if m == 'static' else full(*a) if m == 'full' else guard(*a)
    for b in bad: print('LOCK STOPPED:', b)
    print(f'LOCK {m}: ' + ('BLOCKED' if bad else 'PASSED')); sys.exit(bool(bad))
