import re,csv,sys
REJ={r['id'] for r in csv.DictReader(open('../output/chi_D/records.tsv'),delimiter='\t') if r['chi']=='0'}
only=sys.argv[1].split(','); src=open(sys.argv[-1]).read(); T='../output/'
z={r['id']:r for r in csv.DictReader(open(T+'verify_answers/z.tsv'),delimiter='\t')}
out=open(T+'verify_answers/stdout.txt').read()
P=print
P(src[:src.index('def S1_0')])
P('''def ch (n k : Nat) : Nat := match k with
  | 1 => n | 2 => n*(n-1)/2 | 3 => n*(n-1)*(n-2)/6 | 4 => n*(n-1)*(n-2)*(n-3)/24
  | 5 => n*(n-1)*(n-2)*(n-3)*(n-4)/120 | _ => n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)/720
def enc (K : Nat) (a : Rec) : Nat := K*(ch (a.q-1) 1+ch (a.w-1) 2+ch (a.e-1) 3+ch (a.r-1) 4+ch (a.t-1) 5+ch (a.y-1) 6)+(a.c-1)
/-- the greedy decoding of rank r picks y: C(y-1,k) <= r < C(y,k) -/
def pick (k r y : Nat) : Bool := Nat.ble (ch (y-1) k) r && Nat.blt r (ch y k)
/-- decoding z gives the record a: c = z mod K + 1, and every greedy step picks the cell of a -/
def decodes (K z : Nat) (a : Rec) : Bool := Nat.beq (z%K+1) a.c &&
  pick 6 (z/K) a.y && pick 5 (z/K-ch (a.y-1) 6) a.t && pick 4 (z/K-ch (a.y-1) 6-ch (a.t-1) 5) a.r &&
  pick 3 (z/K-ch (a.y-1) 6-ch (a.t-1) 5-ch (a.r-1) 4) a.e && pick 2 (z/K-ch (a.y-1) 6-ch (a.t-1) 5-ch (a.r-1) 4-ch (a.e-1) 3) a.w &&
  pick 1 (z/K-ch (a.y-1) 6-ch (a.t-1) 5-ch (a.r-1) 4-ch (a.e-1) 3-ch (a.w-1) 2) a.q
def eqv (a b : Rec) : Bool := Nat.beq a.q b.q && Nat.beq a.w b.w && Nat.beq a.e b.e && Nat.beq a.r b.r && Nat.beq a.t b.t && Nat.beq a.y b.y && Nat.beq a.c b.c
def slack (N : Nat) (a : Rec) : Nat := (a.q-1)+(a.w-a.q-1)+(a.e-a.w-1)+(a.r-a.e-1)+(a.t-a.r-1)+(a.y-a.t-1)+(N-a.y)
def gaps (N : Nat) (a : Rec) : Nat := (a.q-1)+(a.w-a.q)+(a.e-a.w)+(a.r-a.e)+(a.t-a.r)+(a.y-a.t)+(N-a.y)
/-- z written by the test = formula; decode gives the record back; slack and gap sums -/
def good (N K : Nat) : List Rec → List Nat → Bool
  | [], [] => true
  | a::l, z::m => Nat.beq (enc K a) z && decodes K z a && Nat.beq (slack N a) (N-6) && Nat.beq (gaps N a) (N-1) && good N K l m
  | _, _ => false
def isIn (a : Rec) : Bool := Nat.beq a.c a.q || Nat.beq a.c a.w || Nat.beq a.c a.e || Nat.beq a.c a.r || Nat.beq a.c a.t || Nat.beq a.c a.y
def cnt (p : Rec → Bool) : List Rec → Nat → Nat | [], n => n | a::l, n => cnt p l (bif p a then n+1 else n)
def ups : List Nat → Nat → Nat | a::b::l, n => ups (b::l) (bif Nat.blt a b then n+1 else n) | _, n => n
/-- the i-th point of the list decodes z = i -/
def seqOk (K : Nat) : List Rec → Nat → Bool | [], _ => true | a::l, z => decodes K z a && seqOk K l (z+1)
''')
B=dict(S1=(39,39,'notIn'),S2=(36,8,'leW'),S3=(39,39,'notIn'),S4=(40,40,'notIn'),S5=(42,42,'notIn'),S6=(45,45,'notIn'),S7=(49,49,'notIn'),S8=(45,45,'notIn'),S9=(34,10,'leT'),S10=(37,8,'leR'),S11=(37,7,'leR'))
D={m[0]:m[1] for m in re.findall(r'def (S\d+_\d+) : List Rec := \[(.*?)\]',src,re.S)}
tot=0; th=[]
def thm(n,s): th.append(n); P(f'theorem {n} : {s} := by decide +kernel')
for s,(N,K,u) in B.items():
    if s not in only: continue
    ns=[n for n in D if n.startswith(s+'_')]; k=0
    for n in ns:
        recs=[r for r in re.findall(r'⟨([^⟩]*)⟩',D[n])]; acc=[r for r in recs if r.split(',')[0] not in REJ]
        zs=[z[r.split(',')[0]]['z_A'] for r in acc]; assert zs==[z[r.split(',')[0]]['z_B'] for r in acc]
        k+=len(acc); tot+=len(acc)
        P(f'def {n} : List Rec := [',', '.join('⟨'+r+'⟩' for r in recs),']',sep='')
        P(f'def {n}_a : List Rec := {n}.filter (chi {s}_lim .{u})'); P(f'def {n}_z : List Nat := [{", ".join(zs)}]')
        thm(n+'_z_ok',f'{n}_a.length = {len(acc)} ∧ good {N} {K} {n}_a {n}_z = true')
    a,n_=re.search(rf'\| {s}: Abc is one of Q..Y in (\d+) of (\d+)',out).groups(); b,m=re.search(rf'\| {s}: z increases in (\d+) of (\d+)',out).groups()
    thm(s+'_in',f'cnt isIn ({" ++ ".join(ns)}) 0 = {a}'); thm(s+'_up',f'ups ({" ++ ".join(x+"_z" for x in ns)}) 0 = {b}')
    i,zi,ri,j,zj,rj=re.search(rf'\| {s}: #(\d+) is z=(\d+) \(([^)]*)\) ; #(\d+) is z=(\d+) \(([^)]*)\)',out).groups()
    pts=[]; zz=0; import itertools
    def colex():
        for y in range(6,N+1):
            for c in sorted(itertools.combinations(range(1,y),5),key=lambda c:c[::-1]): yield (*c,y)
    for c in colex():
        for d in range(1,K+1): pts.append((*c,d))
        if len(pts)>int(zj): break
    pts=pts[:int(zj)+1]
    P(f'def {s}_p : List Rec := [',', '.join('⟨0,'+','.join(map(str,p))+'⟩' for p in pts),']',sep='')
    thm(s+'_seq',f'seqOk {K} {s}_p 0 = true')
    for q,(i,zi,ri) in enumerate(((i,zi,ri),(j,zj,rj))):
        thm(f'{s}_ctr{q}',f'cnt (chi {s}_lim .{u}) ({s}_p.take {zi}) 0 = {int(i)-1} ∧ ({s}_p.drop {zi}).head?.any (fun a => chi {s}_lim .{u} a && eqv a ⟨0,{ri}⟩) = true')
P(f'#eval IO.println s!"z checked: {tot} records, {len(th)} theorems"')
for n in [s+'_law' for s in B]+th: P('#print axioms '+n)
