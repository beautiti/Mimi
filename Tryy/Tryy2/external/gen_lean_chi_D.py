import openpyxl,csv,warnings,sys
warnings.simplefilter('ignore')
T='../../'
raw=[r[:9] for r in openpyxl.load_workbook(T+'input/jspreadsheet.xlsx',read_only=True).active.iter_rows(min_row=2,values_only=True)]
seg={int(r['id']):r['segment'] for r in csv.DictReader(open(T+'input/stage2_colex_formal.csv'))}
LIM={r['structure']:[tuple(map(int,r[k].split('-'))) for k in ('Q','W','E','R','T','Y','Abc')] for r in csv.DictReader(open('../output/chi_D/bounds.tsv'),delimiter='\t')}
OUT=list(csv.DictReader(open('../output/chi_D/records.tsv'),delimiter='\t')); REJ={int(r['id']) for r in OUT if r['chi']=='0'}
CELLS=('Q','W','E','R','T','Y','Abc'); FAR={int(r['id']) for r in OUT if any(r[k]!='OK' for k in CELLS)}
P=print
P('''/-- id, Q W E R T Y Abc -/
structure Rec where (id q w e r t y c : Nat)
inductive Rule | notIn | leW | leR | leT
/-- lower and upper bound of every cell -/
structure Lim where
  (q1 q2 w1 w2 e1 e2 r1 r2 t1 t2 y1 y2 c1 c2 : Nat)
  deriving DecidableEq
/-- the filter: every cell between its lower and its upper bound -/
def inside (L : Lim) (a : Rec) : Bool :=
  Nat.ble L.q1 a.q && Nat.ble a.q L.q2 && Nat.ble L.w1 a.w && Nat.ble a.w L.w2 && Nat.ble L.e1 a.e && Nat.ble a.e L.e2 &&
  Nat.ble L.r1 a.r && Nat.ble a.r L.r2 && Nat.ble L.t1 a.t && Nat.ble a.t L.t2 && Nat.ble L.y1 a.y && Nat.ble a.y L.y2 &&
  Nat.ble L.c1 a.c && Nat.ble a.c L.c2
/-- chi_D: the filter, the strict order and the Abc rule -/
def chi (L : Lim) (u : Rule) (a : Rec) : Bool := inside L a &&
  Nat.blt a.q a.w && Nat.blt a.w a.e && Nat.blt a.e a.r && Nat.blt a.r a.t && Nat.blt a.t a.y &&
  match u with
  | .notIn => !(Nat.beq a.c a.q || Nat.beq a.c a.w || Nat.beq a.c a.e || Nat.beq a.c a.r || Nat.beq a.c a.t || Nat.beq a.c a.y)
  | .leW => Nat.ble a.c a.w | .leR => Nat.ble a.c a.r | .leT => Nat.ble a.c a.t
def outside (L : Lim) (l : List Rec) : List Nat := (l.filter fun a => !inside L a).map Rec.id
def rejected (L : Lim) (u : Rule) (l : List Rec) : List Nat := (l.filter fun a => !chi L u a).map Rec.id
''')
B=dict(S1=(39,39,'notIn'),S2=(36,8,'leW'),S3=(39,39,'notIn'),S4=(40,40,'notIn'),S5=(42,42,'notIn'),S6=(45,45,'notIn'),S7=(49,49,'notIn'),S8=(45,45,'notIn'),S9=(34,10,'leT'),S10=(37,8,'leR'),S11=(37,7,'leR'))
tot=0; names=[]; laws=[]
for s,(N,K,u) in B.items():
    P(f'def {s}_lim : Lim := ⟨'+', '.join(f'{a},{b}' for a,b in LIM[s])+'⟩')
    P(f'theorem {s}_law : {s}_lim = ⟨1,{N}-5, 2,{N}-4, 3,{N}-3, 4,{N}-2, 5,{N}-1, 6,{N}, 1,{K}⟩ := by decide +kernel'); laws.append(f'{s}_law')
for s,(N,K,u) in B.items():
    R=[[int(x) for x in (a[0],*a[2:9])] for a in raw if seg[int(a[0])]==s]
    for j in range(0,len(R),100):
        C=R[j:j+100]; n=f'{s}_{j//100}'; tot+=len(C); names.append(n)
        P(f'def {n} : List Rec := [',',\n '.join('⟨'+','.join(map(str,r))+'⟩' for r in C),']',sep='')
        ids=lambda X: ', '.join(str(r[0]) for r in C if r[0] in X)
        P(f'theorem {n}_ok : {n}.length = {len(C)} ∧ outside {s}_lim {n} = [{ids(FAR)}] ∧ rejected {s}_lim .{u} {n} = [{ids(REJ)}] := by decide +kernel')
P('theorem total : '+' + '.join(n+'.length' for n in names)+f' = {tot} := by decide +kernel')
P(f'#print axioms total\n#eval IO.println s!"records checked: {tot}, chunks: {len(names)}"')
for n in laws+[n+'_ok' for n in names]: P(f'#print axioms {n}')
