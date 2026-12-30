"""verify_answers_4558.py -- two new tests on ALL records of the raw file, each record against the bounds of its own structure.
  chi_D           legality of every record, cell by cell ; writes bounds.tsv, cells.tsv, records.tsv
  verify_answers  engine, encoding, sums, sieves, counter ; writes z.tsv
Usage: python3 verify_answers_4558.py chi_D|verify_answers RAW.xlsx STAGE2.csv DEFINITIONS_KIM2.md SYSTEM_MAP_FORMAL.md OUTDIR
Read from the documents:
  N, K, n and the Abc rule per structure : DEFINITIONS_KIM2.md, section 6a table ; the Abc rule again in its section 10.2
  structure dates, N, K (3.2) ; Abc rule (law M4) ; observed ranges (M2) : SYSTEM_MAP_FORMAL.md
Typed here, and compared with the text of SYSTEM_MAP_FORMAL.md (section 0-INPUT):
  law M1  k <= x_k <= N-6+k ; law M3  1 <= C <= K
Typed here, and compared with both documents: TABLE, the lower and upper bound of every cell in every structure.
The filters use the numbers of TABLE. A cell is LOW (under its lower bound), HIGH (over its upper bound) or OK.
A record with a LOW or HIGH cell, a broken order or a broken Abc rule is REJECTED.
chi_D(record) = 7 cells inside their bounds AND Q<W<E<R<T<Y AND the Abc rule of the structure.
Values are taken from the raw columns as they are, not sorted. No record is dropped.
Two implementations of z = K*rank + (C-1):  A binomial formula ; B position in an enumerated list (no binomials).
PASS/FAIL = a check with an expected value ; VALUE = a count, nothing expected ; NOTE = a gap in the documents.
Strict: a FAIL outside sections 1-CHI_D and 5-SIEVE is an error of the input or of the test, and stops the run at once.
A FAIL in those two sections is a result about a record: it is reported and the run goes on to the last record.
Exit code: 0 no FAIL ; 1 the run is complete and records failed ; 2 stopped on an error."""
import csv, hashlib, re, sys, warnings
from math import comb
import numpy as np, openpyxl
warnings.simplefilter('ignore')
MODE, RAW, STAGE2, KIM2, MAP, OUT = sys.argv[1:7]
assert MODE in ('chi_D', 'verify_answers')
COL = ['Q', 'W', 'E', 'R', 'T', 'Y', 'Abc']; PAIRS = ['QW', 'WE', 'ER', 'RT', 'TY']
res = []
def check(sec, name, cond):
    res.append(bool(cond)); print(f"[{'PASS' if cond else 'FAIL'}] {sec} | {name}")
    if not cond and sec not in ('1-CHI_D', '5-SIEVE'): print('STOPPED on the first error.'); sys.exit(2)
def value(sec, name): print(f'[VALUE] {sec} | {name}')
print('verify_answers_4558.py', MODE)
for p in sys.argv[2:6]: print('sha256', hashlib.sha256(open(p, 'rb').read()).hexdigest(), p.split('/')[-1])
print()

# ---------- the filters: records, lower-upper bound of each cell, Abc rule (notin = not one of the six ; W = Abc<=W) ----------
TABLE = '''
#    n     Q     W     E     R     T     Y     Abc   rule
S1   170   1-34  2-35  3-36  4-37  5-38  6-39  1-39  notin
S2   3     1-31  2-32  3-33  4-34  5-35  6-36  1-8   W
S3   521   1-34  2-35  3-36  4-37  5-38  6-39  1-39  notin
S4   230   1-35  2-36  3-37  4-38  5-39  6-40  1-40  notin
S5   230   1-37  2-38  3-39  4-40  5-41  6-42  1-42  notin
S6   147   1-40  2-41  3-42  4-43  5-44  6-45  1-45  notin
S7   354   1-44  2-45  3-46  4-47  5-48  6-49  1-49  notin
S8   384   1-40  2-41  3-42  4-43  5-44  6-45  1-45  notin
S9   549   1-29  2-30  3-31  4-32  5-33  6-34  1-10  T
S10  221   1-32  2-33  3-34  4-35  5-36  6-37  1-8   R
S11  1749  1-32  2-33  3-34  4-35  5-36  6-37  1-7   R
'''
# ---------- the same, read from the documents ----------
clean = lambda s: re.sub('[\u200e\u200f\u202a-\u202e\u2066-\u2069*]', '', s).strip()
cells = lambda line: [clean(c) for c in re.split(r'(?<!\\)\|', line.strip().strip('|'))]
SUB = {'x' + '₁₂₃₄₅₆'[i]: i for i in range(6)}
B, DATES, SEEN, R102, RMAP, LAW = {}, {}, {}, {}, {}, {}
def names(t): return [f'S{i}' for a, b in re.findall(r'S(\d+)(?:–S(\d+))?', t) for i in range(int(a), int(b or a) + 1)]
def rule_in(t): m = re.search(r'C ∉ x|C ≤ (x[₁-₆])', t); return None if m.group(0) == 'C ∉ x' else SUB[m.group(1)]
for line in open(KIM2, encoding='utf-8'):
    c = cells(line)
    if len(c) == 10 and re.fullmatch(r'S\d+', c[0]):
        num = [int(re.sub(r'\D', '', x)) for x in c[1:9]]
        r = c[9]; rule = None if r == 'C ∉ x' else SUB[r.replace('C ≤ ', '')]
        assert c[0] not in B
        B[c[0]] = dict(n=num[0], N=num[1], K=num[2], L0=num[3], D=num[4], OM=num[5], rule=rule)
    elif len(c) == 3 and names(c[0]) and re.match(r'C [∉≤]', c[1]):
        for s in names(c[0]): assert s not in R102; R102[s] = rule_in(c[1])
for line in open(MAP, encoding='utf-8'):
    c = cells(line)
    m = re.match(r'חוק (M[13]) ', clean(line))
    if m: LAW.setdefault(m.group(1), clean(line))
    if len(c) == 2 and names(c[0]) and re.match(r'`C [∉≤]', c[1]):
        for s in names(c[0]): assert s not in RMAP; RMAP[s] = rule_in(c[1])
    if not re.fullmatch(r'S\d+', c[0]): continue
    if len(c) == 7 and re.fullmatch(r'\d{4}-\d\d-\d\d', c[1]) and c[0] not in DATES: DATES[c[0]] = (c[1], c[2], int(c[3]), int(c[4]))
    if len(c) == 8 and all(re.fullmatch(r'\d+–\d+', x) for x in c[1:]) and c[0] not in SEEN: SEEN[c[0]] = [tuple(map(int, x.split('–'))) for x in c[1:]]
ST = [f'S{i}' for i in range(1, 12)]
for s in ST: B[s]['doc'] = [(k, B[s]['N'] - 6 + k) for k in range(1, 7)] + [(1, B[s]['K'])]
for row in TABLE.strip().splitlines()[1:]:
    c = row.split(); B[c[0]].update(tn=int(c[1]), lim=[tuple(map(int, x.split('-'))) for x in c[2:9]], trule=None if c[9] == 'notin' else COL.index(c[9]))
def rule_ok(s, x, c): j = B[s]['rule']; return c not in x if j is None else c <= x[j]
def rule_name(s): j = B[s]['rule']; return 'C notin x' if j is None else f'C<={COL[j]}'
def chi_parts(s, v):
    cel = ['LOW' if a < lo else 'HIGH' if a > hi else 'OK' for a, (lo, hi) in zip(v, B[s]['lim'])]
    order = [v[i] < v[i+1] for i in range(5)]
    return cel, order, rule_ok(s, v[:6], v[6])
def chi(s, v): cel, o, r = chi_parts(s, v); return all(x == 'OK' for x in cel) and all(o) and r

# ---------- records ----------
S = '0-INPUT'
raw = [r[:9] for r in openpyxl.load_workbook(RAW, read_only=True).active.iter_rows(values_only=True)]
head, raw = [str(x).strip() for x in raw[0]], raw[1:]
check(S, f'raw column names are {head[2:9]}', head[2:9] == ['Q', 'W', 'E', 'R', 'T', 'y', 'Abc'])
whole = lambda x: type(x) is int or type(x) is str and x.strip().isascii() and x.strip().isdigit()
check(S, 'every id and value cell of the raw file is a whole number', all(whole(x) for a in raw for x in (a[0], *a[2:9])))
seg = list(csv.DictReader(open(STAGE2)))[::-1]
day = lambda d: d.strftime('%Y-%m-%d') if hasattr(d, 'strftime') else '-'.join(d.strip().split('/')[::-1])
REC = [(int(a[0]), day(a[1]), [int(x) for x in a[2:9]]) for a in raw]
check(S, f'raw file holds {len(REC)} records (expected 4558)', len(REC) == 4558)
check(S, 'record ids are all different', len({r[0] for r in REC}) == len(REC))
check(S, 'stage2 has the same ids, dates and 7 values as the raw file, row by row', len(seg) == len(REC) and all(int(b['id']) == i and b['date'] == d and [int(b[k]) for k in ('Q','W','E','R','T','y','Abc')] == v for (i, d, v), b in zip(REC, seg)))
STR = [b['segment'] for b in seg]
check(S, 'structure by the document dates == structure by the stage2 segment column, for every record', all([s for s in ST if DATES[s][0] <= d <= DATES[s][1]] == [t] for (_, d, _), t in zip(REC, STR)))
for s in ST:
    k = STR.count(s); check(S, f'{s}: {k} records, document says {B[s]["n"]}', k == B[s]['n'])
check(S, 'N and K agree between the two documents and stage2, for every structure', all((B[s]['N'], B[s]['K']) == DATES[s][2:] and {(int(b['N_A']), int(b['K'])) for b in seg if b['segment'] == s} == {(B[s]['N'], B[s]['K'])} for s in ST))
check(S, 'law M1 in SYSTEM_MAP_FORMAL.md is the formula used here: k <= x_k <= N-6+k, k = 1..6', '`k ≤ x_k ≤ N_A − 6 + k`, `k = 1..6`' in LAW['M1'])
check(S, 'law M3 in SYSTEM_MAP_FORMAL.md is the formula used here: 1 <= C <= K', '`1 ≤ C ≤ K_r`' in LAW['M3'])
for s in ST:
    for k in range(7): check(S, f'{s} {COL[k]}: filter {B[s]["lim"][k][0]}..{B[s]["lim"][k][1]} in TABLE == the documents', B[s]['lim'][k] == B[s]['doc'][k])
    check(S, f'{s}: number of records and Abc rule in TABLE == the documents', (B[s]['tn'], B[s]['trule']) == (B[s]['n'], B[s]['rule']))
for s in ST:
    check(S, f'{s}: Abc rule {rule_name(s)} is the same in DEFINITIONS_KIM2.md 6a and 10.2', s in R102 and R102[s] == B[s]['rule'])
    if s in RMAP: check(S, f'{s}: Abc rule {rule_name(s)} is the same in SYSTEM_MAP_FORMAL.md law M4', RMAP[s] == B[s]['rule'])
    else: print(f'[NOTE] {S} | {s}: SYSTEM_MAP_FORMAL.md law M4 gives no Abc rule for this structure')
print()

# ---------- chi_D, cell by cell ----------
S = '1-CHI_D'
P = [chi_parts(s, v) for s, (_, _, v) in zip(STR, REC)]
CHI = [all(x == 'OK' for x in c) and all(o) and r for c, o, r in P]
IND = [all(x == 'OK' for x in c) and all(o) for c, o, r in P]
for i, ok in enumerate(CHI):
    if not ok:
        c, o, r = P[i]; v = REC[i][2]; L = B[STR[i]]['lim']
        print(f'[REJECTED] {S} | id {REC[i][0]} {REC[i][1]} {STR[i]} {tuple(v)} :', ' ; '.join([f'{COL[k]}={v[k]} {c[k]}, bounds {L[k][0]}..{L[k][1]}' for k in range(7) if c[k] != 'OK'] + [f'order {PAIRS[k][0]}<{PAIRS[k][1]} broken: {PAIRS[k][0]}={v[k]}, {PAIRS[k][1]}={v[k+1]}' for k in range(5) if not o[k]] + ([] if r else [f'Abc rule {rule_name(STR[i])} broken: Abc={v[6]}'])))
inside = sum(all(x == 'OK' for x in c) for c, _, _ in P)
value(S, f'records with all 7 cells inside the bounds of their structure: {inside} of {len(REC)} ; outside: {len(REC)-inside}')
value(S, f'records accepted by chi_D (bounds, order, Abc rule): {sum(CHI)} of {len(REC)} ; rejected: {len(REC)-sum(CHI)}')
print()
if MODE == 'chi_D':
    with open(f'{OUT}/cells.tsv', 'w') as f:
        print('structure', 'cell', 'lower', 'upper', 'records', 'OK', 'LOW', 'HIGH', 'raw_min', 'raw_max', 'M2_lower', 'M2_upper', 'outside_M2', sep='\t', file=f)
        for s in ST:
            I = [i for i in range(len(REC)) if STR[i] == s]
            for k in range(7):
                lo, hi = B[s]['lim'][k]; q = [P[i][0][k] for i in I]; vals = [REC[i][2][k] for i in I]
                m = SEEN.get(s); a, b = m[k] if m else ('NA', 'NA')
                print(s, COL[k], lo, hi, len(I), q.count('OK'), q.count('LOW'), q.count('HIGH'), min(vals), max(vals), a, b, sum(not a <= x <= b for x in vals) if m else 'NA', sep='\t', file=f)
                check(S, f'{s} {COL[k]}: {q.count("OK")} of {len(I)} inside {lo}..{hi} ; below {q.count("LOW")} ; above {q.count("HIGH")}', q.count('OK') == len(I))
            for k in range(5):
                n = sum(P[i][1][k] for i in I); check(S, f'{s} {PAIRS[k][0]}<{PAIRS[k][1]}: {n} of {len(I)}', n == len(I))
            n = sum(P[i][2] for i in I); check(S, f'{s} Abc rule {rule_name(s)}: {n} of {len(I)}', n == len(I))
            n = sum(CHI[i] for i in I); check(S, f'{s} chi_D accepts {n} of {len(I)}', n == len(I))
    check(S, f'ALL: chi_D accepts {sum(CHI)} of {len(REC)}', all(CHI))
    print()

    with open(f'{OUT}/records.tsv', 'w') as f:
        print('id', 'structure', *COL, *PAIRS, 'abc_rule', 'in_D', 'chi', sep='\t', file=f)
        for i, (c, o, r) in enumerate(P): print(REC[i][0], STR[i], *c, *map(int, o), int(r), int(IND[i]), int(CHI[i]), sep='\t', file=f)
    with open(f'{OUT}/bounds.tsv', 'w') as f:
        print('structure', 'n', *COL, 'abc_rule', sep='\t', file=f)
        for s in ST: print(s, B[s]['n'], *[f'{a}-{b}' for a, b in B[s]['lim']], rule_name(s), sep='\t', file=f)
else:
    value('4-ENCODE', f'records accepted by chi_D and encoded: {sum(CHI)} of {len(REC)} ; not encoded, because z is defined only on D: id {[REC[i][0] for i in range(len(REC)) if not CHI[i]]}')
    print()
    # ---------- engine: every 6-set, no binomials ----------
    S = '3-ENGINE'
    def enum(k, top):          # all k-subsets of 1..top, ordered by their largest element first
        if k == 1: return np.arange(1, top + 1, dtype=np.uint8)[:, None]
        low = enum(k - 1, top - 1); mx = low[:, -1]
        return np.vstack([np.hstack([p := low[:np.searchsorted(mx, m)], np.full((len(p), 1), m, np.uint8)]) for m in range(k, top + 1)])
    SETS = enum(6, 49)
    KEY = np.zeros(len(SETS), np.int64)
    for k in range(6): KEY |= np.int64(1) << SETS[:, k].astype(np.int64)
    SIZE = {s: int(np.searchsorted(SETS[:, 5], B[s]['N'], 'right')) for s in ST}
    check(S, 'enumerated list: strictly increasing in colex order, no repeats', bool((np.diff(KEY) > 0).all()))
    CB = np.array([[comb(a - 1, i) if a else 0 for a in range(50)] for i in range(1, 7)], dtype=np.int64)
    check(S, f'rank formula == position in the list, for all {len(SETS):,} six-sets of 1..49', bool((sum(CB[k][SETS[:, k]] for k in range(6)) == np.arange(len(SETS))).all()))
    rankA = lambda x: sum(comb(a - 1, i + 1) for i, a in enumerate(x))
    def rankB(x): m = sum(1 << a for a in x); p = int(np.searchsorted(KEY, m)); assert KEY[p] == m; return p
    def decA(s, z):
        r, c = divmod(z, B[s]['K']); o = []
        for k in range(6, 0, -1):
            a = k
            while comb(a, k) <= r: a += 1
            o.append(a); r -= comb(a - 1, k)
        return o[::-1] + [c + 1]
    decB = lambda s, z: [int(a) for a in SETS[z // B[s]['K']]] + [z % B[s]['K'] + 1]
    for s in ST:
        b, X = B[s], SETS[:SIZE[s]]
        check(S, f'{s}: {SIZE[s]:,} six-sets, document says {b["L0"]:,} ; |D| = {SIZE[s]*b["K"]:,}, document says {b["D"]:,}', SIZE[s] == b['L0'] == comb(b['N'], 6) and SIZE[s] * b['K'] == b['D'])
        om = int((b['K'] - (X <= b['K']).sum(1)).sum()) if b['rule'] is None else int(np.minimum(X[:, b['rule']], b['K']).sum())
        check(S, f'{s}: (six-set, Abc) pairs that satisfy the Abc rule, counted over the enumerated list by a formula: {om:,}, document says {b["OM"]:,}', om == b['OM'])
    print()

    # ---------- encoding of the accepted records ----------
    S = '4-ENCODE'
    ZA, ZB = {}, {}
    for i, ok in enumerate(CHI):
        if ok: v = REC[i][2]; K = B[STR[i]]['K']; ZA[i] = K * rankA(v[:6]) + v[6] - 1; ZB[i] = K * rankB(v[:6]) + v[6] - 1
    for s in ST:
        I = [i for i in ZA if STR[i] == s]; n = len(I)
        check(S, f'{s}: z_A == z_B in {sum(ZA[i] == ZB[i] for i in I)} of {n} accepted records', all(ZA[i] == ZB[i] for i in I))
        check(S, f'{s}: decode(z) gives the record back, by A and by B, in {sum(decA(s, ZA[i]) == decB(s, ZB[i]) == REC[i][2] for i in I)} of {n}', all(decA(s, ZA[i]) == decB(s, ZB[i]) == REC[i][2] for i in I))
        J = [i for i in I if ZA[i] + 1 < B[s]['D']]
        check(S, f'{s}: decode(z+1) is the same by A and by B in {sum(decA(s, ZA[i]+1) == decB(s, ZB[i]+1) for i in J)} of {len(J)}', all(decA(s, ZA[i]+1) == decB(s, ZB[i]+1) for i in J))
    print()

    # ---------- sums, sieves, counter ----------
    S = '5-SIEVE'
    gaps = lambda x, N: [x[0]-1] + [x[k+1]-x[k] for k in range(5)] + [N-x[5]]
    slack = lambda x, N: [x[0]-1] + [x[k+1]-x[k]-1 for k in range(5)] + [N-x[5]]
    for s in ST:
        N = B[s]['N']; I = [i for i in range(len(REC)) if STR[i] == s]; A = [i for i in I if CHI[i]]; V = [REC[i][2] for i in A]
        check(S, f'{s}: slacks are all >= 0 and sum to N-6 = {N-6}, gaps sum to N-1 = {N-1}, in {len(A)} accepted records', all(min(slack(v[:6], N)) >= 0 and sum(slack(v[:6], N)) == N-6 and sum(gaps(v[:6], N)) == N-1 for v in V))
        check(S, f'{s}: Abc equals at most one of Q..Y in every record', all(REC[i][2][:6].count(REC[i][2][6]) <= 1 for i in I))
        value(S, f'{s}: Abc is one of Q..Y in {sum(REC[i][2][6] in REC[i][2][:6] for i in I)} of {len(I)} records')
        value(S, f'{s}: z increases in {sum(ZA[b] > ZA[a] for a, b in zip(A, A[1:]))} of {len(A)-1} consecutive accepted records, raw file order')
    print()
    S = '6-COUNTER'
    for s in ST:
        n, k, z, out, same = STR.count(s), 0, 0, [], True
        while len(out) < 14:
            v = decB(s, z)
            if chi(s, v):
                k += 1
                if k > n: out.append((z, tuple(v))); same &= decA(s, z) == v
            z += 1
        check(S, f'{s}: points #{n+1}..#{n+14} accepted by chi_D, counting from z=0, are the same by A and by B', same)
        value(S, f'{s}: #{n+1} is z={out[0][0]} {out[0][1]} ; #{n+14} is z={out[-1][0]} {out[-1][1]}')
    print()
    with open(f'{OUT}/z.tsv', 'w') as f:
        print('id', 'structure', 'z_A', 'z_B', sep='\t', file=f)
        for i in range(len(REC)): print(REC[i][0], STR[i], ZA.get(i, 'NA'), ZB.get(i, 'NA'), sep='\t', file=f)
print(f'TOTAL: {len(res)} checks, {sum(res)} PASS, {len(res)-sum(res)} FAIL.')
sys.exit(0 if all(res) else 1)
