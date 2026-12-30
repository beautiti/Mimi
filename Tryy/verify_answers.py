"""verify_answers.py — verifies every claim in the 6 direct answers.
Two independent implementations of the z-order:
  A: closed formula  z = 7*sum C(x_k-1,k) + (c-1)   and its inverse (unrank)
  B: brute force     list all 2,324,784 six-sets, sort them in colex order (by reversed tuple),
                     z = 7*position + (c-1)     -- no binomial formula used
Usage: python3 verify_answers.py table7_sorted.csv"""
import csv, sys, itertools, hashlib
from math import comb

P = sys.argv[1]
ROWS = [tuple(int(r[c]) for c in ['Q','W','E','R','T','Y','ABC']) for r in csv.DictReader(open(P))]
res = []
def check(sec, name, cond):
    res.append(bool(cond)); print(f"[{'PASS' if cond else 'FAIL'}] {sec} | {name}")
print('verify_answers.py'); print('sha256 data', hashlib.sha256(open(P, 'rb').read()).hexdigest()); print()

# ---------- implementation A ----------
def zA(row): a, c = row[:6], row[6]; return 7*sum(comb(a[k]-1, k+1) for k in range(6)) + c - 1
def unrankA(r):
    o = []
    for k in range(6, 0, -1):
        v = k
        while comb(v, k) <= r: v += 1
        o.append(v); r -= comb(v-1, k)
    return tuple(sorted(o))
def decA(z): return unrankA(z // 7) + (z % 7 + 1,)
# ---------- implementation B (brute force, no binomials) ----------
SETS = sorted(itertools.combinations(range(1, 38), 6), key=lambda a: a[::-1])   # colex order
POS = {a: i for i, a in enumerate(SETS)}
def zB(row): return 7*POS[row[:6]] + row[6] - 1
def decB(z): return SETS[z // 7] + (z % 7 + 1,)
chi = lambda r: 1 <= r[0] < r[1] < r[2] < r[3] < r[4] < r[5] <= 37 and 1 <= r[6] <= 7
gaps = lambda a: (a[0]-1,) + tuple(a[k+1]-a[k] for k in range(5)) + (37-a[5],)
slack = lambda a: (a[0]-1,) + tuple(a[k+1]-a[k]-1 for k in range(5)) + (37-a[5],)

S = '0-ENGINE'
check(S, f'|Delta| enumerated = {len(SETS):,} = C(37,6)', len(SETS) == comb(37, 6))
check(S, 'implementation A == implementation B for all 328 data rows', all(zA(r) == zB(r) for r in ROWS))
check(S, 'A and B agree on every 6-set of Delta (rank formula == brute-force position)', all(sum(comb(a[k]-1, k+1) for k in range(6)) == i for i, a in enumerate(SETS)))
print()

# ---------- answer 1 ----------
S = '1-CHI_D'
check(S, 'chi_D accepts 328 of 328 data rows', sum(chi(r) for r in ROWS) == 328)
cnt = sum(1 for a in SETS for c in range(1, 8) if chi(a + (c,)))
check(S, f'chi_D accepts {cnt:,} points of the space = 7*C(37,6)', cnt == 7*comb(37, 6) == 16273488)
check(S, 'chi_D rejects (5,9,9,21,22,28,1)', not chi((5, 9, 9, 21, 22, 28, 1)))
print()

# ---------- answers 2, 3, 6: continuation from z(row 328) ----------
S = '2-CONTINUE'
z328 = zA(ROWS[-1])
check(S, f'row 328 = {ROWS[-1]}, z_A = {z328:,}, z_B = {zB(ROWS[-1]):,}, claimed 2,249,807', z328 == zB(ROWS[-1]) == 2249807)
CLAIM2 = {329:(5,9,12,21,22,28,2),330:(5,9,12,21,22,28,3),331:(5,9,12,21,22,28,4),332:(5,9,12,21,22,28,5),333:(5,9,12,21,22,28,6),
          334:(5,9,12,21,22,28,7),335:(6,9,12,21,22,28,1),336:(6,9,12,21,22,28,2),337:(6,9,12,21,22,28,3),338:(6,9,12,21,22,28,4),
          339:(6,9,12,21,22,28,5),340:(6,9,12,21,22,28,6),341:(6,9,12,21,22,28,7),342:(7,9,12,21,22,28,1)}
for n, row in CLAIM2.items():
    z = z328 + (n - 328)
    check(S, f'row {n}: z={z:,} -> A:{decA(z)} B:{decB(z)} claimed {row}; chi_D=1', decA(z) == decB(z) == row and chi(row))
S = '3-LOOP'
z = z328; loop_out = {}
for n in range(329, 343):
    z += 1; loop_out[n] = decA(z)
check(S, 'loop "z += 1; decode(z)" from z(328) reproduces the table of answer 2 (14 rows)', loop_out == CLAIM2)
S = '6-SORT'
check(S, 'within-row sort Q<W<E<R<T<Y holds in 328 of 328 rows', sum(all(r[k] < r[k+1] for k in range(5)) for r in ROWS) == 328)
check(S, 'continuing in increasing z order from row 328 gives the table of answer 2', all(decB(z328 + i) == CLAIM2[328 + i] for i in range(1, 15)))
print()

# ---------- answer 4 ----------
S = '4-SIEVE'
check(S, f'c in A holds in {sum(r[6] in r[:6] for r in ROWS)} of 328 rows (claimed 57)', sum(r[6] in r[:6] for r in ROWS) == 57)
check(S, 'D6 (c equals at most one of Q..Y) holds in 328 of 328 rows', all(sum(v == r[6] for v in r[:6]) <= 1 for r in ROWS))
check(S, f'sum(slack(A)) over all rows = {sorted(set(sum(slack(r[:6])) for r in ROWS))} (claimed always 31)', {sum(slack(r[:6])) for r in ROWS} == {31})
check(S, 'sum(slack(A)) == 31 for every 6-set of Delta', all(sum(slack(a)) == 31 for a in SETS))
check(S, 'sum(gaps(A)) == 36 for every 6-set of Delta', all(sum(gaps(a)) == 36 for a in SETS))
up = sum(zA(ROWS[i+1]) > zA(ROWS[i]) for i in range(327))
check(S, f'z increases in {up} of 327 transitions (claimed 156)', up == 156)
def counter(gate, target):
    k = 0
    for z in range(16273488):
        r = decB(z)
        if gate(r):
            k += 1
            if k == target: return r
sieve4 = lambda r: r[6] in r[:6] and r[6] <= r[5] and sum(gaps(r[:6])) == 36
r329 = counter(sieve4, 329)
check(S, f'counter with sieve (c in A, c<=Y, sum gaps=36): passing #329 = {r329} (claimed (1,2,3,4,7,10,1))', r329 == (1, 2, 3, 4, 7, 10, 1))
sieve4_slack = lambda r: r[6] in r[:6] and r[6] <= r[5] and sum(slack(r[:6])) == 36
check(S, 'counter with sum(slack)==36: no point passes (0 of 16,273,488)', not any(sieve4_slack(decB(z)) for z in range(0, 16273488, 1)))
print()

# ---------- answer 5 ----------
S = '5-COUNTER'
gate5 = lambda r: all(r[k] < r[k+1] for k in range(5)) and sum(gaps(r[:6])) == 36 and r[6] <= r[5]
CLAIM5 = {n: ((2,4,5,6,7,9) if n <= 335 else (3,4,5,6,7,9)) + (((n-329) % 7) + 1,) for n in range(329, 343)}
k = 0; out5 = {}; zs = {}
for z in range(16273488):
    r = decB(z)
    if gate5(r):
        k += 1
        if k >= 329: out5[k] = r; zs[k] = z
        if k == 342: break
for n in range(329, 343):
    check(S, f'passing #{n}: z={zs[n]} -> {out5[n]} (claimed {CLAIM5[n]}, z={n})', out5[n] == CLAIM5[n] and zs[n] == n and decA(zs[n]) == out5[n])
rej = [z for z in range(16273488) if not gate5(decB(z))]
check(S, f'the gate rejects exactly {len(rej)} point(s) of the space: {[decB(z) for z in rej]}', rej == [6])
print()
print(f'TOTAL: {len(res)} checks, {sum(res)} PASS, {len(res)-sum(res)} FAIL.')
