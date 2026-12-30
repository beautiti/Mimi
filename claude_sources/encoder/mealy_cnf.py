#!/usr/bin/env python3
"""CNF: is there a K-state Mealy machine (d,o) with one start state such that reading the clock word
a_1..a_L over A = {(weekday before, days elapsed)} it outputs C_2..C_{L+1} of the S11 records?
usage: mealy_cnf.py CSV K OUT [sb]
Vars: X(t,q) state before step t; T(q,a,p) transition; O(q,a,c) output.
Every satisfying machine gives a model and conversely (without sb). 'sb' numbers states by first
appearance: any machine can be so renamed, so satisfiability is unchanged."""
import csv,sys,datetime
f,K,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]; sb='sb' in sys.argv[4:]
R=[(datetime.date.fromisoformat(r['date']).toordinal(),int(r['Abc'])) for r in csv.DictReader(open(f)) if r['segment']=='S11']
assert len(R)==1749 and all(a[0]<b[0] for a,b in zip(R,R[1:]))
w=[(a[0]%7,b[0]-a[0]) for a,b in zip(R,R[1:])]; y=[b[1]-1 for b in R[1:]]
S=sorted(set(w)); I={s:i for i,s in enumerate(S)}; w=[I[s] for s in w]; L=len(w); m=len(S)
X=lambda t,q:1+t*K+q
b1=(L+1)*K; T=lambda q,a,p:1+b1+(q*m+a)*K+p
b2=b1+K*m*K; O=lambda q,a,c:1+b2+(q*m+a)*7+c
n=b2+K*m*7; C=[]
def one(l): C.append(l); C.extend([-l[i],-l[j]] for i in range(len(l)) for j in range(i))
for t in range(L+1): one([X(t,q) for q in range(K)])
for q in range(K):
  for a in range(m): one([T(q,a,p) for p in range(K)]); one([O(q,a,c) for c in range(7)])
C.append([X(0,0)])
for t in range(L):
  for q in range(K):
    C.append([-X(t,q),O(q,w[t],y[t])])
    for p in range(K): C.append([-X(t,q),-T(q,w[t],p),X(t+1,p)])
if sb:
  s=lambda t,q:1+n+t*K+q; N=n+(L+1)*K
  for t in range(L+1):
    for q in range(K):
      if t==0: C+=[[-s(0,q),X(0,q)],[s(0,q),-X(0,q)]]
      else: C+=[[-s(t,q),s(t-1,q),X(t,q)],[s(t,q),-s(t-1,q)],[s(t,q),-X(t,q)]]
      if q and t: C.append([-X(t,q),s(t-1,q-1)])
  n=N
with open(out,'w') as h:
  h.write(f"p cnf {n} {len(C)}\n"); h.writelines(' '.join(map(str,c))+' 0\n' for c in C)
print(f"K={K} steps={L} clock_symbols={m} vars={n} clauses={len(C)} sb={sb}")
