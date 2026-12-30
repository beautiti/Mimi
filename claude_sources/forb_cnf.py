#!/usr/bin/env python3
"""forb(m): "a feedback-free network on m components has MORE than m(m-1)/2 arcs" as DIMACS CNF (UNSAT = the bound holds).
Usage: forb_cnf.py M K > out.cnf   (K = arcs demanded). Spec SHA-256 is written in the header."""
import sys
m,K=int(sys.argv[1]),int(sys.argv[2]); n=0; C=[]
def v():
    global n; n+=1; return n
P=[(i,j) for i in range(m) for j in range(m) if i!=j]
e={p:v() for p in P}; r={p:v() for p in P}          # arc, "there is a path"
for i,j in P:
    C.append([-e[i,j],r[i,j]]); C.append([-r[i,j],-r[j,i]])   # arc is a path; no circular path
    for k in range(m):
        if k not in(i,j): C.append([-r[i,j],-r[j,k],r[i,k]])  # paths compose
prev=None                                            # s[c] true -> at least c arcs among those seen
for t,p in enumerate(P):
    s={c:v() for c in range(1,K+1)}
    for c in s:
        a=[prev[c]] if prev else []
        C.append([-s[c],e[p]]+a)
        if c>1: C.append([-s[c]]+([prev[c-1]] if prev else [])+a)
    prev=s
C.append([prev[K]])
print("c Spec SHA-256 f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f")
print(f"c feedback-free network, {m} components, at least {K} arcs"); print("p cnf",n,len(C))
for c in C: print(*c,0)
