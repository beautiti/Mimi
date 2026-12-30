#!/usr/bin/env python3
"""Search 3-bit systems (S=Fin 8,M=Fin 2,U=Fin 2; reset on u=1 to memory 0) for a model of every clause and,
per clause, a model of all the others in which that clause fails. Emits Lean tables; Lean re-checks everything."""
import random,itertools,sys
B=lambda s,i:s>>i&1
D=lambda a,b:bin(a^b).count('1')
def props(sel,mem,goal):
    R=range(8); I=range(3); live=lambda m,u:0 if u else m; f=lambda s,m,u:sel[s*4+live(m,u)*2+u]
    inf={(u,i,j) for u in(0,1) for i in I for j in I for s in R for m in(0,1) if B(f(s,m,u),j)!=B(f(s^(1<<i),m,u),j)}
    G={(i,j) for _,i,j in inf}
    reach={0:set(G)}
    for a in(1,2): reach[a]={(i,j) for i,l in G for l2,j in reach[a-1] if l==l2}
    rr=set().union(*reach.values())
    ok={(s,m) for s in R for m in(0,1)}; good=set()
    # purposeful: some word (possibly empty) reaches goal
    good={(s,m) for s,m in ok if goal[s]}
    while 1:
        new={(s,m) for s,m in ok-good if any((f(s,live(m,u),u),mem[s*4+live(m,u)*2+u]) in good for u in(0,1))}
        if not new:break
        good|=new
    mv=[(D(s,t),D(f(s,m,u),f(t,m,u))) for s in R for t in R if s!=t for m in(0,1) for u in(0,1)]
    crit=any(goal[f(s,m,u)] and not goal[(f(s,m,u)&~(1<<i))|(s&(1<<i))] for i in I for s in R for m in(0,1) for u in(0,1))
    return dict(Linked=all(any(j!=i and ((i,j) in G or (j,i) in G) for j in I) for i in I),
     Purposeful=len(good)==16, Holistic=any(i!=j for i,j in G) ,
     Feedback=any((i,j) in rr and (j,i) in rr for i in I for j in I if i!=j),
     Amplifies=any(a<b for a,b in mv),Keeps=any(a==b for a,b in mv),Erases=any(b==0 for a,b in mv),Damps=any(a>b for a,b in mv),
     History=any(f(s,0,u)!=f(s,1,u) for s in R for u in(0,1)),
     DynamicNet=any(((0,i,j) in inf)!=((1,i,j) in inf) for i in I for j in I),
     Emergent=all(any(B(s,i)==B(t,i) and goal[s] and not goal[t] for s in R for t in R) for i in I),
     NoEquilibrium=all(any(f(s,m,u)!=s for u in(0,1)) for s in R for m in(0,1)),
     SecondOrder=any(len({i,j,k})==3 and (i,j) in G and (j,k) in G for i in I for j in I for k in I),
     Critical=crit)
if __name__=='__main__':
    rnd=random.Random(7); names=None; found={}; miss={}
    import time; t0=time.time()
    def gen():
        k=rnd.random()
        if k<.4: # structured: bitwise simple functions
            def bit():
                c=[rnd.random()<.35 for _ in range(6)]; t=rnd.choice(['x','a','o'])
                def g(s,m,u):
                    v=[B(s,i) for i in range(3)]+[m,u]; v=[a for a,b in zip(v,c) if b]
                    r=(sum(v)&1) if t=='x' else int(all(v)) if t=='a' else int(any(v)); return r^c[5]
                return g
            gs=[bit() for _ in range(3)]; sel=[sum(g(s,m,u)<<i for i,g in enumerate(gs)) for s in range(8) for m in(0,1) for u in(0,1)]
            if rnd.random()<.5:
                for _ in range(rnd.randint(1,4)): sel[rnd.randrange(32)]=rnd.randrange(8)
        else: sel=[rnd.randrange(8) for _ in range(32)]
        q=rnd.random(); return sel,[rnd.randrange(2) for _ in range(32)],[rnd.random()<q for _ in range(8)]
    while time.time()-t0<40:
        s=gen(); p=props(*s); bad=[k for k in p if not p[k]]
        if not bad: found.setdefault('ALL',s)
        for k in p: 
            if k in bad: miss[k]=min(miss.get(k,(99,None,None)),(len([b for b in bad if b not in ('SecondOrder','Holistic','Damps')]),bad,s),key=lambda z:z[0])
    print('ALL' in found); 
    for k,v in miss.items(): print(k,v[0],v[1])
    import json; json.dump(dict(ALL=found['ALL'],**{k:v[2] for k,v in miss.items() if v[0]==1 or k=='Linked'}),open(sys.argv[1],'w'))
