#!/usr/bin/env python3
"""models.json -> Models.lean : tables only; Lean re-checks every clause."""
import json,sys
J=json.load(open(sys.argv[1]))
N=[('Linked','linked'),('Purposeful','purposeful'),('Feedback','feedback'),('Nonlinear','nonlinear'),('History','history'),('DynamicNet','dynamicNet'),('Emergent','emergent'),('NoEquilibrium','noEquilibrium'),('Critical','critical')]
key={'Nonlinear':'Amplifies'}
def words(sel,mem,goal):
    W={(s,m):[] for s in range(8) for m in(0,1) if goal[s]}
    while 1:
        new={}
        for s in range(8):
            for m in(0,1):
                if (s,m) in W: continue
                for u in(0,1):
                    l=0 if u else m; q=(sel[s*4+l*2+u],mem[s*4+l*2+u])
                    if q in W: new[(s,m)]=[u]+W[q]; break
        if not new: break
        W.update(new)
    return W
o=["import Asa","namespace Asa","namespace Small","open System"]
def model(nm,t):
    sel,mem,goal=t; W=words(*t)
    o.append(f"abbrev {nm} : System 3 (Fin 8) (Fin 2) (Fin 2) := mk {sel} {mem} {[int(b) for b in goal]}")
    o.append(f"def {nm}W : List (List (Fin 2)) := {[W.get((s,m),[]) for s in range(8) for m in(0,1)]}")
    return W
o.append(open(sys.argv[2]).read())
model('good',J['ALL'])
def pos(nm,P):
    return f"purposeful_of {nm} {nm}W (by decide +kernel)" if P=='Purposeful' else "by unfold %s; decide +kernel"%nm if 0 else "by decide +kernel"
o.append("/-- The nine clauses are jointly satisfiable. -/\ntheorem good_isSystem : good.IsSystem :=\n  ⟨"+", ".join(pos('good',P) for P,_ in N)+"⟩")
for P,_ in N:
    k=key.get(P,P); nm='no'+P; W=model(nm,J[k])
    if P=='Purposeful':
        bad=[int((s,m) not in W) for s in range(8) for m in(0,1)]
        neg=f"not_purposeful_of {nm} {bad} (by decide +kernel) (by decide +kernel)"
    else: neg="by decide +kernel"
    oth=[Q for Q,_ in N if Q!=P]
    o.append(f"/-- Clause {P} does not follow from the other eight. -/\ntheorem independent_{P} : (" +" ∧ ".join(f"{nm}.{Q}" for Q in oth)+f") ∧ ¬ {nm}.{P} :=\n  ⟨⟨"+", ".join(pos(nm,Q) for Q in oth)+f"⟩, {neg}⟩")
o.append("end Small\nend Asa"); print("\n".join(o))
