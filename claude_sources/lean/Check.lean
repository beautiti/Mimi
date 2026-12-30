import Patterns
import Lean
/-! Prints the definition and theorems, and fails on any axiom outside Lean's three standard ones.
Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n := 0; let mut lines : Array String := #[]
  for (c, info) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless [`Definition, `Species, `Example, `Patterns].contains mods[i.toNat]! do continue
    -- skip compiler code (`_elambda_1`, `_cstage2`, ...); every theorem is checked with all that it depends on
    if c.isInternal && !(info matches .thmInfo _) then continue
    if info matches .axiomInfo _ then throwError "axiom declared: {c}"
    let ax ← liftCoreM (collectAxioms c)
    for a in ax do unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses {a}"
    if info matches .thmInfo _ then
      n := n + 1
      unless c.isInternal do lines := lines.push s!"{c}: {ax.toList}"
  for l in lines.qsort (· < ·) do logInfo l
  logInfo m!"AXIOM CHECK PASSED: {n} theorems, only propext, Classical.choice, Quot.sound"
#print Asa.Str
#print Asa.Str.Core
#print Asa.Str.after
#print Asa.Str.IsSystem
#print Asa.Str.CoreAvoids
#print Asa.Str.Avoids
#check @Asa.Str.isSystem_iff_avoids
#check @Asa.Str.feedback_iff_contains_cycle
#check @Asa.forb_cycles
#check @Asa.Str.feedback_of_many_arcs
#check @Asa.Str.nonlinear_not_affine
#check @Asa.Str.isSystem_everywhere
#check @Asa.avoid_exact
#check @Asa.feedback_not_avoid
#check @Asa.Str.map_id
#check @Asa.Str.map_comp
#check @Asa.Str.isSystem_iso
#check @Asa.Example.isSystem
#check @Asa.Example.components_matter
#check @Asa.secondOrder_mono
