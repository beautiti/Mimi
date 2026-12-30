import Asa
namespace Asa
namespace Small
open System
instance decEx {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ i, P i) :=
  decidable_of_iff (¬ ∀ i, ¬ P i) ⟨fun h => Classical.byContradiction fun c => h fun i hi => c ⟨i, hi⟩, fun ⟨i, hi⟩ h => h i hi⟩
def tab (l : List Nat) (k : Nat) (n : Nat) [NeZero n] : Fin n := Fin.ofNat' n (l.getD k 0)
def bit (i : Fin 3) (s : Fin 8) : Nat := s.val / 2 ^ i.val % 2
/-- three bits, two memory values, two inputs; input 1 resets the memory to 0 -/
def mk (sel mem goal : List Nat) : System 3 (Fin 8) (Fin 2) (Fin 2) where
  comp := bit
  ext := by decide +kernel
  adm := fun _ => True
  cand := fun s m u s' => s' = tab sel (s.val*4 + m.val*2 + u.val) 8
  sel := fun s m u => tab sel (s.val*4 + m.val*2 + u.val) 8
  mem := fun s m u => tab mem (s.val*4 + m.val*2 + u.val) 2
  reset := fun u => u.val == 1
  init := fun _ => 0
  goal := fun s => goal.getD s.val 0 = 1
  sel_cand := fun _ _ _ _ => rfl
  cand_adm := fun _ _ _ _ _ => trivial
section
variable (a b c : List Nat)
instance (s : Fin 8) : Decidable ((mk a b c).adm s) := isTrue trivial
instance (s : Fin 8) : Decidable ((mk a b c).goal s) := inferInstanceAs (Decidable (_ = _))
instance (u i j) : Decidable ((mk a b c).InflAt u i j) := by unfold InflAt; infer_instance
instance (i j) : Decidable ((mk a b c).Infl i j) := by unfold Infl; infer_instance
instance decPath : ∀ k i j, Decidable ((mk a b c).PathN k i j)
  | 0, i, j => inferInstanceAs (Decidable ((mk a b c).Infl i j))
  | k+1, i, j => have := decPath k; inferInstanceAs (Decidable (∃ l, (mk a b c).Infl i l ∧ (mk a b c).PathN k l j))
instance : Decidable (mk a b c).Linked := by unfold Linked; infer_instance
instance : Decidable (mk a b c).Feedback := by unfold Feedback; infer_instance
instance (r : Nat → Nat → Prop) [∀ x y, Decidable (r x y)] : Decidable ((mk a b c).Moves r) := by unfold Moves; infer_instance
instance : Decidable (mk a b c).Nonlinear := by unfold Nonlinear Amplifies; infer_instance
instance : Decidable (mk a b c).History := by unfold History; infer_instance
instance : Decidable (mk a b c).DynamicNet := by unfold DynamicNet; infer_instance
instance : Decidable (mk a b c).Emergent := by unfold Emergent; infer_instance
instance : Decidable (mk a b c).NoEquilibrium := by unfold NoEquilibrium; infer_instance
instance (i s m u s') : Decidable ((mk a b c).Stuck i s m u s') := by unfold Stuck; infer_instance
instance (i) : Decidable ((mk a b c).CriticalAt i) := by unfold CriticalAt; infer_instance
instance : Decidable (mk a b c).Critical := by unfold Critical; infer_instance
end
theorem purposeful_of (Y : System 3 (Fin 8) (Fin 2) (Fin 2)) (W : List (List (Fin 2)))
    (h : ∀ s m, Y.goal (Y.run (s, m) (W.getD (s.val*2 + m.val) [])).1) : Y.Purposeful := fun s m _ => ⟨_, h s m⟩
/-- a set of pairs closed under every step and disjoint from the goal -/
theorem not_purposeful_of (Y : System 3 (Fin 8) (Fin 2) (Fin 2)) (B : List Nat)
    (hc : ∀ (s : Fin 8) (m : Fin 2), B.getD (s.val*2 + m.val) 0 = 1 → ¬ Y.goal s ∧ ∀ u, B.getD ((Y.step (s, m) u).1.val*2 + (Y.step (s, m) u).2.val) 0 = 1)
    (hn : ∃ (s : Fin 8) (m : Fin 2), B.getD (s.val*2 + m.val) 0 = 1 ∧ Y.adm s) : ¬ Y.Purposeful := by
  intro P; obtain ⟨s, m, hb, ha⟩ := hn; obtain ⟨w, hw⟩ := P s m ha
  have : ∀ (w : List (Fin 2)) (p : Fin 8 × Fin 2), B.getD (p.1.val*2 + p.2.val) 0 = 1 → ¬ Y.goal (Y.run p w).1 := by
    intro w; induction w with
    | nil => intro p h; exact (hc p.1 p.2 h).1
    | cons u w ih => intro p h; exact ih _ ((hc p.1 p.2 h).2 u)
  exact this w (s, m) hb hw

abbrev good : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [0, 3, 7, 6, 0, 3, 7, 6, 0, 3, 7, 6, 6, 3, 2, 6, 6, 7, 3, 2, 6, 6, 3, 2, 6, 7, 3, 2, 6, 7, 3, 2] [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1] [0, 1, 1, 1, 1, 0, 1, 1]
def goodW : List (List (Fin 2)) := [[1], [0], [], [], [], [], [], [], [], [], [0], [0], [], [], [], []]
/-- The nine clauses are jointly satisfiable. -/
theorem good_isSystem : good.IsSystem :=
  ⟨by decide +kernel, purposeful_of good goodW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
abbrev noLinked : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [5, 5, 5, 5, 4, 4, 4, 4, 7, 7, 3, 3, 6, 6, 2, 2, 7, 7, 7, 7, 6, 6, 6, 6, 7, 7, 3, 3, 6, 6, 2, 2] [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] [1, 0, 1, 0, 0, 1, 0, 1]
def noLinkedW : List (List (Fin 2)) := [[], [], [0, 0], [0, 0], [], [], [0, 1], [0], [0], [0], [], [], [0], [1], [], []]
/-- Clause Linked does not follow from the other eight. -/
theorem independent_Linked : (noLinked.Purposeful ∧ noLinked.Feedback ∧ noLinked.Nonlinear ∧ noLinked.History ∧ noLinked.DynamicNet ∧ noLinked.Emergent ∧ noLinked.NoEquilibrium ∧ noLinked.Critical) ∧ ¬ noLinked.Linked :=
  ⟨⟨purposeful_of noLinked noLinkedW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noPurposeful : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [0, 4, 4, 4, 0, 7, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 6, 6, 7, 4, 6, 6, 4, 4, 7, 7, 4, 4, 7, 7] [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0] [0, 1, 1, 1, 0, 0, 0, 1]
def noPurposefulW : List (List (Fin 2)) := [[], [], [], [], [], [], [], [], [], [], [0], [], [], [0], [], []]
/-- Clause Purposeful does not follow from the other eight. -/
theorem independent_Purposeful : (noPurposeful.Linked ∧ noPurposeful.Feedback ∧ noPurposeful.Nonlinear ∧ noPurposeful.History ∧ noPurposeful.DynamicNet ∧ noPurposeful.Emergent ∧ noPurposeful.NoEquilibrium ∧ noPurposeful.Critical) ∧ ¬ noPurposeful.Purposeful :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, not_purposeful_of noPurposeful [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] (by decide +kernel) (by decide +kernel)⟩
abbrev noFeedback : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 5, 5, 4, 4, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3] [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] [0, 0, 1, 0, 0, 1, 0, 0]
def noFeedbackW : List (List (Fin 2)) := [[0, 0], [0, 0], [0, 0], [0, 1], [], [], [0, 0, 0, 0], [0], [0, 0, 0], [0, 0, 0], [], [], [0], [1], [0], [1]]
/-- Clause Feedback does not follow from the other eight. -/
theorem independent_Feedback : (noFeedback.Linked ∧ noFeedback.Purposeful ∧ noFeedback.Nonlinear ∧ noFeedback.History ∧ noFeedback.DynamicNet ∧ noFeedback.Emergent ∧ noFeedback.NoEquilibrium ∧ noFeedback.Critical) ∧ ¬ noFeedback.Feedback :=
  ⟨⟨by decide +kernel, purposeful_of noFeedback noFeedbackW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noNonlinear : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [2, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 7, 5, 7, 5] [1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1] [0, 1, 1, 1, 0, 0, 1, 0]
def noNonlinearW : List (List (Fin 2)) := [[0], [0], [], [], [], [], [], [], [0], [0], [0], [0], [], [], [1, 0], [1, 0]]
/-- Clause Nonlinear does not follow from the other eight. -/
theorem independent_Nonlinear : (noNonlinear.Linked ∧ noNonlinear.Purposeful ∧ noNonlinear.Feedback ∧ noNonlinear.History ∧ noNonlinear.DynamicNet ∧ noNonlinear.Emergent ∧ noNonlinear.NoEquilibrium ∧ noNonlinear.Critical) ∧ ¬ noNonlinear.Nonlinear :=
  ⟨⟨by decide +kernel, purposeful_of noNonlinear noNonlinearW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noHistory : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [0, 1, 0, 1, 1, 5, 1, 0, 6, 7, 6, 7, 7, 6, 7, 6, 0, 1, 0, 1, 1, 0, 1, 2, 6, 7, 6, 7, 7, 6, 7, 6] [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] [1, 1, 0, 0, 0, 1, 1, 0]
def noHistoryW : List (List (Fin 2)) := [[], [], [], [], [0], [0], [1], [1], [0], [0], [], [], [], [], [1], [1]]
/-- Clause History does not follow from the other eight. -/
theorem independent_History : (noHistory.Linked ∧ noHistory.Purposeful ∧ noHistory.Feedback ∧ noHistory.Nonlinear ∧ noHistory.DynamicNet ∧ noHistory.Emergent ∧ noHistory.NoEquilibrium ∧ noHistory.Critical) ∧ ¬ noHistory.History :=
  ⟨⟨by decide +kernel, purposeful_of noHistory noHistoryW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noDynamicNet : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [3, 3, 1, 1, 4, 4, 4, 2, 5, 5, 5, 5, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0] [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1] [1, 0, 0, 0, 0, 1, 0, 0]
def noDynamicNetW : List (List (Fin 2)) := [[], [], [0, 0, 0], [0, 0, 0], [0], [0], [0], [0], [0, 0], [0], [], [], [0, 0, 0], [0, 0], [0], [0]]
/-- Clause DynamicNet does not follow from the other eight. -/
theorem independent_DynamicNet : (noDynamicNet.Linked ∧ noDynamicNet.Purposeful ∧ noDynamicNet.Feedback ∧ noDynamicNet.Nonlinear ∧ noDynamicNet.History ∧ noDynamicNet.Emergent ∧ noDynamicNet.NoEquilibrium ∧ noDynamicNet.Critical) ∧ ¬ noDynamicNet.DynamicNet :=
  ⟨⟨by decide +kernel, purposeful_of noDynamicNet noDynamicNetW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noEmergent : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [5, 1, 0, 0, 7, 4, 6, 2, 3, 1, 7, 2, 3, 4, 5, 2, 0, 1, 7, 4, 6, 2, 2, 0, 0, 0, 4, 0, 1, 0, 0, 1] [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0] [0, 0, 0, 0, 1, 1, 1, 1]
def noEmergentW : List (List (Fin 2)) := [[0], [0, 0], [0], [0], [0, 1], [0], [1], [0], [], [], [], [], [], [], [], []]
/-- Clause Emergent does not follow from the other eight. -/
theorem independent_Emergent : (noEmergent.Linked ∧ noEmergent.Purposeful ∧ noEmergent.Feedback ∧ noEmergent.Nonlinear ∧ noEmergent.History ∧ noEmergent.DynamicNet ∧ noEmergent.NoEquilibrium ∧ noEmergent.Critical) ∧ ¬ noEmergent.Emergent :=
  ⟨⟨by decide +kernel, purposeful_of noEmergent noEmergentW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noNoEquilibrium : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [6, 5, 1, 6, 7, 6, 1, 2, 2, 2, 0, 2, 7, 2, 7, 5, 2, 2, 0, 0, 1, 2, 6, 3, 3, 0, 4, 3, 4, 3, 5, 4] [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0] [0, 1, 1, 1, 0, 0, 0, 0]
def noNoEquilibriumW : List (List (Fin 2)) := [[0, 0], [0], [], [], [], [], [], [], [0], [1], [0], [1], [0], [0, 1], [1], [1]]
/-- Clause NoEquilibrium does not follow from the other eight. -/
theorem independent_NoEquilibrium : (noNoEquilibrium.Linked ∧ noNoEquilibrium.Purposeful ∧ noNoEquilibrium.Feedback ∧ noNoEquilibrium.Nonlinear ∧ noNoEquilibrium.History ∧ noNoEquilibrium.DynamicNet ∧ noNoEquilibrium.Emergent ∧ noNoEquilibrium.Critical) ∧ ¬ noNoEquilibrium.NoEquilibrium :=
  ⟨⟨by decide +kernel, purposeful_of noNoEquilibrium noNoEquilibriumW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
abbrev noCritical : System 3 (Fin 8) (Fin 2) (Fin 2) := mk [0, 4, 3, 3, 0, 0, 3, 3, 0, 0, 3, 6, 5, 4, 7, 7, 2, 2, 3, 0, 2, 2, 3, 3, 2, 2, 3, 3, 6, 6, 7, 7] [1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] [1, 1, 1, 1, 0, 0, 1, 1]
def noCriticalW : List (List (Fin 2)) := [[], [], [], [], [], [], [], [], [0], [0], [0], [0], [], [], [], []]
/-- Clause Critical does not follow from the other eight. -/
theorem independent_Critical : (noCritical.Linked ∧ noCritical.Purposeful ∧ noCritical.Feedback ∧ noCritical.Nonlinear ∧ noCritical.History ∧ noCritical.DynamicNet ∧ noCritical.Emergent ∧ noCritical.NoEquilibrium) ∧ ¬ noCritical.Critical :=
  ⟨⟨by decide +kernel, purposeful_of noCritical noCriticalW (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
end Small
end Asa
