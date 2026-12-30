import S11Data
/-! Formal definition of the system and what follows from it. Lean 4 core only. -/
namespace Asa

/-! ## 1. Definition. Three separate parts: space, law, boundary. -/

/-- A system with `n` components, whole states `S`, memory `M`, inputs `U`. -/
structure System (n : Nat) (S M U : Type) where
  -- space
  comp  : Fin n → S → Nat                       -- value of a component
  ext   : ∀ s s', (∀ i, comp i s = comp i s') → s = s'
  adm   : S → Prop                              -- admissible states
  -- law: candidates, then choice
  cand  : S → M → U → S → Prop
  sel   : S → M → U → S
  mem   : S → M → U → M
  -- boundary
  reset : U → Bool
  init  : U → M
  -- goal
  goal  : S → Prop
  -- coherence
  sel_cand : ∀ s m u, adm s → cand s m u (sel s m u)
  cand_adm : ∀ s m u s', cand s m u s' → adm s'

namespace System
variable {n : Nat} {S M U : Type} (Y : System n S M U)

def live (m : M) (u : U) : M := if Y.reset u then Y.init u else m
def step (p : S × M) (u : U) : S × M :=
  let m := Y.live p.2 u
  (Y.sel p.1 m u, Y.mem p.1 m u)
def run (p : S × M) : List U → S × M
  | [] => p
  | u :: w => run (Y.step p u) w

/-- Admissibility is preserved along every run. -/
theorem run_adm (w : List U) : ∀ p : S × M, Y.adm p.1 → Y.adm (Y.run p w).1 := by
  induction w with
  | nil => intro p h; exact h
  | cons u w ih => intro p h; exact ih _ (Y.cand_adm _ _ _ _ (Y.sel_cand _ _ _ h))

/-- After a reset the past memory has no effect. -/
theorem reset_forgets (s : S) (m m' : M) (u : U) (h : Y.reset u = true) :
    Y.step (s, m) u = Y.step (s, m') u := by simp [step, live, h]

/-! ### Clauses of the owner's definition, one predicate each -/

/-- next state from `s` with memory `m` under input `u` (the boundary rule is applied first) -/
def next (s : S) (m : M) (u : U) : S := (Y.step (s, m) u).1
/-- component `i` influences component `j` under input `u` -/
def InflAt (u : U) (i j : Fin n) : Prop :=
  ∃ s s' m, Y.adm s ∧ Y.adm s' ∧ (∀ k, k ≠ i → Y.comp k s = Y.comp k s') ∧
    Y.comp j (Y.next s m u) ≠ Y.comp j (Y.next s' m u)
def Infl (i j : Fin n) : Prop := ∃ u, Y.InflAt u i j
def PathN : Nat → Fin n → Fin n → Prop
  | 0, i, j => Y.Infl i j
  | k+1, i, j => ∃ l, Y.Infl i l ∧ PathN k l j
/-- "components related to each other" -/
def Linked : Prop := ∀ i, ∃ j, j ≠ i ∧ (Y.Infl i j ∨ Y.Infl j i)
/-- "acting together for a common goal" -/
def Purposeful : Prop := ∀ s m, Y.adm s → ∃ w, Y.goal (Y.run (s, m) w).1
/-- "greater than the sum of its parts": the law is not a list of separate component laws -/
def Holistic : Prop :=
  ¬ ∃ f : Fin n → Nat → M → U → Nat, ∀ s m u i, Y.adm s → Y.comp i (Y.next s m u) = f i (Y.comp i s) m u
/-- "feedback": a directed influence cycle through two different components -/
def Feedback : Prop := ∃ i j : Fin n, i ≠ j ∧ (∃ a : Fin n, Y.PathN a i j) ∧ (∃ b : Fin n, Y.PathN b j i)
def distL (s s' : S) : List (Fin n) → Nat
  | [] => 0
  | i :: l => ((Y.comp i s - Y.comp i s') + (Y.comp i s' - Y.comp i s)) + distL s s' l
def dist (s s' : S) : Nat := Y.distL s s' (List.ofFn id)
def Moves (r : Nat → Nat → Prop) : Prop :=
  ∃ s s' m u, Y.adm s ∧ Y.adm s' ∧ Y.dist s s' ≠ 0 ∧ r (Y.dist s s') (Y.dist (Y.next s m u) (Y.next s' m u))
/-- positive feedback: a difference grows -/
def Amplifies : Prop := Y.Moves (fun a b => a < b)
/-- negative feedback: a difference shrinks -/
def Damps : Prop := Y.Moves (fun a b => b < a)
/-- "a small change may have a large effect, a similar effect, or none" -/
def Nonlinear : Prop := Y.Amplifies ∧ Y.Moves (fun a b => a = b) ∧ Y.Moves (fun _ b => b = 0)
/-- "same input, different result, by history" (hysteresis) -/
def History : Prop := ∃ s m m' u, Y.adm s ∧ Y.next s m u ≠ Y.next s m' u
/-- "links appear, change and vanish" -/
def DynamicNet : Prop := ∃ u u' i j, Y.InflAt u i j ∧ ¬ Y.InflAt u' i j
/-- "emergence": the goal is not a property of any one component -/
def Emergent : Prop := ∀ i, ∃ s s', Y.adm s ∧ Y.adm s' ∧ Y.comp i s = Y.comp i s' ∧ Y.goal s ∧ ¬ Y.goal s'
/-- "no stable equilibrium" -/
def NoEquilibrium : Prop := ∀ s m, Y.adm s → ∃ u, Y.next s m u ≠ s
/-- "second-order change": i moves j, j moves k -/
def SecondOrder : Prop := ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Y.Infl i j ∧ Y.Infl j k
/-- the law with component `i` stuck -/
def Stuck (i : Fin n) (s : S) (m : M) (u : U) (s' : S) : Prop :=
  Y.comp i s' = Y.comp i s ∧ ∀ j, j ≠ i → Y.comp j s' = Y.comp j (Y.next s m u)
def CriticalAt (i : Fin n) : Prop :=
  ∃ s m u, Y.adm s ∧ Y.goal (Y.next s m u) ∧ ∀ s', Y.Stuck i s m u s' → ¬ Y.goal s'
/-- "failure of one component may disrupt the whole" -/
def Critical : Prop := ∃ i, Y.CriticalAt i
/-- "redundancy": the failure of `i` alone never costs the goal -/
def Redundant (i : Fin n) : Prop := ¬ Y.CriticalAt i
/-- "tight / loose coupling": all / no ordered pairs of different components are linked -/
def Tight : Prop := ∀ i j, i ≠ j → Y.Infl i j
def Loose : Prop := ∀ i j, i ≠ j → ¬ Y.Infl i j

/-- THE DEFINITION: the nine independent clauses. -/
structure IsSystem : Prop where
  linked : Y.Linked
  purposeful : Y.Purposeful
  feedback : Y.Feedback
  nonlinear : Y.Nonlinear
  history : Y.History
  dynamicNet : Y.DynamicNet
  emergent : Y.Emergent
  noEquilibrium : Y.NoEquilibrium
  critical : Y.Critical

/-! ### Clauses that follow from the nine -/
theorem not_infl_of_local (f : Fin n → Nat → M → U → Nat)
    (h : ∀ s m u i, Y.adm s → Y.comp i (Y.next s m u) = f i (Y.comp i s) m u)
    {i j : Fin n} (hij : i ≠ j) : ¬ Y.Infl i j := by
  rintro ⟨u, s, s', m, a, a', e, d⟩
  exact d (by rw [h s m u j a, h s' m u j a', e j (Ne.symm hij)])
theorem path_eq_of_local (f : Fin n → Nat → M → U → Nat)
    (h : ∀ s m u i, Y.adm s → Y.comp i (Y.next s m u) = f i (Y.comp i s) m u) :
    ∀ k (i j : Fin n), Y.PathN k i j → i = j := by
  intro k; induction k with
  | zero => intro i j p; exact Classical.byContradiction fun c => Y.not_infl_of_local f h c p
  | succ k ih =>
    rintro i j ⟨l, p, q⟩
    have : i = l := Classical.byContradiction fun c => Y.not_infl_of_local f h c p
    rw [this]; exact ih l j q
/-- Feedback implies "greater than the sum of its parts". -/
theorem holistic_of_feedback (h : Y.Feedback) : Y.Holistic := by
  rintro ⟨f, hf⟩; obtain ⟨i, j, hij, ⟨a, pa⟩, _⟩ := h
  exact hij (Y.path_eq_of_local f hf a i j pa)
/-- Nonlinearity contains negative feedback. -/
theorem damps_of_nonlinear (h : Y.Nonlinear) : Y.Damps := by
  obtain ⟨_, _, s, s', m, u, a, a', d, z⟩ := h
  exact ⟨s, s', m, u, a, a', d, by show _ < _; rw [z]; exact Nat.pos_of_ne_zero d⟩

end System

/-! ### Patterns, on an observed sequence `c : Nat → Nat` -/
def Constant (c : Nat → Nat) := ∀ t, c (t+1) = c t
def LinearOn (c : Nat → Nat) (a b : Nat) := ∃ d : Int, ∀ t, a ≤ t → t < b → (c (t+1) : Int) - c t = d
def Periodic (c : Nat → Nat) := ∃ p, 0 < p ∧ ∀ t, c (t+p) = c t
def Converges (c : Nat → Nat) := ∃ v N, ∀ t, N ≤ t → c t = v
def Diverges (c : Nat → Nat) := ∀ B, ∃ N, ∀ t, N ≤ t → B < c t
def Staircase (c : Nat → Nat) := (∀ t, c t ≤ c (t+1)) ∧ (∀ T, ∃ t, T ≤ t ∧ c t = c (t+1)) ∧ (∀ T, ∃ t, T ≤ t ∧ c t < c (t+1))
def SCurve (c : Nat → Nat) := (∀ t, c t ≤ c (t+1)) ∧ Converges c ∧
  ∃ m, (∀ t, t < m → c (t+1) - c t ≤ c (t+2) - c (t+1)) ∧ (∀ t, m ≤ t → c (t+2) - c (t+1) ≤ c (t+1) - c t)
def Chaotic (c : Nat → Nat) := (∃ B, ∀ t, c t ≤ B) ∧ ¬ ∃ p N, 0 < p ∧ ∀ t, N ≤ t → c (t+p) = c t

theorem not_diverges_of_bounded (c : Nat → Nat) (B : Nat) (h : ∀ t, c t ≤ B) : ¬ Diverges c := by
  intro d; obtain ⟨N, hN⟩ := d B; exact absurd (hN N (Nat.le_refl N)) (Nat.not_lt.mpr (h N))

/-! ## 2. Pigeonhole, and the finite-machine lower bound -/
theorem length_le_of_nodup : ∀ (k : Nat) (l : List Nat), l.Nodup → (∀ a ∈ l, a < k) → l.length ≤ k := by
  intro k; induction k with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl 0
    | cons a l => exact absurd (h a (List.mem_cons_self a l)) (Nat.not_lt_zero a)
  | succ k ih =>
    intro l nd h
    have h1 := ih (l.erase k) (nd.erase k) (fun a ha => by
      have := h a (List.mem_of_mem_erase ha)
      have ne : a ≠ k := fun e => by subst e; exact (nd.not_mem_erase) ha
      omega)
    have : l.length - 1 ≤ (l.erase k).length := by rw [List.length_erase]; split <;> omega
    omega

/-- Mealy machine with states `0..k-1`. -/
structure Mealy (k : Nat) (A : Type) where
  start : Fin k
  δ : Fin k → A → Fin k
  out : Fin k → A → Nat
namespace Mealy
variable {k : Nat} {A : Type} (X : Mealy k A)
def go (q : Fin k) : List A → Fin k
  | [] => q
  | a :: w => go (X.δ q a) w
def outs (q : Fin k) : List A → List Nat
  | [] => []
  | a :: w => X.out q a :: outs (X.δ q a) w
theorem outs_drop : ∀ (p : Nat) (q : Fin k) (w : List A), (X.outs q w).drop p = X.outs (X.go q (w.take p)) (w.drop p) := by
  intro p; induction p with
  | zero => intro q w; simp [go]
  | succ p ih => intro q w; cases w with
    | nil => simp [outs]
    | cons a w => simp [outs, go, ih]
theorem outs_take : ∀ (p : Nat) (q : Fin k) (w : List A), (X.outs q w).take p = X.outs q (w.take p) := by
  intro p; induction p with
  | zero => intro q w; simp [outs]
  | succ p ih => intro q w; cases w with
    | nil => simp [outs]
    | cons a w => simp [outs, ih]
/-- If the same input word occurs at every position of `P` and the outputs there have distinct codes,
the machine has at least `P.length` states. -/
theorem states_ge (w : List A) (y : List Nat) (hy : X.outs X.start w = y) (l : Nat) (v : List A) (P : List Nat)
    (code : List Nat → Nat) (hv : ∀ p ∈ P, (w.drop p).take l = v)
    (hd : (P.map fun p => code ((y.drop p).take l)).Pairwise (· < ·)) : P.length ≤ k := by
  let st : Nat → Fin k := fun p => X.go X.start (w.take p)
  have key : ∀ p ∈ P, code ((y.drop p).take l) = code (X.outs (st p) v) := by
    intro p hp; rw [← hy, outs_drop, outs_take, hv p hp]
  have nd : (P.map fun p => (st p).val).Nodup := by
    rw [List.Nodup, List.pairwise_map]; rw [List.pairwise_map] at hd
    refine hd.imp_of_mem ?_
    intro a b ha hb hab e
    rw [key a ha, key b hb, Fin.ext e] at hab
    exact Nat.lt_irrefl _ hab
  have := length_le_of_nodup k _ nd (by
    intro a ha; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact (st p).isLt)
  simpa using this
end Mealy

def incr : List Nat → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true
theorem pairwise_of_incr : ∀ l, incr l = true → l.Pairwise (· < ·) := by
  intro l; induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih => cases l with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b l =>
      intro h; simp only [incr, Bool.and_eq_true] at h
      have hab : a < b := by simpa [Nat.blt_eq] using h.1
      have t := ih h.2
      refine List.Pairwise.cons ?_ t
      intro c hc; cases hc with
      | head => exact hab
      | tail _ hc => exact Nat.lt_trans hab (List.rel_of_pairwise_cons t hc)

/-- Clock word of S11: (weekday number of the record, days until the next record). -/
def clock : List (Nat × List Nat × Nat) → List (Nat × Nat)
  | a :: b :: l => (a.1 % 7, b.1 - a.1) :: clock (b :: l)
  | _ => []
def code (l : List Nat) : Nat := l.foldl (fun a c => 8 * a + c) 0
def clockWord := clock records
def outC := records.tail.map (fun r => r.2.2)

set_option maxRecDepth 100000 in
theorem witness_word : (witness.all fun p => decide ((clockWord.drop p).take 5 = word5)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem witness_out : incr (witness.map fun p => code ((outC.drop p).take 5)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem witness_length : witness.length = 348 := by decide +kernel

/-- Every finite machine that reads the calendar and outputs the C column of S11 has at least 348 states. -/
theorem S11_C_needs_348_states {k : Nat} (X : Mealy k (Nat × Nat)) (h : X.outs X.start clockWord = outC) : 348 ≤ k := by
  rw [← witness_length]
  exact X.states_ge clockWord outC h 5 word5 witness code
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp witness_word p hp)) (pairwise_of_incr _ witness_out)

/-! ## 3. Δ up to relabelling: positive and negative characterization -/
/-- Δ as 0/1 words: `v` of length 37 with six ones. -/
def Delta (v : List Bool) : Prop := v.length = 37 ∧ v.count true = 6
theorem count_add (v : List Bool) : v.count true + v.count false = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => cases a <;> simp [List.count_cons] <;> omega
/-- Negative: Δ = the words of length 37 that avoid 1⁷ and 0³² as sub-words. -/
theorem Delta_iff_avoid (v : List Bool) : Delta v ↔
    v.length = 37 ∧ ¬ (List.replicate 7 true).Sublist v ∧ ¬ (List.replicate 32 false).Sublist v := by
  rw [← List.le_count_iff_replicate_sublist, ← List.le_count_iff_replicate_sublist]
  have := count_add v; unfold Delta; omega
/-- Neither forbidden word can be dropped. -/
theorem avoid_minimal :
    (∃ v : List Bool, v.length = 37 ∧ ¬ (List.replicate 7 true).Sublist v ∧ ¬ Delta v) ∧
    (∃ v : List Bool, v.length = 37 ∧ ¬ (List.replicate 32 false).Sublist v ∧ ¬ Delta v) := by
  refine ⟨⟨List.replicate 37 false, by decide, ?_, ?_⟩, ⟨List.replicate 37 true, by decide, ?_, ?_⟩⟩
  · rw [← List.le_count_iff_replicate_sublist]; decide
  · unfold Delta; decide
  · rw [← List.le_count_iff_replicate_sublist]; decide
  · unfold Delta; decide
/-- Isomorphism: Δ is closed under every permutation of the 37 positions and is a single orbit. -/
theorem Delta_perm {v w : List Bool} (p : v.Perm w) : Delta v ↔ Delta w := by
  unfold Delta; rw [p.length_eq, p.count_eq]
theorem Delta_one_orbit {v w : List Bool} (h : Delta v) (h' : Delta w) : v.Perm w := by
  rw [List.perm_iff_count]; intro a
  have := count_add v; have := count_add w; unfold Delta at *
  cases a <;> omega

def gen : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (gen n 0).map (false :: ·)
  | n+1, k+1 => (gen n k).map (true :: ·) ++ (gen n (k+1)).map (false :: ·)
theorem mem_gen : ∀ n k v, v ∈ gen n k ↔ v.length = n ∧ v.count true = k := by
  intro n; induction n with
  | zero => intro k v; cases k <;> cases v <;> simp [gen]
  | succ n ih => intro k v; cases k <;> cases v with
    | nil => simp [gen]
    | cons a v => cases a <;> simp [gen, ih, List.count_cons]
theorem nodup_map_cons (a : Bool) (l : List (List Bool)) (h : l.Nodup) : (l.map (a :: ·)).Nodup := by
  rw [List.Nodup, List.pairwise_map]; exact h.imp (fun h e => h (List.cons.inj e).2)
theorem nodup_gen : ∀ n k, (gen n k).Nodup := by
  intro n; induction n with
  | zero => intro k; cases k <;> simp [gen]
  | succ n ih => intro k; cases k with
    | zero => exact nodup_map_cons _ _ (ih 0)
    | succ k =>
      unfold gen; rw [List.Nodup, List.pairwise_append]
      refine ⟨nodup_map_cons _ _ (ih k), nodup_map_cons _ _ (ih (k+1)), ?_⟩
      intro v h v' h' ev; subst ev; obtain ⟨_, _, e⟩ := List.mem_map.mp h; obtain ⟨_, _, e'⟩ := List.mem_map.mp h'
      rw [← e] at e'; exact absurd (List.cons.inj e').1 (by decide)
def nextRow : List Nat → List Nat
  | a :: b :: l => (a + b) :: nextRow (b :: l)
  | l => l
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ch n k + ch n (k+1)
theorem length_gen : ∀ n k, (gen n k).length = ch n k := by
  intro n; induction n with
  | zero => intro k; cases k <;> simp [gen, ch]
  | succ n ih => intro k; cases k with
    | zero => simp [gen, ih, ch]
    | succ k => simp [gen, ih, ch]
/-- |Δ| = 2,324,784. -/
theorem card_Delta : (gen 37 6).length = 2324784 ∧ (gen 37 6).Nodup ∧ ∀ v, v ∈ gen 37 6 ↔ Delta v :=
  ⟨by rw [length_gen]; decide +kernel, nodup_gen _ _, mem_gen 37 6⟩

/-! ### The rule C ≤ x₄ is not invariant under relabelling: it depends on the order of 1..37 -/
def Rule (v : List Bool) (C : Nat) : Prop := (v.take (C - 1)).count true ≤ 3
theorem rule_depends_on_order : ∃ v w : List Bool, Delta v ∧ v.Perm w ∧ ¬ Rule v 7 ∧ Rule w 7 := by
  refine ⟨List.replicate 6 true ++ List.replicate 31 false, List.replicate 31 false ++ List.replicate 6 true, ?_, List.perm_append_comm, ?_, ?_⟩
  · unfold Delta; decide
  · unfold Rule; decide
  · unfold Rule; decide

end Asa
