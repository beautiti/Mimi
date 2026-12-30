/-! THE DEFINITION OF A SYSTEM, in three equivalent forms: positive, negative (Avoid / forb), and up to isomorphism (species).
Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f
Lean 4 core only. What a component is, is part of the structure: `components_matter` proves that mixing components
changes the verdict (V10), while renaming components, their values, memories and inputs never does (`isSystem_rename`). -/
namespace Asa

/-- A structure on the component set `I`: space; candidates, choice and memory; boundary; common goal. -/
structure Str (I V M U : Type) where
  /-- SPACE: admissible states -/
  adm   : (I → V) → Prop
  /-- LAW: which states may follow -/
  cand  : (I → V) → M → U → (I → V) → Prop
  /-- LAW: which candidate is chosen -/
  sel   : (I → V) → M → U → (I → V)
  /-- LAW: what is remembered (the memory also carries the regime) -/
  mem   : (I → V) → M → U → M
  /-- BOUNDARY: which inputs erase the memory or change the regime -/
  reset : U → Bool
  /-- BOUNDARY: the memory and regime after it -/
  init  : U → M
  /-- the common goal -/
  goal  : (I → V) → Prop
  sel_cand : ∀ s m u, adm s → cand s m u (sel s m u)
  cand_adm : ∀ s m u s', adm s → cand s m u s' → adm s'

variable {I V M U : Type}
inductive Path (R : I → I → Prop) : I → I → Prop
  | one {i j} : R i j → Path R i j
  | cons {i j k} : R i j → Path R j k → Path R i k
theorem Path.trans {R : I → I → Prop} {i j k} (p : Path R i j) (q : Path R j k) : Path R i k := by
  induction p with
  | one h => exact .cons h q
  | cons h _ ih => exact .cons h (ih q)
/-- undirected connection -/
inductive Conn (R : I → I → Prop) : I → I → Prop
  | refl i : Conn R i i
  | step {i j k} : Conn R i j → (R j k ∨ R k j) → Conn R i k


namespace Str
variable (Y : Str I V M U)
def live (m : M) (u : U) : M := if Y.reset u then Y.init u else m
def next (s : I → V) (m : M) (u : U) : I → V := Y.sel s (Y.live m u) u
def step (p : (I → V) × M) (u : U) : (I → V) × M := (Y.next p.1 p.2 u, Y.mem p.1 (Y.live p.2 u) u)
def run (p : (I → V) × M) : List U → (I → V) × M
  | [] => p
  | u :: w => run (Y.step p u) w
theorem next_adm {s} (m u) (h : Y.adm s) : Y.adm (Y.next s m u) := Y.cand_adm _ _ _ _ h (Y.sel_cand _ _ _ h)
theorem run_adm : ∀ w p, Y.adm p.1 → Y.adm (Y.run p w).1
  | [], _, h => h
  | _ :: w, _, h => run_adm w _ (Y.next_adm _ _ h)
/-- a reset forgets everything: the past cannot be recovered through it -/
theorem reset_forgets {u} (h : Y.reset u = true) (s m m') : Y.step (s, m) u = Y.step (s, m') u := by
  simp [step, next, live, h]

/-- `s` and `s'` agree outside component `i` -/
def Off (i : I) (s s' : I → V) : Prop := ∀ k, k ≠ i → s k = s' k
def Small (s s' : I → V) : Prop := ∃ i, s i ≠ s' i ∧ Off i s s'
def Large (s s' : I → V) : Prop := ∃ i j, i ≠ j ∧ s i ≠ s' i ∧ s j ≠ s' j
/-- a change of `i` alone changes `j` under input `u` -/
def ArcAt (u : U) (i j : I) : Prop :=
  i ≠ j ∧ ∃ s s' m, Y.adm s ∧ Y.adm s' ∧ Off i s s' ∧ Y.next s m u j ≠ Y.next s' m u j
def Arc (i j : I) : Prop := ∃ u, Y.ArcAt u i j
/-- the link `i → j` is active in the present situation `p` under `u` -/
def LinkAt (p : (I → V) × M) (u : U) (i j : I) : Prop :=
  i ≠ j ∧ ∃ s', Y.adm s' ∧ Off i p.1 s' ∧ Y.next p.1 p.2 u j ≠ Y.next s' p.2 u j
/-- component `i` failed: it stays at its old value -/
def Fail (i : I) (s : I → V) (m : M) (u : U) (s' : I → V) : Prop := s' i = s i ∧ Off i s' (Y.next s m u)
/-- a stable equilibrium: nothing that happens later moves the state -/
def Stable (p : (I → V) × M) : Prop := ∀ w, (Y.run p w).1 = p.1

/-! ## A. Positive characterization -/
/-- "components related to each other" -/
def Linked := (∃ i j : I, i ≠ j) ∧ ∀ i j, Conn Y.Arc i j
/-- "for a common goal": reachable from everywhere -/
def Purposeful := (∃ s, Y.adm s) ∧ ∀ s m, Y.adm s → ∃ w, Y.goal (Y.run (s, m) w).1
/-- "acting together": every component counts for the goal -/
def Together := ∀ i, ∃ s s', Y.adm s ∧ Y.adm s' ∧ Off i s s' ∧ Y.goal s ∧ ¬ Y.goal s'
/-- "a whole greater than the sum of its parts" -/
def Holistic := ∃ i s s' m u, Y.adm s ∧ Y.adm s' ∧ s i = s' i ∧ Y.next s m u i ≠ Y.next s' m u i
/-- "failure of one component may disrupt the whole" -/
def Fragile := ∃ i s m u, Y.adm s ∧ Y.goal (Y.next s m u) ∧ ∀ s', Y.Fail i s m u s' → ¬ Y.goal s'
/-- "circular paths a→b→c→a" -/
def Feedback := ∃ i, Path Y.Arc i i
/-- positive feedback: a change in a component on a loop comes back to it, larger ("affects a lot") -/
def Positive := ∃ i s s' m w, Path Y.Arc i i ∧ Y.adm s ∧ Y.adm s' ∧ s i ≠ s' i ∧ Off i s s' ∧
  (Y.run (s, m) w).1 i ≠ (Y.run (s', m) w).1 i ∧ Large (Y.run (s, m) w).1 (Y.run (s', m) w).1
/-- "affects similarly" -/
def Keeps := ∃ s s' m u, Y.adm s ∧ Y.adm s' ∧ Small s s' ∧ Small (Y.next s m u) (Y.next s' m u)
/-- negative feedback: a change in a component on a loop is extinguished ("not at all") -/
def Negative := ∃ i s s' m w, Path Y.Arc i i ∧ Y.adm s ∧ Y.adm s' ∧ s i ≠ s' i ∧ Off i s s' ∧
  (Y.run (s, m) w).1 = (Y.run (s', m) w).1
/-- "not linear": the same change of `i` moves `j` in one context and not in another -/
def Nonlinear := ∃ i j s s' t t' m u, Y.adm s ∧ Y.adm s' ∧ Y.adm t ∧ Y.adm t' ∧ Off i s s' ∧ Off i t t' ∧
  s i = t i ∧ s' i = t' i ∧ Y.next s m u j ≠ Y.next s' m u j ∧ Y.next t m u j = Y.next t' m u j
/-- "the same input gives different results according to the past": two pasts, same present state, same input -/
def History := ∃ s m w w' u, Y.adm s ∧ (Y.run (s, m) w).1 = (Y.run (s, m) w').1 ∧
  (Y.run (s, m) (w ++ [u])).1 ≠ (Y.run (s, m) (w' ++ [u])).1
/-- "hard to control from outside": no input word dictates the state -/
def Resists := ∀ w, ∃ s m s' m', Y.adm s ∧ Y.adm s' ∧ (Y.run (s, m) w).1 ≠ (Y.run (s', m') w).1
/-- "links appear" in time -/
def Appears := ∃ s m u w u' i j, Y.adm s ∧ ¬ Y.LinkAt (s, m) u i j ∧ Y.LinkAt (Y.run (s, m) (u :: w)) u' i j
/-- "links vanish" in time -/
def Vanishes := ∃ s m u w u' i j, Y.adm s ∧ Y.LinkAt (s, m) u i j ∧ ¬ Y.LinkAt (Y.run (s, m) (u :: w)) u' i j
/-- "emergence, not from the properties of the components": no component decides the goal -/
def Emergent := ∀ i, ∃ s s', Y.adm s ∧ Y.adm s' ∧ s i = s' i ∧ Y.goal s ∧ ¬ Y.goal s'
/-- "... and not from external direction": no input word imposes the goal -/
def Undirected := ∀ w, ∃ s m, Y.adm s ∧ ¬ Y.goal (Y.run (s, m) w).1
/-- "almost never reaches a stable equilibrium": equilibria may exist, but one that is not there is never forced into one -/
def Restless := (∃ s m, Y.adm s ∧ ¬ Y.Stable (s, m)) ∧
  ∀ s m, Y.adm s → ¬ Y.Stable (s, m) → ∃ u, ¬ Y.Stable (Y.step (s, m) u)

/-- **DEFINITION (positive form).** -/
structure IsSystem : Prop where
  linked : Y.Linked
  purposeful : Y.Purposeful
  together : Y.Together
  holistic : Y.Holistic
  fragile : Y.Fragile
  feedback : Y.Feedback
  positive : Y.Positive
  keeps : Y.Keeps
  negative : Y.Negative
  nonlinear : Y.Nonlinear
  history : Y.History
  resists : Y.Resists
  appears : Y.Appears
  vanishes : Y.Vanishes
  emergent : Y.Emergent
  undirected : Y.Undirected
  restless : Y.Restless

/-! ## B. Negative characterization: forbidden substructures -/
def Cut (A : I → Prop) := (∃ i, A i) ∧ (∃ j, ¬ A j) ∧ ∀ i j, A i → ¬ A j → ¬ Y.Arc i j ∧ ¬ Y.Arc j i
/-- a closed set of situations that never meets the goal -/
def Trap (T : (I → V) × M → Prop) := (∃ s m, Y.adm s ∧ T (s, m)) ∧ ∀ p, T p → ¬ Y.goal p.1 ∧ ∀ u, T (Y.step p u)
/-- a component the goal ignores -/
def Idle (i : I) := ∀ s s', Y.adm s → Y.adm s' → Off i s s' → (Y.goal s ↔ Y.goal s')
/-- a separate law for every component -/
def Split (f : I → V → M → U → V) := ∀ s m u i, Y.adm s → Y.next s m u i = f i (s i) m u
def Replaceable := ∀ i s m u, Y.adm s → Y.goal (Y.next s m u) → ∃ s', Y.Fail i s m u s' ∧ Y.goal s'
/-- a ranking that every arc climbs -/
def Ranking (r : I → Nat) := ∀ i j, Y.Arc i j → r i < r j
/-- the effect of a change never depends on the context -/
def ContextFree := ∀ i j s s' t t' m u, Y.adm s → Y.adm s' → Y.adm t → Y.adm t' → Off i s s' → Off i t t' →
  s i = t i → s' i = t' i → Y.next t m u j = Y.next t' m u j → Y.next s m u j = Y.next s' m u j
/-- the present state already contains all that matters of the past -/
def Memoryless := ∀ s m, Y.adm s → ∃ g : (I → V) → U → (I → V), ∀ w u, (Y.run (s, m) (w ++ [u])).1 = g (Y.run (s, m) w).1 u
/-- an input word that dictates the state -/
def Dictator (w : List U) := ∃ s₀, ∀ s m, Y.adm s → (Y.run (s, m) w).1 = s₀
def Decider (i : I) (g : V → Prop) := ∀ s, Y.adm s → (Y.goal s ↔ g (s i))
def Imposed (w : List U) := ∀ s m, Y.adm s → Y.goal (Y.run (s, m) w).1
/-- a moving situation all of whose continuations are frozen -/
def Freeze (p : (I → V) × M) := Y.adm p.1 ∧ ¬ Y.Stable p ∧ ∀ u, Y.Stable (Y.step p u)

/-- **DEFINITION (negative form):** the structures that avoid the forbidden list. -/
structure Avoids : Prop where
  cut : ¬ ∃ A, Y.Cut A
  trap : ¬ ∃ T, Y.Trap T
  idle : ¬ ∃ i, Y.Idle i
  split : ¬ ∃ f, Y.Split f
  replaceable : ¬ Y.Replaceable
  ranking : ¬ ∃ r, Y.Ranking r
  noPositive : ¬ ¬ Y.Positive
  noKeeps : ¬ ¬ Y.Keeps
  noNegative : ¬ ¬ Y.Negative
  contextFree : ¬ Y.ContextFree
  memoryless : ¬ Y.Memoryless
  dictator : ¬ ∃ w, Y.Dictator w
  noAppears : ¬ ¬ Y.Appears
  noVanishes : ¬ ¬ Y.Vanishes
  decider : ¬ ∃ i g, Y.Decider i g
  imposed : ¬ ∃ w, Y.Imposed w
  frozen : ¬ ∀ s m, Y.adm s → Y.Stable (s, m)
  freeze : ¬ ∃ p, Y.Freeze p

theorem Off.symm {i : I} {s s' : I → V} (h : Off i s s') : Off i s' s := fun k hk => (h k hk).symm
theorem linked_iff (h2 : ∃ i j : I, i ≠ j) : Y.Linked ↔ ¬ ∃ A, Y.Cut A := by
  constructor
  · rintro ⟨_, h⟩ ⟨A, ⟨i, hi⟩, ⟨j, hj⟩, hc⟩
    have : ∀ k, Conn Y.Arc i k → A k := by
      intro k c; induction c with
      | refl => exact hi
      | step _ e ih => exact Classical.byContradiction fun n => e.elim (hc _ _ ih n).1 (hc _ _ ih n).2
    exact hj (this j (h i j))
  · intro h; refine ⟨h2, fun i j => Classical.byContradiction fun n => h ⟨Conn Y.Arc i, ⟨i, .refl i⟩, ⟨j, n⟩, ?_⟩⟩
    intro a b ha hb; exact ⟨fun e => hb (.step ha (.inl e)), fun e => hb (.step ha (.inr e))⟩
theorem purposeful_iff (ha : ∃ s, Y.adm s) : Y.Purposeful ↔ ¬ ∃ T, Y.Trap T := by
  constructor
  · rintro ⟨_, h⟩ ⟨T, ⟨s, m, a, t⟩, hc⟩
    have : ∀ w p, T p → ¬ Y.goal (Y.run p w).1 := by
      intro w; induction w with
      | nil => exact fun p t => (hc p t).1
      | cons u w ih => exact fun p t => ih _ ((hc p t).2 u)
    obtain ⟨w, g⟩ := h s m a; exact this w _ t g
  · intro h; refine ⟨ha, fun s m a => Classical.byContradiction fun n =>
      h ⟨fun p => ¬ ∃ w, Y.goal (Y.run p w).1, ⟨s, m, a, n⟩, fun p n => ⟨fun g => n ⟨[], g⟩, fun u ⟨w, g⟩ => n ⟨u :: w, g⟩⟩⟩⟩
theorem together_iff : Y.Together ↔ ¬ ∃ i, Y.Idle i := by
  constructor
  · rintro h ⟨i, hi⟩; obtain ⟨s, s', a, a', o, g, n⟩ := h i; exact n ((hi s s' a a' o).1 g)
  · intro h i; refine Classical.byContradiction fun n => h ⟨i, fun s s' a a' o => ⟨fun g => ?_, fun g => ?_⟩⟩
    · exact Classical.byContradiction fun c => n ⟨s, s', a, a', o, g, c⟩
    · exact Classical.byContradiction fun c => n ⟨s', s, a', a, o.symm, g, c⟩
theorem holistic_iff [Nonempty V] : Y.Holistic ↔ ¬ ∃ f, Y.Split f := by
  constructor
  · rintro ⟨i, s, s', m, u, a, a', e, d⟩ ⟨f, hf⟩; exact d (by rw [hf s m u i a, hf s' m u i a', e])
  · intro h; refine Classical.byContradiction fun n => h ?_
    open Classical in
    refine ⟨fun i v m u => if c : ∃ s, Y.adm s ∧ s i = v then Y.next (choose c) m u i else choice inferInstance, ?_⟩
    intro s m u i a
    have c : ∃ s', Y.adm s' ∧ s' i = s i := ⟨s, a, rfl⟩
    show _ = dite _ _ _; rw [dif_pos c]
    exact Classical.byContradiction fun d => n ⟨i, s, _, m, u, a, (Classical.choose_spec c).1, (Classical.choose_spec c).2.symm, d⟩
theorem countP_lt {α} (p q : α → Bool) (l : List α) (h : ∀ a, p a = true → q a = true)
    (x : α) (hx : x ∈ l) (hp : p x = false) (hq : q x = true) : l.countP p < l.countP q := by
  have le : ∀ l : List α, l.countP p ≤ l.countP q := fun l => List.countP_mono_left (fun a _ => h a)
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons]
    cases hx with
    | head => simp [hp, hq]; exact Nat.lt_succ_of_le (le l)
    | tail _ hx =>
      have := ih hx; have := h a
      cases ha : p a <;> cases hb : q a <;> simp_all <;> omega
/-- graph (a cycle) = order (not antisymmetric) = rank (no ranking) -/
theorem feedback_iff (L : List I) (hL : ∀ i, i ∈ L) : Y.Feedback ↔ ¬ ∃ r, Y.Ranking r := by
  constructor
  · rintro ⟨i, p⟩ ⟨r, hr⟩
    have : ∀ i j, Path Y.Arc i j → r i < r j := by
      intro i j p; induction p with
      | one h => exact hr _ _ h
      | cons h _ ih => exact Nat.lt_trans (hr _ _ h) ih
    exact Nat.lt_irrefl _ (this i i p)
  · intro h; refine Classical.byContradiction fun n => h ?_
    open Classical in
    refine ⟨fun i => L.countP fun k => decide (Path Y.Arc k i), fun i j e => ?_⟩
    refine countP_lt _ _ L ?_ i (hL i) (decide_eq_false fun p => n ⟨i, p⟩) (decide_eq_true (.one e))
    intro k hk; exact decide_eq_true ((of_decide_eq_true hk).trans (.one e))
theorem nonlinear_iff : Y.Nonlinear ↔ ¬ Y.ContextFree := by
  constructor
  · rintro ⟨i, j, s, s', t, t', m, u, a, b, c, d, o, o', e, e', x, y⟩ h
    exact x (h i j s s' t t' m u a b c d o o' e e' y)
  · intro h; refine Classical.byContradiction fun n => h fun i j s s' t t' m u a b c d o o' e e' y =>
      Classical.byContradiction fun x => n ⟨i, j, s, s', t, t', m, u, a, b, c, d, o, o', e, e', x, y⟩
theorem history_iff [Nonempty V] : Y.History ↔ ¬ Y.Memoryless := by
  constructor
  · rintro ⟨s, m, w, w', u, a, e, d⟩ h; obtain ⟨g, hg⟩ := h s m a; exact d (by rw [hg, hg, e])
  · intro h; refine Classical.byContradiction fun n => h fun s m a => ?_
    open Classical in
    refine ⟨fun x u => if c : ∃ w, (Y.run (s, m) w).1 = x then (Y.run (s, m) (choose c ++ [u])).1 else x, fun w u => ?_⟩
    have c : ∃ w', (Y.run (s, m) w').1 = (Y.run (s, m) w).1 := ⟨w, rfl⟩
    show _ = dite _ _ _; rw [dif_pos c]
    exact Classical.byContradiction fun d => n ⟨s, m, w, _, u, a, (Classical.choose_spec c).symm, d⟩
theorem resists_iff [Nonempty M] (ha : ∃ s, Y.adm s) : Y.Resists ↔ ¬ ∃ w, Y.Dictator w := by
  constructor
  · rintro h ⟨w, s₀, hw⟩; obtain ⟨s, m, s', m', a, a', d⟩ := h w; exact d (by rw [hw s m a, hw s' m' a'])
  · intro h w; obtain ⟨s, a⟩ := ha
    refine Classical.byContradiction fun n => h ⟨w, (Y.run (s, Classical.choice inferInstance) w).1, fun s' m' a' => ?_⟩
    exact Classical.byContradiction fun d => n ⟨s', m', s, _, a', a, d⟩
theorem emergent_iff : Y.Emergent ↔ ¬ ∃ i g, Y.Decider i g := by
  constructor
  · rintro h ⟨i, g, hg⟩; obtain ⟨s, s', a, a', e, p, q⟩ := h i
    exact q ((hg s' a').2 (e ▸ (hg s a).1 p))
  · intro h i; refine Classical.byContradiction fun n => h ⟨i, fun v => ∃ s, Y.adm s ∧ s i = v ∧ Y.goal s, fun s a => ?_⟩
    exact ⟨fun g => ⟨s, a, rfl, g⟩, fun ⟨s', a', e, g⟩ => Classical.byContradiction fun q => n ⟨s', s, a', a, e, g, q⟩⟩

/-- **THEOREM 1: the positive and the negative form define the same family.** -/
theorem isSystem_iff_avoids [Nonempty V] [Nonempty M] (L : List I) (hL : ∀ i, i ∈ L)
    (h2 : ∃ i j : I, i ≠ j) (ha : ∃ s, Y.adm s) : Y.IsSystem ↔ Y.Avoids := by
  constructor
  · intro h; exact {
      cut := (Y.linked_iff h2).1 h.linked
      trap := (Y.purposeful_iff ha).1 h.purposeful
      idle := Y.together_iff.1 h.together
      split := Y.holistic_iff.1 h.holistic
      replaceable := fun r => by
        obtain ⟨i, s, m, u, a, g, n⟩ := h.fragile; obtain ⟨s', f, g'⟩ := r i s m u a g; exact n s' f g'
      ranking := (Y.feedback_iff L hL).1 h.feedback
      noPositive := fun n => n h.positive
      noKeeps := fun n => n h.keeps
      noNegative := fun n => n h.negative
      contextFree := Y.nonlinear_iff.1 h.nonlinear
      memoryless := Y.history_iff.1 h.history
      dictator := (Y.resists_iff ha).1 h.resists
      noAppears := fun n => n h.appears
      noVanishes := fun n => n h.vanishes
      decider := Y.emergent_iff.1 h.emergent
      imposed := fun ⟨w, i⟩ => by obtain ⟨s, m, a, n⟩ := h.undirected w; exact n (i s m a)
      frozen := fun f => by obtain ⟨s, m, a, n⟩ := h.restless.1; exact n (f s m a)
      freeze := fun ⟨p, a, n, f⟩ => by obtain ⟨u, k⟩ := h.restless.2 p.1 p.2 a n; exact k (f u) }
  · intro h; exact {
      linked := (Y.linked_iff h2).2 h.cut
      purposeful := (Y.purposeful_iff ha).2 h.trap
      together := Y.together_iff.2 h.idle
      holistic := Y.holistic_iff.2 h.split
      fragile := Classical.byContradiction fun n => h.replaceable fun i s m u a g =>
        Classical.byContradiction fun c => n ⟨i, s, m, u, a, g, fun s' f g' => c ⟨s', f, g'⟩⟩
      feedback := (Y.feedback_iff L hL).2 h.ranking
      positive := Classical.byContradiction h.noPositive
      keeps := Classical.byContradiction h.noKeeps
      negative := Classical.byContradiction h.noNegative
      nonlinear := Y.nonlinear_iff.2 h.contextFree
      history := Y.history_iff.2 h.memoryless
      resists := (Y.resists_iff ha).2 h.dictator
      appears := Classical.byContradiction h.noAppears
      vanishes := Classical.byContradiction h.noVanishes
      emergent := Y.emergent_iff.2 h.decider
      undirected := fun w => Classical.byContradiction fun n => h.imposed ⟨w, fun s m a =>
        Classical.byContradiction fun g => n ⟨s, m, a, g⟩⟩
      restless := ⟨Classical.byContradiction fun n => h.frozen fun s m a => Classical.byContradiction fun c => n ⟨s, m, a, c⟩,
        fun s m a k => Classical.byContradiction fun n => h.freeze ⟨(s, m), a, k, fun u =>
          Classical.byContradiction fun c => n ⟨u, c⟩⟩⟩ }

/-! ### What the clauses give -/
/-- an additive (affine) law, over any cancellative operation and any injective coding of the values, is context-free -/
def Affine := ∃ (G : Type) (add : G → G → G) (d : V → G), (∀ a b c, add a c = add b c → a = b) ∧ (∀ a b c, add c a = add c b → a = b) ∧
  (∀ a b, d a = d b → a = b) ∧ ∀ i j m u, ∃ (a : V → G) (b : (I → V) → G), (∀ s s', Off i s s' → b s = b s') ∧
    ∀ s, Y.adm s → d (Y.next s m u j) = add (a (s i)) (b s)
theorem nonlinear_not_affine (h : Y.Nonlinear) : ¬ Y.Affine := by
  rintro ⟨G, add, d, c1, _, inj, H⟩
  obtain ⟨i, j, s, s', t, t', m, u, a, b, c, e, o, o', q, q', x, y⟩ := h
  obtain ⟨f, g, hg, hf⟩ := H i j m u
  have y := congrArg d y; rw [hf t c, hf t' e, hg t t' o'] at y
  apply x; apply inj; rw [hf s a, hf s' b, hg s s' o, q, q', c1 _ _ _ y]
theorem holistic_of_linked (h : Y.Linked) : Y.Holistic := by
  obtain ⟨⟨i, j, n⟩, c⟩ := h
  have : ∀ k, Conn Y.Arc i k → k = i ∨ ∃ a b, Y.Arc a b := by
    intro k c; cases c with
    | refl => exact .inl rfl
    | step _ e => exact .inr (e.elim (fun e => ⟨_, _, e⟩) fun e => ⟨_, _, e⟩)
  rcases this j (c i j) with e | ⟨a, b, u, ab, s, s', m, x, x', o, d⟩
  · exact absurd e.symm n
  · exact ⟨b, s, s', m, u, x, x', o b (Ne.symm ab), d⟩
theorem feedback_of_positive : Y.Positive → Y.Feedback := fun ⟨i, _, _, _, _, p, _⟩ => ⟨i, p⟩
theorem emergent_of_together (h2 : ∀ i : I, ∃ j, j ≠ i) (h : Y.Together) : Y.Emergent := fun i => by
  obtain ⟨j, n⟩ := h2 i; obtain ⟨s, s', a, a', o, g, g'⟩ := h j; exact ⟨s, s', a, a', o i (Ne.symm n), g, g'⟩
/-- a system can keep away from equilibrium for as long as one likes -/
theorem never_settles (h : Y.Restless) : ∃ s m, Y.adm s ∧ ∀ n, ∃ w, w.length = n ∧ ¬ Y.Stable (Y.run (s, m) w) := by
  obtain ⟨⟨s, m, a, k⟩, h⟩ := h
  have : ∀ n s m, Y.adm s → ¬ Y.Stable (s, m) → ∃ w, w.length = n ∧ ¬ Y.Stable (Y.run (s, m) w) := by
    intro n; induction n with
    | zero => exact fun s m _ k => ⟨[], rfl, k⟩
    | succ n ih =>
        intro s m a k; obtain ⟨u, k⟩ := h s m a k; obtain ⟨w, l, k⟩ := ih _ _ (Y.next_adm m u a) k
        exact ⟨u :: w, by rw [List.length_cons, l], k⟩
  exact ⟨s, m, a, fun n => this n s m a k⟩
end Str

/-! ## C. Avoid(m, F) and forb(m, F) -/
/-- `R` contains a copy of the network `P`: an injective map of its points that carries arcs to arcs -/
def Contains {A : Type} (P : A → A → Prop) (R : I → I → Prop) := ∃ f : A → I, (∀ a b, f a = f b → a = b) ∧ ∀ a b, P a b → R (f a) (f b)
/-- the directed cycle on `k+1` points -/
def Cyc (k : Nat) : Fin (k+1) → Fin (k+1) → Prop := fun a b => b.val = a.val + 1 ∨ (a.val = k ∧ b.val = 0)
/-- Avoid(m, F) for F = all directed cycles; `I` with `m` elements -/
def AvoidCycles (R : I → I → Prop) := ∀ k, ¬ Contains (Cyc k) R
def Closed (R : I → I → Prop) (k : Nat) (f : Nat → I) := f (k+1) = f 0 ∧ ∀ t, t ≤ k → R (f t) (f (t+1))
theorem closed_of_path {R : I → I → Prop} {i j} (p : Path R i j) : ∃ k, ∃ f : Nat → I, f 0 = i ∧ f (k+1) = j ∧ ∀ t, t ≤ k → R (f t) (f (t+1)) := by
  induction p with
  | @one i j h => exact ⟨0, fun t => if t = 0 then i else j, rfl, rfl, fun t ht => by
      have : t = 0 := by omega
      subst this; exact h⟩
  | @cons i j l h _ ih =>
    obtain ⟨k, f, f0, fk, hf⟩ := ih
    refine ⟨k+1, fun t => match t with | 0 => i | t+1 => f t, rfl, fk, fun t ht => ?_⟩
    cases t with
    | zero => show R i (f 0); rw [f0]; exact h
    | succ t => exact hf t (by omega)
theorem path_of_walk {R : I → I → Prop} (f : Nat → I) : ∀ k, (∀ t, t ≤ k → R (f t) (f (t+1))) → Path R (f 0) (f (k+1))
  | 0, h => .one (h 0 (Nat.le_refl 0))
  | k+1, h => (path_of_walk f k fun t ht => h t (by omega)).trans (.one (h (k+1) (Nat.le_refl _)))
/-- a loop exists iff some directed cycle is contained as a substructure -/
theorem loop_iff_cycle (R : I → I → Prop) : (∃ i, Path R i i) ↔ ¬ AvoidCycles R := by
  constructor
  · rintro ⟨i, p⟩ av
    obtain ⟨k, f, f0, fk, hf⟩ := closed_of_path p
    have : ∀ k, ∀ f, ¬ Closed R k f := by
      intro k; induction k using Nat.strongRecOn with
      | _ k ih =>
        intro f ⟨e, hf⟩
        have inj : ∀ a b : Nat, a < b → b ≤ k → f a ≠ f b := fun a b ab bk q =>
          ih (b - a - 1) (by omega) (fun t => f (a + t)) ⟨by show f (a + (b-a-1+1)) = f (a+0); rw [show a + (b-a-1+1) = b by omega]; exact q.symm,
            fun t ht => hf (a+t) (by omega)⟩
        refine av k ⟨fun a => f a.val, fun a b q => ?_, fun a b h => ?_⟩
        · have ha := a.isLt; have hb := b.isLt
          rcases Nat.lt_trichotomy a.val b.val with l | l | l
          · exact absurd q (inj _ _ l (by omega))
          · exact Fin.ext l
          · exact absurd q.symm (inj _ _ l (by omega))
        · have ha := a.isLt; have hb := b.isLt
          rcases h with h | ⟨h, h'⟩
          · show R (f a.val) (f b.val); rw [h]; exact hf _ (by omega)
          · show R (f a.val) (f b.val); rw [h, h', ← e]; exact hf k (Nat.le_refl k)
    exact this k f ⟨by rw [fk, f0], hf⟩
  · intro h
    obtain ⟨k, f, _, hf⟩ : ∃ k, Contains (Cyc k) R := Classical.byContradiction fun n => h fun k c => n ⟨k, c⟩
    let g : Nat → I := fun t => f ⟨t % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have := path_of_walk (R := R) g k fun t ht => hf _ _ (by
      show (t+1) % (k+1) = t % (k+1) + 1 ∨ (t % (k+1) = k ∧ (t+1) % (k+1) = 0)
      rw [Nat.mod_eq_of_lt (show t < k+1 by omega)]
      by_cases q : t = k
      · right; subst q; exact ⟨rfl, Nat.mod_self _⟩
      · left; exact Nat.mod_eq_of_lt (by omega))
    have e : g (k+1) = g 0 := by show f _ = f _; congr 1; apply Fin.ext; show (k+1) % (k+1) = 0 % (k+1); rw [Nat.mod_self, Nat.zero_mod]
    rw [e] at this; exact ⟨_, this⟩
theorem Str.feedback_iff_contains_cycle (Y : Str I V M U) : Y.Feedback ↔ ¬ AvoidCycles Y.Arc := loop_iff_cycle _
/-- arcs among the listed components (0/1 matrix `a`), both directions of every pair -/
def arcsTo (a : I → I → Bool) (x : I) : List I → Nat
  | [] => 0
  | y :: l => (a x y).toNat + (a y x).toNat + arcsTo a x l
def arcs (a : I → I → Bool) : List I → Nat
  | [] => 0
  | x :: l => arcsTo a x l + arcs a l
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n
/-- **forb:** a network on `m` components that avoids feedback has at most `m(m-1)/2` arcs. -/
theorem forb_le (a : I → I → Bool) (r : I → Nat) (h : ∀ i j, a i j = true → r i < r j) :
    ∀ l : List I, arcs a l ≤ pairs l.length := by
  have one : ∀ x l, arcsTo a x l ≤ l.length := by
    intro x l; induction l with
    | nil => exact Nat.le_refl 0
    | cons y l ih =>
      have p := h x y; have q := h y x; simp only [arcsTo, List.length_cons]
      cases h1 : a x y <;> cases h2 : a y x <;> simp only [Bool.toNat, cond] <;> try omega
      exact absurd (p h1) (Nat.lt_asymm (q h2))
  intro l; induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih => have := one x l; simp only [arcs, pairs, List.length_cons]; omega
/-- the bound is attained, by the linear order -/
theorem forb_attained : ∀ l : List Nat, l.Pairwise (· < ·) → arcs (fun i j => decide (i < j)) l = pairs l.length := by
  have one : ∀ (x : Nat) (l : List Nat), (∀ y ∈ l, x < y) → arcsTo (fun i j => decide (i < j)) x l = l.length := by
    intro x l; induction l with
    | nil => intro _; rfl
    | cons y l ih =>
      intro h; have hy := h y (List.mem_cons_self _ _); have := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      simp [arcsTo, this, hy, Nat.not_lt.2 (Nat.le_of_lt hy)]; omega
  intro l; induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h; rw [List.pairwise_cons] at h; simp [arcs, pairs, one x l h.1, ih h.2]
theorem pairs_eq (n : Nat) : 2 * pairs n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs, Nat.succ_mul, Nat.mul_succ] at *; omega

theorem ranking_of_avoid (R : I → I → Prop) (L : List I) (hL : ∀ i, i ∈ L) (h : AvoidCycles R) : ∃ r : I → Nat, ∀ i j, R i j → r i < r j := by
  open Classical in
  refine ⟨fun i => L.countP fun k => decide (Path R k i), fun i j e => ?_⟩
  refine Str.countP_lt _ _ L ?_ i (hL i) (decide_eq_false fun p => (loop_iff_cycle R).1 ⟨i, p⟩ h) (decide_eq_true (.one e))
  intro k hk; exact decide_eq_true ((of_decide_eq_true hk).trans (.one e))
open Classical in
noncomputable def arcCount (R : I → I → Prop) (L : List I) : Nat := arcs (fun i j => decide (R i j)) L
/-- **THEOREM: forb(m, all cycles) = m(m-1)/2** — an upper bound on every network of the family, and it is attained. -/
theorem forb_cycles (m : Nat) :
    (∀ (I : Type) (L : List I) (R : I → I → Prop), (∀ i, i ∈ L) → L.length = m → AvoidCycles R → 2 * arcCount R L ≤ m * (m - 1)) ∧
    ∃ (L : List (Fin m)) (R : Fin m → Fin m → Prop), (∀ i, i ∈ L) ∧ L.length = m ∧ AvoidCycles R ∧ 2 * arcCount R L = m * (m - 1) := by
  have pe : 2 * pairs m = m * (m-1) := by
    have := pairs_eq m; cases m with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; have e : (n+1)*(n+1) = (n+1)*n + (n+1) := Nat.mul_succ (n+1) n; rw [e] at this; omega
  constructor
  · intro I L R hL hl av
    obtain ⟨r, hr⟩ := ranking_of_avoid R L hL av
    have : arcCount R L ≤ pairs L.length := forb_le _ r (fun i j h => hr i j (@of_decide_eq_true _ (Classical.propDecidable _) h)) L
    rw [hl] at this; omega
  · refine ⟨List.finRange m, fun i j => i.val < j.val, fun i => List.mem_iff_getElem.2 ⟨i.val, by rw [List.length_finRange]; exact i.isLt, by simp⟩, List.length_finRange _, ?_, ?_⟩
    · intro k c; obtain ⟨i, p⟩ := (loop_iff_cycle (fun i j : Fin m => i.val < j.val)).2 fun a => a k c
      have : ∀ i j : Fin m, Path (fun i j : Fin m => i.val < j.val) i j → i.val < j.val := by
        intro i j p; induction p with
        | one h => exact h
        | cons h _ ih => exact Nat.lt_trans h ih
      exact Nat.lt_irrefl _ (this i i p)
    · have key : ∀ l : List (Fin m), l.Pairwise (fun a b => a.val < b.val) → arcCount (fun i j : Fin m => i.val < j.val) l = pairs l.length := by
        have one : ∀ (x : Fin m) (l : List (Fin m)), (∀ y ∈ l, x.val < y.val) →
            arcsTo (fun i j : Fin m => @decide (i.val < j.val) (Classical.propDecidable _)) x l = l.length := by
          intro x l; induction l with
          | nil => intro _; rfl
          | cons y l ih =>
            intro h; have hy := h y (List.mem_cons_self _ _); have := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
            unfold arcsTo; rw [this, @decide_eq_true _ (Classical.propDecidable _) hy, @decide_eq_false _ (Classical.propDecidable _) (Nat.not_lt.2 (Nat.le_of_lt hy)), List.length_cons]
            show 1 + 0 + _ = _; omega
        intro l; induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro h; rw [List.pairwise_cons] at h; have i := ih h.2; unfold arcCount at i ⊢
          unfold arcs; rw [one x l h.1, i]; rfl
      rw [key _ (by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [List.getElem_finRange]; exact hij), List.length_finRange]; exact pe
/-- so a network of `m` components with more than m(m-1)/2 arcs must have feedback -/
theorem Str.feedback_of_many_arcs (Y : Str I V M U) (L : List I) (hL : ∀ i, i ∈ L)
    (h : L.length * (L.length - 1) < 2 * arcCount Y.Arc L) : Y.Feedback :=
  Y.feedback_iff_contains_cycle.2 fun av => Nat.not_lt.2 ((forb_cycles L.length).1 I L _ hL rfl av) h
end Asa
