/-! THE DEFINITION OF A SYSTEM, said in three equivalent ways.
Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f
Lean 4 core only. Component names `I`, values `V`, memory `M`, inputs `U` are arbitrary types: nothing is encoded. -/
namespace Asa

/-- A structure on the component set `I`. Three separate parts: space, law, boundary; and the common goal. -/
structure Str (I V M U : Type) where
  adm   : (I → V) → Prop                       -- space: admissible states
  sel   : (I → V) → M → U → (I → V)            -- law and choice
  mem   : (I → V) → M → U → M
  reset : U → Prop                             -- boundary: which inputs reset
  init  : U → M                                --           and to which memory
  goal  : (I → V) → Prop                       -- common goal
  sel_adm : ∀ s m u, adm s → adm (sel s m u)

variable {I V M U : Type}
namespace Str
variable (Y : Str I V M U)

/-- One step: `Step s m u s' m'`. A reset replaces the memory before the law acts. -/
inductive Step (s : I → V) (m : M) (u : U) : (I → V) → M → Prop
  | keep  : ¬ Y.reset u → Step s m u (Y.sel s m u) (Y.mem s m u)
  | reset : Y.reset u → Step s m u (Y.sel s (Y.init u) u) (Y.mem s (Y.init u) u)
open Classical in
noncomputable def live (m : M) (u : U) : M := if Y.reset u then Y.init u else m
noncomputable def next (s : I → V) (m : M) (u : U) : I → V := Y.sel s (Y.live m u) u
noncomputable def nmem (s : I → V) (m : M) (u : U) : M := Y.mem s (Y.live m u) u
theorem next_adm {s} (m u) (h : Y.adm s) : Y.adm (Y.next s m u) := Y.sel_adm _ _ _ h

/-- change of `i` alone changes `j` under input `u` -/
def ArcAt (u : U) (i j : I) : Prop :=
  i ≠ j ∧ ∃ s s' m, Y.adm s ∧ Y.adm s' ∧ (∀ k, k ≠ i → s k = s' k) ∧ Y.next s m u j ≠ Y.next s' m u j
def Arc (i j : I) : Prop := ∃ u, Y.ArcAt u i j
end Str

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
/-- the goal can be reached from `(s,m)` -/
inductive Can : (I → V) → M → Prop
  | here {s m} : Y.goal s → Can s m
  | go {s m} (u : U) : Can (Y.next s m u) (Y.nmem s m u) → Can s m
/-- `s,s'` differ in exactly one component -/
def Small (s s' : I → V) : Prop := ∃ i, s i ≠ s' i ∧ ∀ k, k ≠ i → s k = s' k
def Large (s s' : I → V) : Prop := ∃ i j, i ≠ j ∧ s i ≠ s' i ∧ s j ≠ s' j
/-- the state after `(s,m,u)` with component `i` failed (stuck at its old value) -/
def Fail (i : I) (s : I → V) (m : M) (u : U) (s' : I → V) : Prop :=
  s' i = s i ∧ ∀ j, j ≠ i → s' j = Y.next s m u j

/-! ## A. Positive characterization: conditions that must be present -/
/-- "components related to each other" -/
def Linked := (∃ i j : I, i ≠ j) ∧ ∀ i j, Conn Y.Arc i j
/-- "acting together for a common goal" -/
def Purposeful := (∃ s, Y.adm s) ∧ ∀ s m, Y.adm s → Y.Can s m
/-- "a whole greater than the sum of its parts" -/
def Holistic := ∃ i s s' m u, Y.adm s ∧ Y.adm s' ∧ s i = s' i ∧ Y.next s m u i ≠ Y.next s' m u i
/-- "failure of one component may disrupt the whole" -/
def Fragile := ∃ i s m u, Y.adm s ∧ Y.goal (Y.next s m u) ∧ ∀ s', Y.Fail i s m u s' → ¬ Y.goal s'
/-- "circular paths a→b→c→a" -/
def Feedback := ∃ i, Path Y.Arc i i
/-- positive feedback / "a small change with a large effect" -/
def Grows := ∃ s s' m u, Y.adm s ∧ Y.adm s' ∧ Small s s' ∧ Large (Y.next s m u) (Y.next s' m u)
/-- "a similar effect" -/
def Keeps := ∃ s s' m u, Y.adm s ∧ Y.adm s' ∧ Small s s' ∧ Small (Y.next s m u) (Y.next s' m u)
/-- negative feedback (braking) / "no effect at all" -/
def Brakes := ∃ s s' m u, Y.adm s ∧ Y.adm s' ∧ Small s s' ∧ Y.next s m u = Y.next s' m u
/-- "the same input gives different results according to the past" -/
def History := ∃ s m m' u, Y.adm s ∧ Y.next s m u ≠ Y.next s m' u
/-- "links appear, change and vanish" -/
def Rewires := ∃ u u' i j, Y.ArcAt u i j ∧ ¬ Y.ArcAt u' i j
/-- "emergence": the goal is not a property of any single component -/
def Emergent := ∀ i, ∃ s s', Y.adm s ∧ Y.adm s' ∧ s i = s' i ∧ Y.goal s ∧ ¬ Y.goal s'
/-- "no stable equilibrium" -/
def Restless := ∀ s m, Y.adm s → ∃ u, Y.next s m u ≠ s

/-- **DEFINITION (positive form).** -/
structure IsSystem : Prop where
  linked : Y.Linked
  purposeful : Y.Purposeful
  holistic : Y.Holistic
  fragile : Y.Fragile
  feedback : Y.Feedback
  grows : Y.Grows
  keeps : Y.Keeps
  brakes : Y.Brakes
  history : Y.History
  rewires : Y.Rewires
  emergent : Y.Emergent
  restless : Y.Restless

/-! ## B. Negative characterization: forbidden substructures -/
/-- a part of the components with no arc to or from the rest -/
def Cut (A : I → Prop) := (∃ i, A i) ∧ (∃ j, ¬ A j) ∧ ∀ i j, A i → ¬ A j → ¬ Y.Arc i j ∧ ¬ Y.Arc j i
/-- a closed set of situations that never meets the goal -/
def Trap (T : (I → V) → M → Prop) := (∃ s m, Y.adm s ∧ T s m) ∧
  ∀ s m, T s m → ¬ Y.goal s ∧ ∀ u, T (Y.next s m u) (Y.nmem s m u)
/-- a separate law for every component -/
def Split (f : I → V → M → U → V) := ∀ s m u i, Y.adm s → Y.next s m u i = f i (s i) m u
/-- a ranking that every arc climbs -/
def Ranking (r : I → Nat) := ∀ i j, Y.Arc i j → r i < r j
/-- a law without memory -/
def Memoryless (g : (I → V) → U → (I → V)) := ∀ s m u, Y.adm s → Y.next s m u = g s u
/-- one network for all inputs -/
def Fixed (N : I → I → Prop) := ∀ u i j, Y.ArcAt u i j ↔ N i j
/-- one component that decides the goal -/
def Decider (i : I) (g : V → Prop) := ∀ s, Y.adm s → (Y.goal s ↔ g (s i))
/-- a rest point -/
def Rest (s : I → V) (m : M) := Y.adm s ∧ ∀ u, Y.next s m u = s
/-- every single failure can be made good -/
def Replaceable := ∀ i s m u, Y.adm s → Y.goal (Y.next s m u) → ∃ s', Y.Fail i s m u s' ∧ Y.goal s'

/-- **DEFINITION (negative form):** the structures that avoid the forbidden list. -/
structure Avoids : Prop where
  cut : ¬ ∃ A, Y.Cut A
  trap : ¬ ∃ T, Y.Trap T
  split : ¬ ∃ f, Y.Split f
  replaceable : ¬ Y.Replaceable
  ranking : ¬ ∃ r, Y.Ranking r
  neverGrows : ¬ ∀ s s' m u, Y.adm s → Y.adm s' → Small s s' → ¬ Large (Y.next s m u) (Y.next s' m u)
  neverKeeps : ¬ ∀ s s' m u, Y.adm s → Y.adm s' → Small s s' → ¬ Small (Y.next s m u) (Y.next s' m u)
  neverBrakes : ¬ ∀ s s' m u, Y.adm s → Y.adm s' → Small s s' → Y.next s m u ≠ Y.next s' m u
  memoryless : ¬ ∃ g, Y.Memoryless g
  fixed : ¬ ∃ N, Y.Fixed N
  decider : ¬ ∃ i g, Y.Decider i g
  rest : ¬ ∃ s m, Y.Rest s m

/-! ### A = B, clause by clause -/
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
    have : ∀ s m, Y.Can s m → ¬ T s m := by
      intro s m c; induction c with
      | here g => exact fun t => (hc _ _ t).1 g
      | go u _ ih => exact fun t => ih ((hc _ _ t).2 u)
    exact this s m (h s m a) t
  · intro h; refine ⟨ha, fun s m a => Classical.byContradiction fun n => h ⟨fun s m => ¬ Y.Can s m, ⟨s, m, a, n⟩, ?_⟩⟩
    intro s m n; exact ⟨fun g => n (.here g), fun u c => n (.go u c)⟩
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
theorem history_iff [Nonempty M] : Y.History ↔ ¬ ∃ g, Y.Memoryless g := by
  constructor
  · rintro ⟨s, m, m', u, a, d⟩ ⟨g, hg⟩; exact d (by rw [hg s m u a, hg s m' u a])
  · intro h; refine Classical.byContradiction fun n => h ⟨fun s u => Y.next s (Classical.choice inferInstance) u, ?_⟩
    intro s m u a; exact Classical.byContradiction fun d => n ⟨s, m, _, u, a, d⟩
theorem rewires_iff [Nonempty U] : Y.Rewires ↔ ¬ ∃ N, Y.Fixed N := by
  constructor
  · rintro ⟨u, u', i, j, a, b⟩ ⟨N, h⟩; exact b ((h u' i j).2 ((h u i j).1 a))
  · intro h; refine Classical.byContradiction fun n => h ⟨Y.ArcAt (Classical.choice inferInstance), fun u i j => ?_⟩
    exact ⟨fun a => Classical.byContradiction fun b => n ⟨_, _, i, j, a, b⟩,
           fun a => Classical.byContradiction fun b => n ⟨_, _, i, j, a, b⟩⟩
theorem emergent_iff : Y.Emergent ↔ ¬ ∃ i g, Y.Decider i g := by
  constructor
  · rintro h ⟨i, g, hg⟩; obtain ⟨s, s', a, a', e, p, q⟩ := h i
    exact q ((hg s' a').2 (e ▸ (hg s a).1 p))
  · intro h i; refine Classical.byContradiction fun n => h ⟨i, fun v => ∃ s, Y.adm s ∧ s i = v ∧ Y.goal s, fun s a => ?_⟩
    exact ⟨fun g => ⟨s, a, rfl, g⟩, fun ⟨s', a', e, g⟩ => Classical.byContradiction fun q => n ⟨s', s, a', a, e, g, q⟩⟩

/-- **THEOREM 1: the positive and the negative characterization define the same family.** -/
theorem isSystem_iff_avoids [Nonempty V] [Nonempty M] [Nonempty U] (L : List I) (hL : ∀ i, i ∈ L)
    (h2 : ∃ i j : I, i ≠ j) (ha : ∃ s, Y.adm s) : Y.IsSystem ↔ Y.Avoids := by
  constructor
  · intro h; exact {
      cut := (Y.linked_iff h2).1 h.linked
      trap := (Y.purposeful_iff ha).1 h.purposeful
      split := Y.holistic_iff.1 h.holistic
      replaceable := fun r => by
        obtain ⟨i, s, m, u, a, g, n⟩ := h.fragile; obtain ⟨s', f, g'⟩ := r i s m u a g; exact n s' f g'
      ranking := (Y.feedback_iff L hL).1 h.feedback
      neverGrows := fun n => by obtain ⟨s, s', m, u, a, a', d, e⟩ := h.grows; exact n s s' m u a a' d e
      neverKeeps := fun n => by obtain ⟨s, s', m, u, a, a', d, e⟩ := h.keeps; exact n s s' m u a a' d e
      neverBrakes := fun n => by obtain ⟨s, s', m, u, a, a', d, e⟩ := h.brakes; exact n s s' m u a a' d e
      memoryless := Y.history_iff.1 h.history
      fixed := Y.rewires_iff.1 h.rewires
      decider := Y.emergent_iff.1 h.emergent
      rest := fun ⟨s, m, a, r⟩ => by obtain ⟨u, d⟩ := h.restless s m a; exact d (r u) }
  · intro h; exact {
      linked := (Y.linked_iff h2).2 h.cut
      purposeful := (Y.purposeful_iff ha).2 h.trap
      holistic := Y.holistic_iff.2 h.split
      fragile := Classical.byContradiction fun n => h.replaceable fun i s m u a g =>
        Classical.byContradiction fun c => n ⟨i, s, m, u, a, g, fun s' f g' => c ⟨s', f, g'⟩⟩
      feedback := (Y.feedback_iff L hL).2 h.ranking
      grows := Classical.byContradiction fun n => h.neverGrows fun s s' m u a a' d e => n ⟨s, s', m, u, a, a', d, e⟩
      keeps := Classical.byContradiction fun n => h.neverKeeps fun s s' m u a a' d e => n ⟨s, s', m, u, a, a', d, e⟩
      brakes := Classical.byContradiction fun n => h.neverBrakes fun s s' m u a a' d e => n ⟨s, s', m, u, a, a', d, e⟩
      history := Y.history_iff.2 h.memoryless
      rewires := Y.rewires_iff.2 h.fixed
      emergent := Y.emergent_iff.2 h.decider
      restless := fun s m a => Classical.byContradiction fun n =>
        h.rest ⟨s, m, a, fun u => Classical.byContradiction fun d => n ⟨u, d⟩⟩ }

/-! ## C. Identity up to isomorphism: the species -/
end Str
structure Bij (A B : Type) where
  to : A → B
  inv : B → A
  left : ∀ a, inv (to a) = a
  right : ∀ b, to (inv b) = b
namespace Bij
variable {A B C : Type}
def id (A : Type) : Bij A A := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩
def comp (g : Bij B C) (f : Bij A B) : Bij A C :=
  ⟨fun a => g.to (f.to a), fun c => f.inv (g.inv c), fun a => by simp only [g.left, f.left], fun c => by simp only [f.right, g.right]⟩
def symm (f : Bij A B) : Bij B A := ⟨f.inv, f.to, f.right, f.left⟩
theorem inj (f : Bij A B) {a b} (h : f.to a = f.to b) : a = b := by rw [← f.left a, h, f.left]
end Bij
namespace Str
/-- transport of a structure along a bijection of component names: the species on morphisms -/
def map {J : Type} (σ : Bij I J) (Y : Str I V M U) : Str J V M U where
  adm s := Y.adm fun i => s (σ.to i)
  sel s m u := fun j => Y.sel (fun i => s (σ.to i)) m u (σ.inv j)
  mem s m u := Y.mem (fun i => s (σ.to i)) m u
  reset := Y.reset
  init := Y.init
  goal s := Y.goal fun i => s (σ.to i)
  sel_adm s m u h := by simpa [σ.left] using Y.sel_adm _ m u h
/-- **THEOREM 2: functor laws** (finite sets with bijections → Set). -/
theorem map_id (Y : Str I V M U) : Y.map (Bij.id I) = Y := rfl
theorem map_comp {J K : Type} (τ : Bij J K) (σ : Bij I J) (Y : Str I V M U) : Y.map (τ.comp σ) = (Y.map σ).map τ := rfl

/-- same structure up to renaming the components -/
def Iso {J : Type} (Y : Str I V M U) (Z : Str J V M U) : Prop := ∃ σ : Bij I J, Y.map σ = Z
theorem Iso.refl (Y : Str I V M U) : Y.Iso Y := ⟨Bij.id I, rfl⟩
theorem Iso.trans {J K : Type} {X : Str I V M U} {Y : Str J V M U} {Z : Str K V M U} : X.Iso Y → Y.Iso Z → X.Iso Z := by
  rintro ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨τ.comp σ, rfl⟩
theorem map_symm {J : Type} (σ : Bij I J) (Y : Str I V M U) : (Y.map σ).map σ.symm = Y := by
  have : σ.symm.comp σ = Bij.id I := by
    unfold Bij.comp Bij.symm Bij.id; congr <;> funext a <;> exact σ.left a
  rw [← map_comp, this, map_id]
theorem Iso.symm {J : Type} {Y : Str I V M U} {Z : Str J V M U} : Y.Iso Z → Z.Iso Y := by
  rintro ⟨σ, rfl⟩; exact ⟨σ.symm, Y.map_symm σ⟩

section
variable {J : Type} (σ : Bij I J) (Y : Str I V M U)
/-- a state with renamed components -/
def T (s : I → V) : J → V := fun j => s (σ.inv j)
theorem T_to (s : I → V) : (fun i => T σ s (σ.to i)) = s := by funext i; simp [T, σ.left]
theorem T_surj (s : J → V) : T σ (fun i => s (σ.to i)) = s := by funext j; simp [T, σ.right]
theorem T_inj {s s' : I → V} (h : T σ s = T σ s') : s = s' := by rw [← T_to σ s, h, T_to]
theorem adm_T {s} : (Y.map σ).adm (T σ s) ↔ Y.adm s := by show Y.adm _ ↔ _; rw [T_to]
theorem goal_T {s} : (Y.map σ).goal (T σ s) ↔ Y.goal s := by show Y.goal _ ↔ _; rw [T_to]
theorem next_T (s m u) : (Y.map σ).next (T σ s) m u = T σ (Y.next s m u) := by
  show (fun j => Y.sel (fun i => T σ s (σ.to i)) _ u (σ.inv j)) = _; rw [T_to]; rfl
theorem nmem_T (s m u) : (Y.map σ).nmem (T σ s) m u = Y.nmem s m u := by
  show Y.mem (fun i => T σ s (σ.to i)) _ u = _; rw [T_to]; rfl
theorem T_at (s : I → V) (i : I) : T σ s (σ.to i) = s i := by simp [T, σ.left]
theorem agree_T {s s' : I → V} {i} (h : ∀ k, k ≠ i → s k = s' k) : ∀ k, k ≠ σ.to i → T σ s k = T σ s' k :=
  fun k hk => h _ fun e => hk (by rw [← e, σ.right])
theorem arcAt_T {u i j} (h : Y.ArcAt u i j) : (Y.map σ).ArcAt u (σ.to i) (σ.to j) := by
  obtain ⟨n, s, s', m, a, a', e, d⟩ := h
  refine ⟨fun e => n (σ.inj e), T σ s, T σ s', m, (adm_T σ Y).2 a, (adm_T σ Y).2 a', agree_T σ e, ?_⟩
  rw [next_T, next_T, T_at, T_at]; exact d
theorem arc_T {i j} : Y.Arc i j → (Y.map σ).Arc (σ.to i) (σ.to j) := fun ⟨u, h⟩ => ⟨u, arcAt_T σ Y h⟩
theorem arcAt_T_iff {u i j} : (Y.map σ).ArcAt u (σ.to i) (σ.to j) ↔ Y.ArcAt u i j := by
  refine ⟨fun h => ?_, arcAt_T σ Y⟩
  have := arcAt_T σ.symm (Y.map σ) h; rw [map_symm] at this
  simpa [Bij.symm, σ.left] using this
theorem small_T {s s' : I → V} : Small s s' → Small (T σ s) (T σ s') :=
  fun ⟨i, d, e⟩ => ⟨σ.to i, by rw [T_at, T_at]; exact d, agree_T σ e⟩
theorem large_T {s s' : I → V} : Large s s' → Large (T σ s) (T σ s') :=
  fun ⟨i, j, n, d, d'⟩ => ⟨σ.to i, σ.to j, fun e => n (σ.inj e), by rw [T_at, T_at]; exact d, by rw [T_at, T_at]; exact d'⟩
theorem can_T {s m} (h : Y.Can s m) : (Y.map σ).Can (T σ s) m := by
  induction h with
  | here g => exact .here ((goal_T σ Y).2 g)
  | go u _ ih => exact .go u (by rw [next_T, nmem_T]; exact ih)

theorem isSystem_map (h : Y.IsSystem) : (Y.map σ).IsSystem where
  linked := by
    obtain ⟨⟨i, j, n⟩, c⟩ := h.linked
    refine ⟨⟨σ.to i, σ.to j, fun e => n (σ.inj e)⟩, fun a b => ?_⟩
    have : ∀ i j, Conn Y.Arc i j → Conn (Y.map σ).Arc (σ.to i) (σ.to j) := by
      intro i j c; induction c with
      | refl => exact .refl _
      | step _ e ih => exact .step ih (e.imp (arc_T σ Y) (arc_T σ Y))
    have := this _ _ (c (σ.inv a) (σ.inv b)); rwa [σ.right, σ.right] at this
  purposeful := by
    obtain ⟨⟨s, a⟩, c⟩ := h.purposeful
    refine ⟨⟨T σ s, (adm_T σ Y).2 a⟩, fun s m a => ?_⟩
    rw [← T_surj σ s] at a ⊢; exact can_T σ Y (c _ m ((adm_T σ Y).1 a))
  holistic := by
    obtain ⟨i, s, s', m, u, a, a', e, d⟩ := h.holistic
    exact ⟨σ.to i, T σ s, T σ s', m, u, (adm_T σ Y).2 a, (adm_T σ Y).2 a', by rw [T_at, T_at]; exact e,
      by rw [next_T, next_T, T_at, T_at]; exact d⟩
  fragile := by
    obtain ⟨i, s, m, u, a, g, n⟩ := h.fragile
    refine ⟨σ.to i, T σ s, m, u, (adm_T σ Y).2 a, by rw [next_T]; exact (goal_T σ Y).2 g, fun s' ⟨f, f'⟩ g' => ?_⟩
    rw [T_at] at f; rw [next_T] at f'
    refine n (fun i => s' (σ.to i)) ⟨f, fun j hj => ?_⟩ g'
    have := f' (σ.to j) fun e => hj (σ.inj e); rwa [T_at] at this
  feedback := by
    obtain ⟨i, p⟩ := h.feedback
    have : ∀ i j, Path Y.Arc i j → Path (Y.map σ).Arc (σ.to i) (σ.to j) := by
      intro i j p; induction p with
      | one e => exact .one (arc_T σ Y e)
      | cons e _ ih => exact .cons (arc_T σ Y e) ih
    exact ⟨_, this i i p⟩
  grows := by
    obtain ⟨s, s', m, u, a, a', d, e⟩ := h.grows
    exact ⟨T σ s, T σ s', m, u, (adm_T σ Y).2 a, (adm_T σ Y).2 a', small_T σ d, by rw [next_T, next_T]; exact large_T σ e⟩
  keeps := by
    obtain ⟨s, s', m, u, a, a', d, e⟩ := h.keeps
    exact ⟨T σ s, T σ s', m, u, (adm_T σ Y).2 a, (adm_T σ Y).2 a', small_T σ d, by rw [next_T, next_T]; exact small_T σ e⟩
  brakes := by
    obtain ⟨s, s', m, u, a, a', d, e⟩ := h.brakes
    exact ⟨T σ s, T σ s', m, u, (adm_T σ Y).2 a, (adm_T σ Y).2 a', small_T σ d, by rw [next_T, next_T, e]⟩
  history := by
    obtain ⟨s, m, m', u, a, d⟩ := h.history
    exact ⟨T σ s, m, m', u, (adm_T σ Y).2 a, by rw [next_T, next_T]; exact fun e => d (T_inj σ e)⟩
  rewires := by
    obtain ⟨u, u', i, j, a, b⟩ := h.rewires
    exact ⟨u, u', _, _, arcAt_T σ Y a, fun c => b ((arcAt_T_iff σ Y).1 c)⟩
  emergent := by
    intro j; obtain ⟨s, s', a, a', e, p, q⟩ := h.emergent (σ.inv j)
    exact ⟨T σ s, T σ s', (adm_T σ Y).2 a, (adm_T σ Y).2 a', e, (goal_T σ Y).2 p, fun c => q ((goal_T σ Y).1 c)⟩
  restless := by
    intro s m a; rw [← T_surj σ s] at a ⊢
    obtain ⟨u, d⟩ := h.restless _ m ((adm_T σ Y).1 a)
    exact ⟨u, by rw [next_T]; exact fun e => d (T_inj σ e)⟩
end
/-- **THEOREM 3: being a system depends only on the isomorphism class, not on the names.** -/
theorem isSystem_iso {J : Type} {Y : Str I V M U} {Z : Str J V M U} (h : Y.Iso Z) : Y.IsSystem ↔ Z.IsSystem := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨isSystem_map σ Y, fun k => by have := isSystem_map σ.symm _ k; rwa [map_symm] at this⟩

/-! ## D. Coupling, redundancy -/
variable (Y : Str I V M U)
def Tight := ∀ i j, i ≠ j → Y.Arc i j
def Loose := ∀ i j, ¬ Y.Arc i j
def SecondOrder := ∃ i j k, i ≠ k ∧ Y.Arc i j ∧ Y.Arc j k
def Redundant (i : I) := ∀ s m u, Y.adm s → Y.goal (Y.next s m u) → ∃ s', Y.Fail i s m u s' ∧ Y.goal s'
theorem fragile_iff_not_all_redundant : Y.Fragile ↔ ¬ ∀ i, Y.Redundant i :=
  ⟨fun ⟨i, s, m, u, a, g, n⟩ h => by obtain ⟨s', f, g'⟩ := h i s m u a g; exact n s' f g',
   fun h => Classical.byContradiction fun n => h fun i s m u a g =>
     Classical.byContradiction fun c => n ⟨i, s, m, u, a, g, fun s' f g' => c ⟨s', f, g'⟩⟩⟩
theorem secondOrder_of_tight {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (h : Y.Tight) : Y.SecondOrder :=
  ⟨i, j, k, ik, h i j ij, h j k jk⟩
theorem not_loose_of_isSystem (h : Y.IsSystem) : ¬ Y.Loose := by
  intro l; obtain ⟨i, p⟩ := h.feedback
  cases p with
  | one e => exact l _ _ e
  | cons e _ => exact l _ _ e
end Str

/-! ## E. Extremal function: how many arcs can avoid feedback -/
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

/-! ## F. Patterns ("may develop"): notions, not requirements -/
section Patterns
variable {X : Type}
def Follows (Y : Str I V M U) (s : Nat → I → V) (m : Nat → M) (u : Nat → U) :=
  Y.adm (s 0) ∧ ∀ t, s (t+1) = Y.next (s t) (m t) (u t) ∧ m (t+1) = Y.nmem (s t) (m t) (u t)
def Linear (c : Nat → Int) (a b : Nat) := a < b ∧ ∃ d, ∀ t, a ≤ t → t < b → c (t+1) - c t = d
def Diverging (c : Nat → Int) := ∀ B, ∃ N, ∀ t, N ≤ t → B < c t
def Converging (c : Nat → X) := ∃ v N, ∀ t, N ≤ t → c t = v
def Periodic (c : Nat → X) := ∃ p, 0 < p ∧ ∀ t, c (t+p) = c t
def Steps (c : Nat → Int) := (∀ t, c t ≤ c (t+1)) ∧ (∀ T, ∃ t, T ≤ t ∧ c t = c (t+1)) ∧ ∀ T, ∃ t, T ≤ t ∧ c t < c (t+1)
def SCurve (c : Nat → Int) := (∀ t, c t ≤ c (t+1)) ∧ Converging c ∧ ∃ k, 0 < k ∧ c 0 < c k ∧
  (∀ t, t < k → c (t+1) - c t ≤ c (t+2) - c (t+1)) ∧ ∀ t, k ≤ t → c (t+2) - c (t+1) ≤ c (t+1) - c t
def Hysteresis (Y : Str I V M U) := Y.History
def Chaotic (c : Nat → Int) := (∃ B, ∀ t, -B ≤ c t ∧ c t ≤ B) ∧ ¬ ∃ p N, 0 < p ∧ ∀ t, N ≤ t → c (t+p) = c t
end Patterns
/-! ## G. The definition is not empty: a system that satisfies every clause -/
namespace Example
abbrev St := Bool → Bool
def st (a b : Bool) : St := fun i => cond i a b
theorem st_eta (s : St) : s = st (s true) (s false) := by funext i; cases i <;> rfl
/-- inputs: `swap` (also resets the memory), `flip` one, `copy` one to the other, `recall` the memory -/
inductive In | swap | flip | copy | recall
def law (s : St) (m : Bool) : In → St
  | .swap => st (s false) (s true)
  | .flip => st (!s true) (s false)
  | .copy => st (s true) (s true)
  | .recall => st m m
def Y : Str Bool Bool Bool In where
  adm _ := True
  sel := law
  mem _ m u := match u with | .flip => true | _ => m
  reset u := u = .swap
  init _ := false
  goal s := s true ≠ s false
  sel_adm _ _ _ _ := trivial
theorem next_eq (s m u) : Y.next s m u = law s m u := by
  cases u
  · rfl
  · rfl
  · rfl
  · have h : Y.live m .recall = m := if_neg (fun h => In.noConfusion h)
    show law s (Y.live m .recall) .recall = _; rw [h]
theorem small1 : Str.Small (st true false) (st false false) :=
  ⟨true, by decide, fun k h => by cases k <;> first | rfl | exact absurd rfl h⟩
theorem small2 : Str.Small (st true true) (st true false) :=
  ⟨false, by decide, fun k h => by cases k <;> first | rfl | exact absurd rfl h⟩
theorem arc1 : Y.ArcAt .swap true false :=
  ⟨by decide, st true false, st false false, false, trivial, trivial,
    fun k h => by cases k <;> first | rfl | exact absurd rfl h, by rw [next_eq, next_eq]; decide⟩
theorem arc2 : Y.ArcAt .swap false true :=
  ⟨by decide, st true true, st true false, false, trivial, trivial,
    fun k h => by cases k <;> first | rfl | exact absurd rfl h, by rw [next_eq, next_eq]; decide⟩
theorem isSystem : Y.IsSystem where
  linked := ⟨⟨true, false, by decide⟩, fun i j => by
    cases i <;> cases j
    · exact .refl _
    · exact .step (.refl _) (.inl ⟨_, arc2⟩)
    · exact .step (.refl _) (.inl ⟨_, arc1⟩)
    · exact .refl _⟩
  purposeful := ⟨⟨st true true, trivial⟩, fun s m _ => by
    by_cases g : Y.goal s
    · exact .here g
    · refine .go .flip (.here ?_)
      rw [next_eq]; have e : s true = s false := Classical.byContradiction g
      show (!s true) ≠ s false; rw [e]; cases s false <;> decide⟩
  holistic := ⟨true, st true true, st true false, false, .swap, trivial, trivial, rfl, by rw [next_eq, next_eq]; decide⟩
  fragile := ⟨true, st false false, false, .flip, trivial, by rw [next_eq]; show true ≠ false; decide, by
    intro s' ⟨a, b⟩ g; have b := b false (by decide); rw [next_eq] at b; exact g (a.trans b.symm)⟩
  feedback := ⟨true, .cons ⟨_, arc1⟩ (.one ⟨_, arc2⟩)⟩
  grows := ⟨_, _, false, .copy, trivial, trivial, small1, by
    rw [next_eq, next_eq]; exact ⟨true, false, by decide, by decide, by decide⟩⟩
  keeps := ⟨_, _, false, .swap, trivial, trivial, small1, by
    rw [next_eq, next_eq]; exact ⟨false, by decide, fun k h => by cases k <;> first | rfl | exact absurd rfl h⟩⟩
  brakes := ⟨_, _, false, .copy, trivial, trivial, small2, by rw [next_eq, next_eq]; rfl⟩
  history := ⟨st true true, true, false, .recall, trivial, by
    rw [next_eq, next_eq]; exact fun h => absurd (congrFun h true) (by decide)⟩
  rewires := ⟨.swap, .recall, true, false, arc1, by
    rintro ⟨_, s, s', m, _, _, _, d⟩; rw [next_eq, next_eq] at d; exact d rfl⟩
  emergent := by
    intro i; cases i
    · exact ⟨st true false, st false false, trivial, trivial, rfl, by show true ≠ false; decide, fun h => h rfl⟩
    · exact ⟨st true false, st true true, trivial, trivial, rfl, by show true ≠ false; decide, fun h => h rfl⟩
  restless := fun s m _ => ⟨.flip, fun h => by
    rw [next_eq] at h; have h := congrFun h true; revert h; show (!s true) = s true → False; cases s true <;> decide⟩
end Example
end Asa

#print Asa.Str
#print Asa.Str.IsSystem
#print Asa.Str.Avoids
#check @Asa.Str.isSystem_iff_avoids
#check @Asa.Str.map_id
#check @Asa.Str.map_comp
#check @Asa.Str.isSystem_iso
#check @Asa.forb_le
#check @Asa.forb_attained
#check @Asa.Example.isSystem
#print axioms Asa.Str.isSystem_iff_avoids
#print axioms Asa.Str.map_id
#print axioms Asa.Str.map_comp
#print axioms Asa.Str.isSystem_iso
#print axioms Asa.Str.fragile_iff_not_all_redundant
#print axioms Asa.Str.secondOrder_of_tight
#print axioms Asa.Str.not_loose_of_isSystem
#print axioms Asa.forb_le
#print axioms Asa.forb_attained
#print axioms Asa.pairs_eq
#print axioms Asa.Example.isSystem
