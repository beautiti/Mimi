import Species
/-! The definition is not empty, and what counts as a component matters (V10).
Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f -/
namespace Asa.Example
open Str
instance decEx {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ i, P i) :=
  decidable_of_iff (¬ ∀ i, ¬ P i) ⟨fun h => Classical.byContradiction fun c => h fun i hi => c ⟨i, hi⟩, fun ⟨i, hi⟩ h => h i hi⟩
abbrev St := Fin 3 → Bool
/-- three yes/no components, written as a number below 8 only to print the tables -/
def dec (c : Nat) : St := fun i => c / 2 ^ i.val % 2 == 1
def code (s : St) : Nat := (s 0).toNat + 2 * (s 1).toNat + 4 * (s 2).toNat
theorem dec_code (s : St) : dec (code s) = s := by
  have : ∀ a b c : Bool, ∀ i : Fin 3, dec (a.toNat + 2 * b.toNat + 4 * c.toNat) i = if i = 0 then a else if i = 1 then b else c := by decide +kernel
  funext i; refine (this _ _ _ i).trans ?_
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases h with rfl | rfl | rfl <;> rfl
theorem code_lt (s : St) : code s < 8 := by
  have : ∀ a b c : Bool, a.toNat + 2 * b.toNat + 4 * c.toNat < 8 := by decide
  exact this _ _ _
theorem all_st {P : St → Prop} (h : ∀ c : Fin 8, P (dec c.val)) (s : St) : P s := by rw [← dec_code s]; exact h ⟨_, code_lt s⟩
theorem ne_of_code {s s' : St} (h : code s ≠ code s') : s ≠ s' := fun e => h (by rw [e])
theorem eq_of_code {s s' : St} (h : code s = code s') : s = s' := by rw [← dec_code s, h, dec_code]
def nx : List Nat := [5, 2, 1, 0, 7, 3, 6, 4, 1, 3, 4, 6, 7, 2, 5, 0, 6, 4, 3, 5, 0, 2, 7, 4, 5, 6, 1, 4, 7, 3, 0, 0, 3, 6, 0, 2, 4, 0, 5, 7, 1, 0, 4, 3, 7, 6, 5, 5]
def mm : List Nat := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1]
def gl : List Nat := [0, 0, 0, 1, 0, 1, 1, 1]
/-- input 2 is the reset; `F`, `F'` recode the states -/
def mk (F F' : St → St) : Str (Fin 3) Bool (Fin 2) (Fin 3) where
  adm _ := True
  cand s m u s' := s' = F (dec (nx.getD (u.val*16 + m.val*8 + code (F' s)) 0))
  sel s m u := F (dec (nx.getD (u.val*16 + m.val*8 + code (F' s)) 0))
  mem s m u := Fin.ofNat' 2 (mm.getD (u.val*16 + m.val*8 + code (F' s)) 0)
  reset u := u.val == 2
  init _ := 0
  goal s := gl.getD (code (F' s)) 0 = 1
  sel_cand _ _ _ _ := rfl
  cand_adm _ _ _ _ _ _ := trivial
def Y := mk id id
instance (s) : Decidable (Y.goal s) := inferInstanceAs (Decidable (_ = _))
instance (i : Fin 3) (s s' : St) : Decidable (Off i s s') := inferInstanceAs (Decidable (∀ k, k ≠ i → s k = s' k))
instance (i s m u s') : Decidable (Y.Fail i s m u s') := inferInstanceAs (Decidable (_ ∧ _))
theorem arc01 : Y.Arc 0 1 := ⟨0, by decide, dec 0, dec 1, 0, trivial, trivial, by decide +kernel, by decide +kernel⟩
theorem arc12 : Y.Arc 1 2 := ⟨0, by decide, dec 0, dec 2, 0, trivial, trivial, by decide +kernel, by decide +kernel⟩
theorem arc20 : Y.Arc 2 0 := ⟨0, by decide, dec 1, dec 5, 0, trivial, trivial, by decide +kernel, by decide +kernel⟩
theorem loop : Path Y.Arc 0 0 := (.cons arc01 (.cons arc12 (.one arc20)))
def flip3 (i : Fin 3) (s : St) : St := fun k => if k = i then !s k else s k
def W : List (List (Fin 3)) := [[2], [2], [2], [2], [1], [2, 2], [], [], [0], [1], [], [], [], [], [], []]
def Q : List ((Nat × Fin 2) × (Nat × Fin 2)) := [((4, 1), (7, 0)), ((7, 0), (4, 1))]
def c2 (p : St × Fin 2) : Nat × Fin 2 := (code p.1, p.2)
theorem Q_closed : ∀ p ∈ Q, code (dec p.1.1) ≠ code (dec p.2.1) ∧ (¬ Y.goal (dec p.1.1) ∨ ¬ Y.goal (dec p.2.1)) ∧
    ∀ u, (c2 (Y.step (dec p.1.1, p.1.2) u), c2 (Y.step (dec p.2.1, p.2.2) u)) ∈ Q := by decide +kernel
theorem Q_run : ∀ (w : List (Fin 3)) p, p ∈ Q →
    (Y.run (dec p.1.1, p.1.2) w).1 ≠ (Y.run (dec p.2.1, p.2.2) w).1 ∧
    (¬ Y.goal (Y.run (dec p.1.1, p.1.2) w).1 ∨ ¬ Y.goal (Y.run (dec p.2.1, p.2.2) w).1)
  | [], p, h => ⟨ne_of_code (Q_closed p h).1, (Q_closed p h).2.1⟩
  | u :: w, p, h => by
    have := Q_run w _ ((Q_closed p h).2.2 u)
    simp only [c2, dec_code] at this; exact this
theorem moves : ∀ (s : St) (m : Fin 2), ¬ Y.Stable (s, m) := by
  have : ∀ c : Fin 8, ∀ m, ∃ u, code (Y.next (dec c.val) m u) ≠ code (dec c.val) := by decide +kernel
  intro s m h; obtain ⟨u, d⟩ := all_st (P := fun s => ∀ m, ∃ u, code (Y.next s m u) ≠ code s) this s m
  exact d (congrArg code (h [u]))
/-- **THEOREM 4: the definition is satisfiable.** -/
theorem isSystem : Y.IsSystem where
  linked := by
    refine ⟨⟨0, 1, by decide⟩, fun i j => ?_⟩
    have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases h i with rfl | rfl | rfl <;> rcases h j with rfl | rfl | rfl
    · exact .refl _
    · exact .step (.refl _) (.inl arc01)
    · exact .step (.refl _) (.inr arc20)
    · exact .step (.refl _) (.inr arc01)
    · exact .refl _
    · exact .step (.refl _) (.inl arc12)
    · exact .step (.refl _) (.inl arc20)
    · exact .step (.refl _) (.inr arc12)
    · exact .refl _
  purposeful := by
    have : ∀ c : Fin 8, ∀ m : Fin 2, Y.goal (Y.run (dec c.val, m) (W.getD (c.val*2 + m.val) [])).1 := by decide +kernel
    exact ⟨⟨dec 0, trivial⟩, fun s m _ => all_st (P := fun s => ∀ m, ∃ w, Y.goal (Y.run (s, m) w).1) (fun c m => ⟨_, this c m⟩) s m⟩
  together := by
    have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    intro i; rcases h i with rfl | rfl | rfl
    · exact ⟨dec 3, dec 2, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨dec 3, dec 1, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨dec 5, dec 1, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
  holistic := Y.holistic_of_linked ⟨⟨0, 1, by decide⟩, fun i j => by
    have h : ∀ i : Fin 3, Conn Y.Arc 0 i := by
      have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      intro i; rcases h i with rfl | rfl | rfl
      · exact .refl _
      · exact .step (.refl _) (.inl arc01)
      · exact .step (.refl _) (.inr arc20)
    have t : ∀ a b c, Conn Y.Arc a b → Conn Y.Arc b c → Conn Y.Arc a c := by
      intro a b c x y; induction y with
      | refl => exact x
      | step _ e ih => exact .step (ih) e
    have b : Conn Y.Arc i 0 := by
      have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases h i with rfl | rfl | rfl
      · exact .refl _
      · exact .step (.refl _) (.inr arc01)
      · exact .step (.refl _) (.inl arc20)
    exact t _ _ _ b (h j)⟩
  fragile := ⟨0, dec 0, 0, 0, trivial, by decide +kernel,
    all_st (P := fun s' => Y.Fail 0 (dec 0) 0 0 s' → ¬ Y.goal s') (by decide +kernel)⟩
  feedback := ⟨0, loop⟩
  positive := ⟨0, dec 0, dec 1, 0, [0], loop, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel,
    0, 1, by decide, by decide +kernel, by decide +kernel⟩
  keeps := ⟨dec 0, dec 1, 0, 1, trivial, trivial, ⟨0, by decide +kernel, by decide +kernel⟩, ⟨1, by decide +kernel, by decide +kernel⟩⟩
  negative := ⟨0, dec 0, dec 1, 0, [0, 2], loop, trivial, trivial, by decide +kernel, by decide +kernel, eq_of_code (by decide +kernel)⟩
  nonlinear := ⟨0, 0, dec 0, dec 1, dec 4, dec 5, 0, 0, trivial, trivial, trivial, trivial,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  history := ⟨dec 0, 0, [], [0, 2], 0, trivial, eq_of_code (by decide +kernel), ne_of_code (by decide +kernel)⟩
  resists := fun w => ⟨_, _, _, _, trivial, trivial, (Q_run w _ (List.mem_cons_self _ _)).1⟩
  appears := ⟨dec 0, 0, 0, [], 0, 1, 0, trivial, fun ⟨_, s', _, o, d⟩ => d (all_st (P := fun s' => Off 1 (dec 0, (0 : Fin 2)).1 s' → Y.next (dec 0, (0 : Fin 2)).1 (dec 0, (0 : Fin 2)).2 0 0 = Y.next s' (dec 0, (0 : Fin 2)).2 0 0) (by decide +kernel) s' o),
    ⟨by decide, flip3 1 (Y.run (dec 0, 0) (0 :: [])).1, trivial, by decide +kernel, by decide +kernel⟩⟩
  vanishes := ⟨dec 0, 0, 0, [], 0, 0, 1, trivial, ⟨by decide, flip3 0 (dec 0), trivial, by decide +kernel, by decide +kernel⟩,
    fun ⟨_, s', _, o, d⟩ => d (all_st (P := fun s' => Off 0 (Y.run (dec 0, 0) (0 :: [])).1 s' → Y.next (Y.run (dec 0, 0) (0 :: [])).1 (Y.run (dec 0, 0) (0 :: [])).2 0 1 = Y.next s' (Y.run (dec 0, 0) (0 :: [])).2 0 1) (by decide +kernel) s' o)⟩
  emergent := by
    have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    intro i; rcases h i with rfl | rfl | rfl
    · exact ⟨dec 3, dec 1, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨dec 3, dec 2, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨dec 3, dec 0, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
  undirected := fun w => by
    rcases (Q_run w _ (List.mem_cons_self _ _)).2 with h | h
    · exact ⟨_, _, trivial, h⟩
    · exact ⟨_, _, trivial, h⟩
  restless := ⟨⟨dec 0, 0, trivial, moves _ _⟩, fun s m _ _ => ⟨0, moves _ _⟩⟩

def f (s : St) : St := dec ([0, 2, 4, 1, 6, 3, 5, 7].getD (code s) 0)
def f' (s : St) : St := dec ([0, 3, 1, 5, 2, 6, 4, 7].getD (code s) 0)
/-- **THEOREM 5 (V10):** the same dynamics, with its states recoded by a bijection that mixes the components, is not a system.
So the components belong to the structure and are not a free choice of encoding. -/
theorem components_matter : (∀ s, f' (f s) = s) ∧ (∀ s, f (f' s) = s) ∧
    (∀ s m u, (mk f f').next (f s) m u = f (Y.next s m u)) ∧ (∀ s, (mk f f').goal (f s) ↔ Y.goal s) ∧
    Y.IsSystem ∧ ¬ (mk f f').IsSystem := by
  have h1 : ∀ s, f' (f s) = s := all_st fun c => eq_of_code (by revert c; decide +kernel)
  refine ⟨h1, all_st fun c => eq_of_code (by revert c; decide +kernel), fun s m u => ?_, fun s => ?_, isSystem, fun h => ?_⟩
  · show f (dec (nx.getD (u.val*16 + ((mk f f').live m u).val*8 + code (f' (f s))) 0)) = _; rw [h1]; rfl
  · show gl.getD (code (f' (f s))) 0 = 1 ↔ _; rw [h1]; exact Iff.rfl
  · refine (Str.emergent_iff _).1 h.emergent ⟨0, fun v => v = true, fun s _ => ?_⟩
    have : ∀ c : Fin 8, (gl.getD (code (f' (dec c.val))) 0 = 1) ↔ dec c.val 0 = true := by decide +kernel
    exact all_st (P := fun s => gl.getD (code (f' s)) 0 = 1 ↔ s 0 = true) this s
end Asa.Example
