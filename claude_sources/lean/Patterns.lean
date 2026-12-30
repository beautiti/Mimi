import Example
/-! Patterns and coupling: notions of the definition that a system MAY show ("may", "usually", "for example"), so they are
defined and related but not demanded.  Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f -/
namespace Asa
open Str
variable {I V M U : Type}
/-- the course of the system under an endless input -/
def Str.course (Y : Str I V M U) (p : (I → V) × M) (u : Nat → U) : Nat → (I → V) × M
  | 0 => p
  | t+1 => Y.step (Y.course p u t) (u t)
/-- an attractor: the course reaches `v`, stays there, and returns to it after any small change -/
def Str.Attractor (Y : Str I V M U) (v : I → V) (m : M) (u : U) :=
  Y.step (v, m) u = (v, m) ∧ ∀ s, Y.adm s m → Small v s → ∃ N, ∀ t, N ≤ t → Y.course (s, m) (fun _ => u) t = (v, m)
/-- sensitivity ("butterfly"): some small change keeps making a large difference, however late -/
def Str.Sensitive (Y : Str I V M U) (p : (I → V) × M) (u : Nat → U) :=
  ∃ s', Y.adm s' p.2 ∧ Small p.1 s' ∧ ∀ N, ∃ t, N ≤ t ∧ Large (Y.course p u t).1 (Y.course (s', p.2) u t).1

/-! patterns of a measured quantity `c` over time -/
/-- linear on `[a,b]` (at least two steps), and broken right after: a temporary equilibrium that is violated later -/
def Linear (c : Nat → Int) (a b : Nat) := a + 2 ≤ b ∧ ∃ d, (∀ t, a ≤ t → t < b → c (t+1) - c t = d) ∧ c (b+1) - c b ≠ d
def Diverging (c : Nat → Int) := ∀ B : Nat, ∃ N, ∀ t, N ≤ t → B < (c t).natAbs
def Converging (c : Nat → Int) := ∃ v N, ∀ t, N ≤ t → c t = v
def Cyclic (c : Nat → Int) := ∃ p N, 0 < p ∧ ∀ t, N ≤ t → c (t+p) = c t
def Steps (c : Nat → Int) := (∀ t, c t ≤ c (t+1)) ∧ (∀ T, ∃ t, T ≤ t ∧ c t = c (t+1)) ∧ ∀ T, ∃ t, T ≤ t ∧ c t < c (t+1)
/-- accelerates up to `k`, then slows down to a ceiling -/
def SCurve (c : Nat → Int) := (∀ t, c t ≤ c (t+1)) ∧ Converging c ∧ ∃ k, 0 < k ∧ c 0 < c k ∧
  (∀ t, t < k → c (t+1) - c t ≤ c (t+2) - c (t+1)) ∧ ∀ t, k ≤ t → c (t+2) - c (t+1) ≤ c (t+1) - c t
/-- hysteresis: `u` holds a state steadily, but a detour through another input `v` leaves it, under the same `u`, steadily in
a different state than waiting just as long without the detour -/
def Str.Hysteresis (Y : Str I V M U) := ∃ s m u v, Y.adm s m ∧ u ≠ v ∧
  (∀ n, (Y.run (s, m) (u :: List.replicate n u)).1 = (Y.run (s, m) [u]).1) ∧
  (∀ n, (Y.run (s, m) ([u, v, u] ++ List.replicate n u)).1 = (Y.run (s, m) [u, v, u]).1) ∧
  (Y.run (s, m) [u, v, u]).1 ≠ (Y.run (s, m) [u, u, u]).1
/-- a law whose steps do not depend on the input (a clock) has no hysteresis -/
theorem no_hysteresis_of_clock (Y : Str I V M U) (h : ∀ p u v, Y.step p u = Y.step p v) : ¬ Y.Hysteresis := by
  rintro ⟨s, m, u, v, _, _, _, _, d⟩; apply d; show (Y.step (Y.step _ v) u).1 = (Y.step (Y.step _ u) u).1; rw [h _ v u]
/-- bounded, never settling into a cycle, and sensitive, under one constant input and without consulting the memory (so that the
irregularity is neither fed in nor read off a stored list): a non-simple attractor -/
def Str.Chaotic (Y : Str I V M U) (p : (I → V) × M) (u : U) (q : (I → V) → Int) :=
  (∀ s m m', Y.next s m u = Y.next s m' u) ∧
  (∃ B : Nat, ∀ t, (q (Y.course p (fun _ => u) t).1).natAbs ≤ B) ∧ ¬ Cyclic (fun t => q (Y.course p (fun _ => u) t).1) ∧ Y.Sensitive p fun _ => u
/-- the dominant pattern `P` holds on `[a,b)`, a secondary one `Q` replaces it on `[b,e)` -/
def Replaces (P Q : Nat → Nat → Prop) (a b e : Nat) := a < b ∧ b < e ∧ P a b ∧ ¬ P a e ∧ Q b e ∧ ¬ Q a e

theorem cyclic_of_converging {c} : Converging c → Cyclic c := fun ⟨_, N, h⟩ =>
  ⟨1, N, Nat.one_pos, fun t ht => by rw [h t ht, h (t+1) (by omega)]⟩
theorem not_diverging_of_cyclic {c} : Cyclic c → ¬ Diverging c := by
  rintro ⟨p, N, hp, h⟩ d
  obtain ⟨T, hT⟩ := d (c N).natAbs
  have : ∀ k, c (N + k*p) = c N := by
    intro k; induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
  have q := hT (N + T*p) (Nat.le_trans (Nat.le_mul_of_pos_right T hp) (Nat.le_add_left _ _))
  rw [this] at q; exact Nat.lt_irrefl _ q
theorem not_chaotic_of_converging (Y : Str I V M U) (p u q) (h : Converging fun t => q (Y.course p (fun _ => u) t).1) : ¬ Y.Chaotic p u q :=
  fun c => c.2.2.1 (cyclic_of_converging h)
theorem history_of_hysteresis (Y : Str I V M U) (h : Y.Hysteresis) : ∃ s m w w' u, Y.adm s m ∧
    (Y.run (s, m) (w ++ [u])).1 ≠ (Y.run (s, m) (w' ++ [u])).1 := by
  obtain ⟨s, m, u, v, a, _, _, _, d⟩ := h; exact ⟨s, m, [u, v], [u, u], u, a, d⟩

/-! coupling is a matter of degree: one structure is coupled at least as tightly as another when it has all its arcs -/
def Tighter (R R' : I → I → Prop) := ∀ i j, R' i j → R i j
def Tight (R : I → I → Prop) := ∀ i j, i ≠ j → R i j
/-- loose: some components do not act on one another directly -/
def Loose (R : I → I → Prop) := ∃ i j, i ≠ j ∧ ¬ R i j
/-- a second-order change: `i` moves `j`, which moves a third component -/
def SecondOrder (R : I → I → Prop) (i j k : I) := i ≠ k ∧ R i j ∧ R j k
theorem tight_or_loose (R : I → I → Prop) : Tight R ↔ ¬ Loose R :=
  ⟨fun h ⟨i, j, n, c⟩ => c (h i j n), fun h i j n => Classical.byContradiction fun c => h ⟨i, j, n, c⟩⟩
/-- the tighter the coupling, the more second-order changes -/
theorem secondOrder_mono {R R' : I → I → Prop} (h : Tighter R R') {i j k} : SecondOrder R' i j k → SecondOrder R i j k :=
  fun ⟨n, a, b⟩ => ⟨n, h _ _ a, h _ _ b⟩
theorem secondOrder_of_tight {R : I → I → Prop} (h : Tight R) {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : SecondOrder R i j k :=
  ⟨ik, h _ _ ij, h _ _ jk⟩
/-- redundancy: the failure of `i` can always be made good; a system cannot have it in every component -/
def Str.Redundant (Y : Str I V M U) (i : I) := ∀ s m u, Y.adm s m → Y.goal (Y.next s m u) → ∃ s', Y.Fail i s m u s' ∧ Y.goal s'
theorem Str.fragile_iff (Y : Str I V M U) : Y.Fragile ↔ ¬ ∀ i, Y.Redundant i :=
  ⟨fun ⟨i, s, m, u, a, g, n⟩ h => by obtain ⟨s', f, g'⟩ := h i s m u a g; exact n s' f g',
   fun h => Classical.byContradiction fun n => h fun i s m u a g =>
     Classical.byContradiction fun c => n ⟨i, s, m, u, a, g, fun s' f g' => c ⟨s', f, g'⟩⟩⟩
end Asa
