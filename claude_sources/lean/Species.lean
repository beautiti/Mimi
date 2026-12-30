import Definition
/-! Identity up to isomorphism.  Spec SHA-256: f218075fb52b96cf87e523010c3a942354a84d39a5092f34564fbd52eb16506f -/
namespace Asa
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

/-- a renaming of everything: components, the values of each component separately, memories, inputs -/
structure Ren (I V M U J W N X : Type) where
  c : Bij I J
  v : I → Bij V W
  m : Bij M N
  u : Bij U X
namespace Ren
variable {I V M U J W N X : Type} (r : Ren I V M U J W N X)
def T (s : I → V) : J → W := fun j => (r.v (r.c.inv j)).to (s (r.c.inv j))
def B (t : J → W) : I → V := fun i => (r.v i).inv (t (r.c.to i))
theorem T_at (s i) : r.T s (r.c.to i) = (r.v i).to (s i) := by show (r.v (r.c.inv (r.c.to i))).to (s (r.c.inv (r.c.to i))) = _; rw [r.c.left]
theorem BT (s) : r.B (r.T s) = s := by funext i; show (r.v i).inv (r.T s (r.c.to i)) = _; rw [T_at, (r.v i).left]
theorem TB (t) : r.T (r.B t) = t := by
  funext j; show (r.v (r.c.inv j)).to ((r.v (r.c.inv j)).inv (t (r.c.to (r.c.inv j)))) = _; rw [(r.v _).right, r.c.right]
theorem T_inj {s s'} (h : r.T s = r.T s') : s = s' := by rw [← r.BT s, h, r.BT]
def symm : Ren J W N X I V M U := ⟨r.c.symm, fun j => (r.v (r.c.inv j)).symm, r.m.symm, r.u.symm⟩
theorem symm_B : r.symm.B = r.T := rfl
theorem symm_T : r.symm.T = r.B := by
  funext t i; show (r.v (r.c.inv (r.c.to i))).inv (t (r.c.to i)) = _; rw [r.c.left]; rfl
end Ren
open Str
variable {I V M U J W N X : Type}
/-- the renamed structure -/
def Str.rename (r : Ren I V M U J W N X) (Y : Str I V M U) : Str J W N X where
  adm t n := Y.adm (r.B t) (r.m.inv n)
  cand t n x t' := Y.cand (r.B t) (r.m.inv n) (r.u.inv x) (r.B t')
  sel t n x := r.T (Y.sel (r.B t) (r.m.inv n) (r.u.inv x))
  mem t n x := r.m.to (Y.mem (r.B t) (r.m.inv n) (r.u.inv x))
  reset x := Y.reset (r.u.inv x)
  init x := r.m.to (Y.init (r.u.inv x))
  goal t := Y.goal (r.B t)
  sel_cand t n x h := by
    have := Y.sel_cand _ _ (r.u.inv x) h
    have e : r.m.inv (if Y.reset (r.u.inv x) = true then r.m.to (Y.init (r.u.inv x)) else n) =
      if Y.reset (r.u.inv x) = true then Y.init (r.u.inv x) else r.m.inv n := by split <;> simp only [r.m.left]
    show Y.cand _ (r.m.inv _) _ (r.B (r.T _)); rw [r.BT, e]; exact this
  closed t n x h := by
    have := Y.closed _ _ (r.u.inv x) h
    have e : r.m.inv (if Y.reset (r.u.inv x) = true then r.m.to (Y.init (r.u.inv x)) else n) =
      if Y.reset (r.u.inv x) = true then Y.init (r.u.inv x) else r.m.inv n := by split <;> simp only [r.m.left]
    show Y.adm (r.B (r.T _)) (r.m.inv (r.m.to _)); rw [r.BT, r.m.left, e]; exact this

/-! ### The species: component sets with bijections ↦ structures -/
def Str.map (σ : Bij I J) (Y : Str I V M U) : Str J V M U := Y.rename ⟨σ, fun _ => Bij.id V, Bij.id M, Bij.id U⟩
/-- **THEOREM 2 (functor laws).** -/
theorem Str.map_id (Y : Str I V M U) : Y.map (Bij.id I) = Y := rfl
theorem Str.map_comp {K : Type} (τ : Bij J K) (σ : Bij I J) (Y : Str I V M U) : Y.map (τ.comp σ) = (Y.map σ).map τ := rfl

theorem Str.rename_symm (r : Ren I V M U J W N X) (Y : Str I V M U) : (Y.rename r).rename r.symm = Y := by
  obtain ⟨a, c, s, m, e, n, g, h1, h2⟩ := Y
  have hm : ∀ x, r.m.inv (r.symm.m.inv x) = x := r.m.left
  have hu : ∀ x, r.u.inv (r.symm.u.inv x) = x := r.u.left
  have hm' : ∀ x, r.symm.m.to (r.m.to x) = x := r.m.left
  simp only [Str.rename, Ren.symm_B, Ren.symm_T, Ren.BT, hm, hu, hm']
/-- isomorphic: equal after renaming -/
def Str.Iso (Y : Str I V M U) (Z : Str J W N X) : Prop := ∃ r, Y.rename r = Z
theorem Str.Iso.refl (Y : Str I V M U) : Y.Iso Y := ⟨⟨Bij.id I, fun _ => Bij.id V, Bij.id M, Bij.id U⟩, rfl⟩
theorem Str.Iso.trans {K V' M' U' : Type} {X₀ : Str I V M U} {Y : Str J W N X} {Z : Str K V' M' U'} : X₀.Iso Y → Y.Iso Z → X₀.Iso Z := by
  rintro ⟨r, rfl⟩ ⟨q, rfl⟩
  refine ⟨⟨q.c.comp r.c, fun i => (q.v (r.c.to i)).comp (r.v i), q.m.comp r.m, q.u.comp r.u⟩, ?_⟩
  have T : ∀ s, Ren.T ⟨q.c.comp r.c, fun i => (q.v (r.c.to i)).comp (r.v i), q.m.comp r.m, q.u.comp r.u⟩ s = q.T (r.T s) := by
    intro s; funext k
    show (q.v (r.c.to (r.c.inv (q.c.inv k)))).to ((r.v (r.c.inv (q.c.inv k))).to (s (r.c.inv (q.c.inv k)))) = _; rw [r.c.right]; rfl
  unfold Str.rename; simp only [T]; rfl
theorem Str.Iso.symm {Y : Str I V M U} {Z : Str J W N X} : Y.Iso Z → Z.Iso Y := by
  rintro ⟨r, rfl⟩; exact ⟨r.symm, Y.rename_symm r⟩

section
variable (r : Ren I V M U J W N X) (Y : Str I V M U)
theorem adm_T {s m} : (Y.rename r).adm (r.T s) (r.m.to m) ↔ Y.adm s m := by show Y.adm _ _ ↔ _; rw [r.BT, r.m.left]
theorem goal_T {s} : (Y.rename r).goal (r.T s) ↔ Y.goal s := by show Y.goal _ ↔ _; rw [r.BT]
theorem live_T (m u) : r.m.inv ((Y.rename r).live (r.m.to m) (r.u.to u)) = Y.live m u := by
  unfold Str.live; show r.m.inv (if Y.reset (r.u.inv (r.u.to u)) = true then r.m.to (Y.init (r.u.inv (r.u.to u))) else r.m.to m) = _
  rw [r.u.left]; split <;> exact r.m.left _
theorem next_T (s m u) : (Y.rename r).next (r.T s) (r.m.to m) (r.u.to u) = r.T (Y.next s m u) := by
  show r.T (Y.sel (r.B (r.T s)) (r.m.inv ((Y.rename r).live _ _)) (r.u.inv (r.u.to u))) = _
  rw [r.BT, live_T, r.u.left]; rfl
def P (p : (I → V) × M) : (J → W) × N := (r.T p.1, r.m.to p.2)
theorem step_T (p u) : (Y.rename r).step (P r p) (r.u.to u) = P r (Y.step p u) := by
  refine Prod.ext (next_T r Y _ _ _) ?_
  show r.m.to (Y.mem (r.B (r.T p.1)) (r.m.inv ((Y.rename r).live _ _)) (r.u.inv (r.u.to u))) = _
  rw [r.BT, show (P r p).2 = r.m.to p.2 from rfl, live_T, r.u.left]; rfl
theorem run_T : ∀ w p, (Y.rename r).run (P r p) (w.map r.u.to) = P r (Y.run p w)
  | [], _ => rfl
  | u :: w, p => by show (Y.rename r).run ((Y.rename r).step _ _) _ = _; rw [step_T]; exact run_T w _
theorem run_T1 (s m w) : ((Y.rename r).run (r.T s, r.m.to m) (w.map r.u.to)).1 = r.T (Y.run (s, m) w).1 := congrArg Prod.fst (run_T r Y w (s, m))
theorem words (w : List X) : ∃ v : List U, v.map r.u.to = w := ⟨w.map r.u.inv, by
  rw [List.map_map]; have : r.u.to ∘ r.u.inv = _root_.id := by funext x; exact r.u.right x
  rw [this, List.map_id]⟩
theorem states (t : J → W) : ∃ s, r.T s = t := ⟨_, r.TB t⟩
theorem mems (n : N) : ∃ m, r.m.to m = n := ⟨_, r.m.right n⟩
theorem ins (x : X) : ∃ u, r.u.to u = x := ⟨_, r.u.right x⟩
theorem comps (j : J) : ∃ i, r.c.to i = j := ⟨_, r.c.right j⟩
theorem at_T {s s' : I → V} {i : I} : r.T s (r.c.to i) = r.T s' (r.c.to i) ↔ s i = s' i := by
  rw [r.T_at, r.T_at]; exact ⟨(r.v i).inj, congrArg _⟩
theorem off_T {s s' : I → V} {i} : Off (r.c.to i) (r.T s) (r.T s') ↔ Off i s s' := by
  constructor
  · intro h k hk; exact (at_T r).1 (h _ fun e => hk (r.c.inj e))
  · intro h j hj; obtain ⟨k, rfl⟩ := comps r j; exact (at_T r).2 (h k fun e => hj (by rw [e]))
theorem small_T {s s' : I → V} : Small s s' → Small (r.T s) (r.T s') := fun ⟨i, d, o⟩ => ⟨_, fun e => d ((at_T r).1 e), (off_T r).2 o⟩
theorem large_T {s s' : I → V} : Large s s' → Large (r.T s) (r.T s') :=
  fun ⟨_, _, n, d, d'⟩ => ⟨_, _, fun e => n (r.c.inj e), fun e => d ((at_T r).1 e), fun e => d' ((at_T r).1 e)⟩
theorem arc_T {i j} : Y.Arc i j → (Y.rename r).Arc (r.c.to i) (r.c.to j) := fun ⟨u, n, s, s', m, a, a', o, d⟩ =>
  ⟨r.u.to u, fun e => n (r.c.inj e), r.T s, r.T s', r.m.to m, (adm_T r Y).2 a, (adm_T r Y).2 a', (off_T r).2 o, by
    rw [next_T, next_T]; exact fun e => d ((at_T r).1 e)⟩
theorem path_T {i j} (p : Path Y.Arc i j) : Path (Y.rename r).Arc (r.c.to i) (r.c.to j) := by
  induction p with
  | one e => exact .one (arc_T r Y e)
  | cons e _ ih => exact .cons (arc_T r Y e) ih
theorem link_T {p u i j} : (Y.rename r).LinkAt (P r p) (r.u.to u) (r.c.to i) (r.c.to j) ↔ Y.LinkAt p u i j := by
  constructor
  · rintro ⟨n, t, a, o, d⟩; obtain ⟨s', rfl⟩ := states r t
    refine ⟨fun e => n (by rw [e]), s', (adm_T r Y).1 a, (off_T r).1 o, fun e => d ?_⟩
    show (Y.rename r).next (r.T p.1) (r.m.to p.2) _ _ = _; rw [next_T, show (P r p).2 = r.m.to p.2 from rfl, next_T]; exact (at_T r).2 e
  · rintro ⟨n, s', a, o, d⟩
    refine ⟨fun e => n (r.c.inj e), r.T s', (adm_T r Y).2 a, (off_T r).2 o, fun e => d ?_⟩
    have e : (Y.rename r).next (r.T p.1) (r.m.to p.2) (r.u.to u) (r.c.to j) = (Y.rename r).next (r.T s') (r.m.to p.2) (r.u.to u) (r.c.to j) := e
    rw [next_T, next_T] at e; exact (at_T r).1 e
theorem stable_T {p} : (Y.rename r).Stable (P r p) ↔ Y.Stable p := by
  constructor
  · intro h w; have := h (w.map r.u.to); rw [run_T] at this; exact r.T_inj this
  · intro h w; obtain ⟨v, rfl⟩ := words r w; rw [run_T]; exact congrArg r.T (h v)

theorem leaves_T {i s s' m w} (h : Y.Leaves i s s' m w) : (Y.rename r).Leaves (r.c.to i) (r.T s) (r.T s') (r.m.to m) (w.map r.u.to) := by
  obtain ⟨p, a, a', d, o, e, f, g⟩ := h
  have q : ∀ s, ((Y.rename r).run (r.T s, r.m.to m) (w.map r.u.to)).2 = r.m.to (Y.run (s, m) w).2 := fun s => congrArg Prod.snd (run_T r Y w (s, m))
  exact ⟨path_T r Y p, (adm_T r Y).2 a, (adm_T r Y).2 a', fun e => d ((at_T r).1 e), (off_T r).2 o, by rw [q, q, e],
    by rw [run_T1, run_T1]; exact (at_T r).2 f, by rw [run_T1, run_T1]; exact fun e => g (r.T_inj e)⟩
theorem Str.core_rename (h : Y.Core) : (Y.rename r).Core where
  linked := by
    obtain ⟨⟨i, j, n⟩, c⟩ := h.linked
    refine ⟨⟨_, _, fun e => n (r.c.inj e)⟩, fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := comps r a; obtain ⟨b, rfl⟩ := comps r b
    have : ∀ i j, Conn Y.Arc i j → Conn (Y.rename r).Arc (r.c.to i) (r.c.to j) := by
      intro i j c; induction c with
      | refl => exact .refl _
      | step _ e ih => exact .step ih (e.imp (arc_T r Y) (arc_T r Y))
    exact this _ _ (c a b)
  purposeful := by
    obtain ⟨⟨s, m, a⟩, c⟩ := h.purposeful
    refine ⟨⟨_, _, (adm_T r Y).2 a⟩, fun t n a => ?_⟩
    obtain ⟨s, rfl⟩ := states r t; obtain ⟨m, rfl⟩ := mems r n; obtain ⟨w, g⟩ := c s m ((adm_T r Y).1 a)
    exact ⟨_, by rw [run_T1]; exact (goal_T r Y).2 g⟩
  together := by
    intro j; obtain ⟨i, rfl⟩ := comps r j; obtain ⟨s, s', m, m', a, a', o, g, g'⟩ := h.together i
    exact ⟨_, _, _, _, (adm_T r Y).2 a, (adm_T r Y).2 a', (off_T r).2 o, (goal_T r Y).2 g, fun c => g' ((goal_T r Y).1 c)⟩
  holistic := by
    obtain ⟨i, s, s', m, u, a, a', e, d⟩ := h.holistic
    exact ⟨_, _, _, r.m.to m, r.u.to u, (adm_T r Y).2 a, (adm_T r Y).2 a', (at_T r).2 e, by rw [next_T, next_T]; exact fun e => d ((at_T r).1 e)⟩
  fragile := by
    obtain ⟨i, s, m, u, a, g, n⟩ := h.fragile
    refine ⟨r.c.to i, r.T s, r.m.to m, r.u.to u, (adm_T r Y).2 a, by rw [next_T]; exact (goal_T r Y).2 g, fun t f c => ?_⟩
    obtain ⟨s', rfl⟩ := states r t; unfold Fail at f; rw [next_T] at f
    exact n s' ⟨(at_T r).1 f.1, (off_T r).1 f.2⟩ ((goal_T r Y).1 c)
  feedback := by obtain ⟨i, p⟩ := h.feedback; exact ⟨_, path_T r Y p⟩
  positive := by
    obtain ⟨i, s, s', m, w, w', l, e, g⟩ := h.positive
    exact ⟨_, _, _, r.m.to m, w.map r.u.to, w'.map r.u.to, leaves_T r Y l, by rw [← List.map_append, run_T1, run_T1]; exact fun c => e ((at_T r).1 c),
      by rw [← List.map_append, run_T1, run_T1]; exact large_T r g⟩
  keeps := by
    obtain ⟨s, s', m, u, a, a', d, e⟩ := h.keeps
    exact ⟨_, _, r.m.to m, r.u.to u, (adm_T r Y).2 a, (adm_T r Y).2 a', small_T r d, by rw [next_T, next_T]; exact small_T r e⟩
  negative := by
    obtain ⟨i, s, s', m, w, w', l, e⟩ := h.negative
    exact ⟨_, _, _, r.m.to m, w.map r.u.to, w'.map r.u.to, leaves_T r Y l, by rw [← List.map_append, run_T1, run_T1, e]⟩
  nonlinear := by
    obtain ⟨i, j, s, s', t, t', m, u, a, b, c, d, o, o', e, e', x, y⟩ := h.nonlinear
    exact ⟨_, r.c.to j, _, _, _, _, r.m.to m, r.u.to u, (adm_T r Y).2 a, (adm_T r Y).2 b, (adm_T r Y).2 c, (adm_T r Y).2 d, (off_T r).2 o, (off_T r).2 o',
      (at_T r).2 e, (at_T r).2 e', by rw [next_T, next_T]; exact fun z => x ((at_T r).1 z), by rw [next_T, next_T]; exact (at_T r).2 y⟩
  history := by
    obtain ⟨s, m, w, w', u, a, e, d⟩ := h.history
    refine ⟨r.T s, r.m.to m, w.map r.u.to, w'.map r.u.to, r.u.to u, (adm_T r Y).2 a, by rw [run_T1, run_T1, e], ?_⟩
    have q : ∀ v : List U, v.map r.u.to ++ [r.u.to u] = (v ++ [u]).map r.u.to := fun v => by rw [List.map_append]; rfl
    rw [q, q, run_T1, run_T1]; exact fun e => d (r.T_inj e)
  resists := by
    intro w; obtain ⟨w, rfl⟩ := words r w; obtain ⟨s, m, s', m', a, a', d⟩ := h.resists w
    exact ⟨_, r.m.to m, _, r.m.to m', (adm_T r Y).2 a, (adm_T r Y).2 a', by rw [run_T1, run_T1]; exact fun e => d (r.T_inj e)⟩
  appears := by
    obtain ⟨s, m, w, u, i, j, a, n, l⟩ := h.appears
    refine ⟨r.T s, r.m.to m, w.map r.u.to, r.u.to u, r.c.to i, r.c.to j, (adm_T r Y).2 a, fun c => n ((link_T r Y (p := (s, m))).1 c), ?_⟩
    rw [show (Y.rename r).run (r.T s, r.m.to m) (w.map r.u.to) = _ from run_T r Y w (s, m)]; exact (link_T r Y).2 l
  vanishes := by
    obtain ⟨s, m, w, u, i, j, a, n, l⟩ := h.vanishes
    refine ⟨r.T s, r.m.to m, w.map r.u.to, r.u.to u, r.c.to i, r.c.to j, (adm_T r Y).2 a, (link_T r Y (p := (s, m))).2 n, ?_⟩
    rw [show (Y.rename r).run (r.T s, r.m.to m) (w.map r.u.to) = _ from run_T r Y w (s, m)]; exact fun c => l ((link_T r Y).1 c)
  emergent := by
    intro j; obtain ⟨i, rfl⟩ := comps r j; obtain ⟨s, s', m, m', a, a', e, g, g'⟩ := h.emergent i
    exact ⟨_, _, _, _, (adm_T r Y).2 a, (adm_T r Y).2 a', (at_T r).2 e, (goal_T r Y).2 g, fun c => g' ((goal_T r Y).1 c)⟩
  undirected := by
    intro w; obtain ⟨w, rfl⟩ := words r w; obtain ⟨s, m, a, n⟩ := h.undirected w
    exact ⟨_, r.m.to m, (adm_T r Y).2 a, by rw [run_T1]; exact fun c => n ((goal_T r Y).1 c)⟩
  restless := by
    intro t n a k; obtain ⟨s, rfl⟩ := states r t; obtain ⟨m, rfl⟩ := mems r n
    exact h.restless s m ((adm_T r Y).1 a) ((stable_T r Y (p := (s, m))).1 k)
theorem P_inj {p q} (h : P r p = P r q) : p = q :=
  Prod.ext (r.T_inj (congrArg Prod.fst h)) (r.m.inj (congrArg Prod.snd h))
/-- renaming commutes with "what can be met from here" -/
theorem after_rename (p) : (Y.after p).rename r = (Y.rename r).after (P r p) := by
  have e1 : ((Y.after p).rename r).adm = ((Y.rename r).after (P r p)).adm := by
    funext t n; obtain ⟨s, rfl⟩ := states r t; obtain ⟨m, rfl⟩ := mems r n
    apply propext; constructor
    · rintro ⟨w, h⟩; refine ⟨w.map r.u.to, ?_⟩; rw [run_T, h]; show (r.T (r.B (r.T s)), r.m.to (r.m.inv (r.m.to m))) = _; rw [r.BT, r.m.left]
    · rintro ⟨w, h⟩; obtain ⟨w, rfl⟩ := words r w; rw [run_T] at h
      refine ⟨w, ?_⟩; rw [r.BT, r.m.left]; exact P_inj r h
  have e2 : ((Y.after p).rename r).cand = ((Y.rename r).after (P r p)).cand := by
    funext t n x t'; apply propext
    show (_ ∨ _) ↔ (_ ∨ _); refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · show t' = r.T _; rw [← h, r.TB]
    · show r.B t' = _; rw [show t' = r.T _ from h, r.BT]
  have ext : ∀ A Z : Str J W N X, A.adm = Z.adm → A.cand = Z.cand → A.sel = Z.sel → A.mem = Z.mem → A.reset = Z.reset → A.init = Z.init →
      A.goal = Z.goal → A = Z := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl
  exact ext _ _ e1 e2 rfl rfl rfl rfl rfl
theorem Str.isSystem_rename (h : Y.IsSystem) : (Y.rename r).IsSystem := by
  obtain ⟨⟨s, m, a⟩, h⟩ := h
  refine ⟨⟨r.T s, r.m.to m, (adm_T r Y).2 a⟩, fun t n a => ?_⟩
  obtain ⟨s, rfl⟩ := states r t; obtain ⟨m, rfl⟩ := mems r n
  have := core_rename r _ (h s m ((adm_T r Y).1 a)); rwa [after_rename] at this
end
/-- **THEOREM 3: being a system is a property of the isomorphism class.** -/
theorem Str.isSystem_iso {Y : Str I V M U} {Z : Str J W N X} (h : Y.Iso Z) : Y.IsSystem ↔ Z.IsSystem := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨Str.isSystem_rename r Y, fun k => by have := Str.isSystem_rename r.symm _ k; rwa [Str.rename_symm] at this⟩
end Asa
