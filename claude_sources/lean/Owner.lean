import Asa
/-! The owner's machine (source: Kim3 spec/pasted/PASTED_2026-12-12.txt, L2763-L2777), as an instance of `System`,
and what the 1,749 records decide about it. -/
namespace Asa

@[ext] structure Rec where
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  C : Nat
deriving DecidableEq

def Rec.at (r : Rec) (i : Fin 7) : Nat := [r.x1, r.x2, r.x3, r.x4, r.x5, r.x6, r.C].getD i.val 0
theorem Rec.at_ext (r s : Rec) (h : ∀ i, r.at i = s.at i) : r = s := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
  simp [Rec.at] at h0 h1 h2 h3 h4 h5 h6
  ext <;> assumption

/-- 1. Space: increasing six in 1..37, C in 1..7, and the rule C ≤ x₄. -/
def Omega (r : Rec) : Prop :=
  1 ≤ r.x1 ∧ r.x1 < r.x2 ∧ r.x2 < r.x3 ∧ r.x3 < r.x4 ∧ r.x4 < r.x5 ∧ r.x5 < r.x6 ∧ r.x6 ≤ 37 ∧ 1 ≤ r.C ∧ r.C ≤ 7 ∧ r.C ≤ r.x4
instance (r) : Decidable (Omega r) := by unfold Omega; infer_instance

/-- Active history: the states and days since the last reset. -/
abbrev Hist := List (Rec × Nat)

/-- 2. Law: the filter (candidates) and the choice g. -/
structure Law where
  filt : Rec → Hist → Nat → Rec → Prop
  g    : Rec → Hist → Nat → Rec
  ok   : ∀ s h t, Omega s → filt s h t (g s h t) ∧ Omega (g s h t)

/-- 3. Boundary: `rst` marks the days on which the memory is emptied.  THE MACHINE. -/
def Machine (L : Law) (rst : Nat → Bool) (goal : Rec → Prop) : System 7 Rec Hist Nat where
  comp := fun i r => r.at i
  ext := Rec.at_ext
  adm := Omega
  cand := fun s h t s' => L.filt s h t s' ∧ Omega s'
  sel := L.g
  mem := fun s h t => (s, t) :: h
  reset := rst
  init := fun _ => []
  goal := goal
  sel_cand := fun s h t a => L.ok s h t a
  cand_adm := fun _ _ _ _ c => c.2

def System.trace {n S M U} (Y : System n S M U) (p : S × M) : List U → List S
  | [] => []
  | u :: w => (Y.step p u).1 :: System.trace Y (Y.step p u) w

def toRec : Nat × List Nat × Nat → Nat × Rec
  | (t, [a, b, c, d, e, f], C) => (t, ⟨a, b, c, d, e, f, C⟩)
  | (t, _, C) => (t, ⟨0, 0, 0, 0, 0, 0, C⟩)
def table : List (Nat × Rec) := records.map toRec
def first : Rec := ((table.head?).map (·.2)).getD ⟨0,0,0,0,0,0,0⟩
def days : List Nat := table.tail.map (·.1)
def states : List Rec := table.tail.map (·.2)

set_option maxRecDepth 100000 in
theorem table_size : table.length = 1749 := by decide +kernel
set_option maxRecDepth 100000 in
/-- Every record lies in Ω. -/
theorem table_in_Omega : table.all (fun p => decide (Omega p.2)) = true := by decide +kernel

def look (t : Nat) : Option Rec := (table.tail.find? (fun p => Nat.beq p.1 t)).map (·.2)
theorem look_Omega {t r} (h : look t = some r) : Omega r := by
  unfold look at h; rw [Option.map_eq_some'] at h; obtain ⟨p, hp, rfl⟩ := h
  exact of_decide_eq_true (List.all_eq_true.mp table_in_Omega p (List.mem_of_mem_tail (List.mem_of_find?_eq_some hp)))
set_option maxRecDepth 100000 in
theorem days_incr : incr days = true := by decide +kernel
theorem find_of_mem : ∀ (l : List (Nat × Rec)), (l.map (·.1)).Pairwise (· < ·) → ∀ p ∈ l,
    l.find? (fun q => Nat.beq q.1 p.1) = some p := by
  intro l; induction l with
  | nil => intro _ p h; cases h
  | cons a l ih =>
    intro hl p hp; rw [List.map_cons, List.pairwise_cons] at hl
    cases hp with
    | head => simp [List.find?_cons]
    | tail _ hp =>
      have lt := hl.1 p.1 (List.mem_map_of_mem _ hp)
      have : Nat.beq a.1 p.1 = false := by
        cases h : Nat.beq a.1 p.1 with
        | false => rfl
        | true => have := Nat.eq_of_beq_eq_true h; omega
      rw [List.find?_cons, this]; exact ih hl.2 p hp
theorem look_days : days.map look = states.map some := by
  unfold days states; rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro p hp
  show (table.tail.find? _).map _ = _
  rw [find_of_mem table.tail (pairwise_of_incr _ days_incr) p hp]; rfl

/-- follow the table on its days, and `e` on all other days -/
def follow (e : Rec → Hist → Nat → Rec) (he : ∀ s h t, Omega s → Omega (e s h t)) : Law where
  filt := fun _ _ _ _ => True
  g := fun s h t => (look t).getD (e s h t)
  ok := by
    intro s h t a; refine ⟨trivial, ?_⟩
    show Omega ((look t).getD (e s h t))
    cases hl : look t with
    | none => exact he s h t a
    | some r => exact look_Omega hl

theorem next_eq (L rst goal s h t) : (Machine L rst goal).next s h t = L.g s (if rst t then [] else h) t := by
  simp [System.next, System.step, System.live, Machine]

attribute [irreducible] look
theorem follow_none {t} (hl : look t = none) (e he rst goal s h) :
    (Machine (follow e he) rst goal).next s h t = e s (if rst t then [] else h) t := by
  rw [next_eq]; show (look t).getD _ = _; rw [hl]; rfl
theorem follow_some {t r} (hl : look t = some r) (e he rst goal s h) :
    (Machine (follow e he) rst goal).next s h t = r := by
  rw [next_eq]; show (look t).getD _ = _; rw [hl]; rfl
def rdL (s s' : Rec) : List (Fin 7) → Nat
  | [] => 0
  | i :: l => ((s.at i - s'.at i) + (s'.at i - s.at i)) + rdL s s' l
def rd (s s' : Rec) : Nat := rdL s s' (List.ofFn id)
theorem dist_eq (L rst goal s s') : (Machine L rst goal).dist s s' = rd s s' := by
  have : ∀ l, (Machine L rst goal).distL s s' l = rdL s s' l := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => unfold System.distL rdL; rw [ih]; rfl
  exact this _

/-- Every such law reproduces the whole table, in order, from the first record. -/
theorem follow_reproduces (e he rst goal h) : (Machine (follow e he) rst goal).trace (first, h) days = states := by
  have key : ∀ (ds : List Nat) (ss : List Rec), ds.map look = ss.map some → ∀ p : Rec × Hist,
      (Machine (follow e he) rst goal).trace p ds = ss := by
    intro ds; induction ds with
    | nil => intro ss h p; cases ss with
      | nil => rfl
      | cons _ _ => simp at h
    | cons d ds ih => intro ss h p; cases ss with
      | nil => simp at h
      | cons r ss =>
        simp only [List.map_cons, List.cons.injEq] at h
        have e1 : ((Machine (follow e he) rst goal).step p d).1 = r := by
          have := next_eq (follow e he) rst goal p.1 p.2 d
          unfold System.next at this; rw [this]; simp [follow, h.1]
        rw [System.trace, e1, ih ss h.2]
  exact key days states look_days (first, h)

def base : Rec := ⟨3, 6, 9, 12, 15, 18, 1⟩
def bump : Fin 7 → Rec
  | 0 => ⟨4, 6, 9, 12, 15, 18, 1⟩ | 1 => ⟨3, 7, 9, 12, 15, 18, 1⟩ | 2 => ⟨3, 6, 10, 12, 15, 18, 1⟩
  | 3 => ⟨3, 6, 9, 13, 15, 18, 1⟩ | 4 => ⟨3, 6, 9, 12, 16, 18, 1⟩ | 5 => ⟨3, 6, 9, 12, 15, 19, 1⟩
  | 6 => ⟨3, 6, 9, 12, 15, 18, 2⟩
def A : Rec := ⟨1, 2, 3, 4, 5, 6, 1⟩
def B : Rec := ⟨21, 22, 23, 24, 25, 26, 2⟩
def rich (s : Rec) (h : Hist) (t : Nat) : Rec :=
  if t = 0 then (if s = base then A else B) else if t = 1 then (if h.isEmpty then A else B) else s
def flat (_ : Rec) (_ : Hist) (_ : Nat) : Rec := base
theorem flat_ok (s h t) (_ : Omega s) : Omega (flat s h t) := by show Omega base; decide
theorem rich_ok (s h t) (a : Omega s) : Omega (rich s h t) := by
  unfold rich; split
  · split <;> decide
  · split
    · split <;> decide
    · exact a
def odd (r : Rec) : Prop := (r.x6 + r.C) % 2 = 1
instance (r) : Decidable (odd r) := by unfold odd; infer_instance

def d1 := 734204
def d2 := 734208
def rec1 : Rec := ⟨2, 7, 8, 9, 13, 28, 3⟩
def rec2 : Rec := ⟨3, 7, 14, 17, 18, 20, 1⟩
set_option maxRecDepth 100000 in
theorem lk : look 0 = none ∧ look 1 = none ∧ look 2 = none ∧ look d1 = some rec1 ∧ look d2 = some rec2 := by decide +kernel

section
variable (rst : Nat → Bool)
abbrev Rich := Machine (follow rich rich_ok) rst odd
abbrev Flat (goal : Rec → Prop) := Machine (follow flat flat_ok) rst goal
theorem rich0 (s h) : (Rich rst).next s h 0 = if s = base then A else B := by
  rw [follow_none lk.1]; unfold rich; exact if_pos rfl
theorem rich2 (s h) : (Rich rst).next s h 2 = s := by
  rw [follow_none lk.2.2.1]; unfold rich; rw [if_neg (by decide), if_neg (by decide)]
theorem richd1 (s h) : (Rich rst).next s h d1 = rec1 := follow_some lk.2.2.2.1 _ _ _ _ _ _
theorem richd2 (s h) : (Rich rst).next s h d2 = rec2 := follow_some lk.2.2.2.2 _ _ _ _ _ _
theorem rich1 (s h) (hr : rst 1 = false) : (Rich rst).next s h 1 = if h.isEmpty then A else B := by
  rw [follow_none lk.2.1, hr]; unfold rich; rw [if_neg (by decide), if_pos rfl]; rfl
theorem AB : ∀ j : Fin 7, A.at j ≠ B.at j := by decide
theorem infl0 (i j) : (Rich rst).InflAt 0 i j := by
  refine ⟨base, bump i, [], by show Omega _; decide, ?_, ?_, ?_⟩
  · show Omega (bump i); revert i; decide
  · show ∀ k, k ≠ i → base.at k = (bump i).at k; revert i; decide
  · rw [rich0, rich0, if_pos rfl, if_neg (by revert i; decide)]; exact AB j

/-- The table is compatible with a machine that satisfies ALL nine clauses. -/
theorem rich_isSystem (hr : rst 1 = false) : (Rich rst).IsSystem where
  linked := by
    intro i; refine ⟨if i = 0 then 1 else 0, ?_, Or.inl ⟨0, infl0 rst _ _⟩⟩; revert i; decide
  purposeful := by
    intro s m _; refine ⟨[d1], ?_⟩
    have := richd1 rst s m; unfold System.next at this
    show odd ((Rich rst).step (s, m) d1).1; rw [this]; decide
  feedback := ⟨0, 1, by decide, ⟨0, ⟨0, infl0 rst _ _⟩⟩, ⟨0, ⟨0, infl0 rst _ _⟩⟩⟩
  nonlinear := by
    refine ⟨⟨base, bump 0, [], 0, by show Omega _; decide, by show Omega _; decide, by rw [dist_eq]; decide, ?_⟩,
      ⟨base, bump 0, [], 2, by show Omega _; decide, by show Omega _; decide, by rw [dist_eq]; decide, ?_⟩,
      ⟨base, bump 0, [], d1, by show Omega _; decide, by show Omega _; decide, by rw [dist_eq]; decide, ?_⟩⟩
    · show _ < _; rw [rich0, rich0, dist_eq, dist_eq]; decide
    · show _ = _; rw [rich2, rich2]
    · show _ = 0; rw [richd1, richd1, dist_eq]; decide
  history := ⟨base, [], [(base, 0)], 1, by show Omega _; decide, by rw [rich1 _ _ _ hr, rich1 _ _ _ hr]; decide⟩
  dynamicNet := ⟨0, d1, 0, 1, infl0 rst _ _, by rintro ⟨s, s', m, _, _, _, h⟩; rw [richd1, richd1] at h; exact h rfl⟩
  emergent := by
    intro i
    refine ⟨base, if i = 5 then bump 6 else bump 5, by show Omega _; decide, ?_, ?_, by show odd _; decide, ?_⟩
    · show Omega _; revert i; decide
    · show Rec.at _ i = Rec.at _ i; revert i; decide
    · show ¬ odd _; revert i; decide
  noEquilibrium := by
    intro s m _
    by_cases h : s = rec1
    · exact ⟨d2, by rw [richd2, h]; decide⟩
    · exact ⟨d1, by rw [richd1]; exact fun e => h e.symm⟩
  critical := by
    refine ⟨6, bump 6, [], d1, by show Omega _; decide, by rw [richd1]; show odd _; decide, ?_⟩
    intro s' ⟨hC, hx⟩ ho
    have h5 := hx 5 (by decide); rw [richd1] at h5
    have a : s'.C = 2 := hC
    have b : s'.x6 = 28 := h5
    have : (s'.x6 + s'.C) % 2 = 1 := ho
    rw [a, b] at this; exact absurd this (by decide)

/-- The table is equally compatible with a machine with no link between components at all. -/
theorem flat_not (goal) : ¬ (Flat rst goal).Linked ∧ ¬ (Flat rst goal).Feedback ∧ (Flat rst goal).Loose := by
  have no : ∀ i j, ¬ (Flat rst goal).Infl i j := by
    rintro i j ⟨u, s, s', m, _, _, _, h⟩; 
    cases hl : look u with
    | none => rw [follow_none hl, follow_none hl] at h; exact h rfl
    | some r => rw [follow_some hl, follow_some hl] at h; exact h rfl
  refine ⟨fun h => ?_, ?_, fun i j _ => no i j⟩
  · obtain ⟨j, _, h | h⟩ := h 0 <;> exact no _ _ h
  · rintro ⟨i, j, _, ⟨a, p⟩, _⟩
    rcases a with ⟨a, ha⟩; cases a with
    | zero => exact no _ _ p
    | succ a => obtain ⟨l, q, _⟩ := p; exact no _ _ q
end

/-- MAIN: same space, same boundary, same goal, same 1,748 observed transitions;
one machine satisfies the whole definition and the other does not.
So neither the space nor the table is the system: the missing datum is the law. -/
theorem space_and_table_do_not_determine_the_system (rst : Nat → Bool) (hr : rst 1 = false) :
    ∃ L L' : Law, ∃ goal : Rec → Prop,
      (∀ h, (Machine L rst goal).trace (first, h) days = states) ∧
      (∀ h, (Machine L' rst goal).trace (first, h) days = states) ∧
      (Machine L rst goal).IsSystem ∧ ¬ (Machine L' rst goal).IsSystem :=
  ⟨_, _, odd, follow_reproduces rich rich_ok rst odd, follow_reproduces flat flat_ok rst odd,
    rich_isSystem rst hr, fun h => (flat_not rst odd).1 h.linked⟩
end Asa
