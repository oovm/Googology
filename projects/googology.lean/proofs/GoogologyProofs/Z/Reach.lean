import GoogologyProofs.Z.Digits

namespace Googology.Z.Trial
open Uniform Arithmetic Z2

/-- Once a run starts it keeps the very same certificate. -/
theorem keeps_ticket {z : Node} {c : Ticket} {a : Point}
    (h : program.Steps z (.inr (c,a))) : ∃ t, z = .inr (c,t) := by
  generalize hs : (Sum.inr (c,a) : Node) = s at h
  induction h generalizing a with
  | single h =>
    cases hs
    obtain ⟨_,t,_,_,eq⟩ := (move_iff ..).mp h
    exact ⟨t,eq⟩
  | tail _ e ih =>
    cases hs
    obtain ⟨_,t,_,_,eq⟩ := (move_iff ..).mp e
    exact ih eq.symm

/-- The only dependence on the starting bound is the admission of
    the first instruction. The rest of the run can be replayed. -/
theorem replay {b : Bound} {z : Node} (h : program.Steps z (.inl b)) :
    ∃ c a k, z = .inr (c,a) ∧ c.rows = some k ∧ b.fits k ∧
      ∀ d : Bound, d.fits k → program.Steps z (.inl d) := by
  cases h with
  | single e =>
    obtain ⟨c,x,k,r,f,rfl⟩ := (start_iff ..).mp e
    exact ⟨c,_,k,rfl,r,f,fun d g => .single ((start_iff ..).mpr ⟨c,x,k,r,g,rfl⟩)⟩
  | tail path e =>
    obtain ⟨c,x,k,r,f,rfl⟩ := (start_iff ..).mp e
    obtain ⟨a,eq⟩ := keeps_ticket path
    exact ⟨c,a,k,eq,r,f,fun d g => .tail path ((start_iff ..).mpr ⟨c,x,k,r,g,rfl⟩)⟩

theorem ticket_index {c : Ticket} {k} (r : c.rows = some k) :
    index c + 1 = k := by
  obtain ⟨_,e,rfl⟩ := c.correct r
  simp [index,r]

/-- Restrict the generated domain, not arbitrary decoded states. -/
theorem below_seed_iff (z : Node) (n : Nat) :
    program.Steps z (.inl (.finite (n+1))) ↔
      program.Steps z (.inl .omega) ∧ ∃ c a, z = .inr (c,a) ∧ index c ≤ n := by
  constructor
  · intro h
    obtain ⟨c,a,k,eq,r,f,g⟩ := replay h
    exact ⟨g .omega trivial,c,a,eq,Nat.le_of_succ_le_succ ((ticket_index r).le.trans f)⟩
  · rintro ⟨h,c,a,rfl,l⟩
    obtain ⟨d,t,k,eq,r,_,g⟩ := replay h
    cases eq
    exact g _ ((ticket_index r).ge.trans (Nat.succ_le_succ l))

theorem omega_paths (z : Node) :
    program.Steps z (.inl .omega) ↔ ∃ n, program.Steps z (.inl (.finite (n+1))) := by
  constructor
  · intro h
    obtain ⟨c,a,_,eq,_⟩ := replay h
    exact ⟨index c,(below_seed_iff ..).mpr ⟨h,c,a,eq,le_rfl⟩⟩
  · rintro ⟨n,h⟩
    exact ((below_seed_iff ..).mp h).1

/-- The comparison occurs somewhere on a genuine, nonempty run. -/
def Appears (b : Bound) (p : Formula) : Prop :=
  ∃ c : Ticket, c.code = p ∧ ∃ a : Point, program.Steps (.inr (c,a)) (.inl b)

theorem appears_iff (n : Nat) (p : Formula) :
    Appears (.finite (n+1)) p ↔
      Formula.arithmetic 2 p ∧ ∃ e : Evidence p, e.cost ≤ n := by
  constructor
  · rintro ⟨c,rfl,a,h⟩
    obtain ⟨d,t,k,eq,r,f,_⟩ := replay h
    cases eq
    obtain ⟨arith,e,g⟩ := Ticket.correct r
    exact ⟨arith,e,Nat.le_of_succ_le_succ (g.le.trans f)⟩
  · rintro ⟨a,e,l⟩
    exact ⟨ticket e,ticket_code e,⟨0,[]⟩,.single ((start_iff ..).mpr
      ⟨_,0,_,ticket_rows e a,Nat.succ_le_succ l,rfl⟩)⟩

theorem appears_three (p : Formula) :
    Appears (.finite 3) p ↔ Formula.arithmetic 2 p ∧ Proves (least p) := by
  rw [appears_iff 2]
  constructor
  · rintro ⟨a,e,l⟩
    refine ⟨a,?_⟩
    cases e with
    | nat => exact Natural.least_nat
    | proof d => exact (open_iff a).mp ⟨d,l⟩
  · rintro ⟨a,h⟩
    obtain ⟨d,l⟩ := (open_iff a).mpr h
    exact ⟨a,.proof d,l⟩

theorem appears_omega (p : Formula) :
    Appears .omega p ↔ ∃ n, Appears (.finite (n+1)) p := by
  constructor
  · rintro ⟨c,e,a,h⟩
    obtain ⟨n,g⟩ := (omega_paths _).mp h
    exact ⟨n,c,e,a,g⟩
  · rintro ⟨n,c,e,a,h⟩
    exact ⟨c,e,a,(omega_paths _).mpr ⟨n,h⟩⟩

namespace Notation
variable {α : Type} [DecidableEq α] (N : Notation α)

theorem paths {s : Node} {y : α} :
    N.vm.Steps y (N.write s) ↔ ∃ t, program.Steps t s ∧ y = N.write t := by
  constructor
  · intro h
    generalize hs : N.write s = x at h
    induction h generalizing s with
    | single e =>
      cases hs
      obtain ⟨t,l,rfl⟩ := N.step.mp e
      exact ⟨t,.single l,rfl⟩
    | tail _ e ih =>
      cases hs
      obtain ⟨t,l,eq⟩ := N.step.mp e
      obtain ⟨u,p,g⟩ := ih eq.symm
      exact ⟨u,.tail p l,g⟩
  · rintro ⟨t,h,rfl⟩
    induction h with
    | single e => exact .single (N.step.mpr ⟨_,e,rfl⟩)
    | tail _ e ih => exact .tail ih (N.step.mpr ⟨_,e,rfl⟩)

theorem generated (y : α) :
    N.vm.Steps y (N.write (.inl .omega)) ↔
      ∃ n, N.vm.Steps y (N.write (.inl (.finite (n+1)))) := by
  simp only [N.paths,omega_paths]
  constructor
  · rintro ⟨t,⟨n,h⟩,eq⟩
    exact ⟨n,t,h,eq⟩
  · rintro ⟨n,t,h,eq⟩
    exact ⟨t,⟨n,h⟩,eq⟩

end Notation

theorem matrix_cut (m : List (List Nat)) (n : Nat) :
    zms.vm.Steps (.rows m) (.seed (.finite (n+1))) ↔
      zms.vm.Steps (.rows m) (.seed .omega) ∧ m.length ≤ n+1 := by
  change zms.vm.Steps _ (zms.write (.inl (.finite (n+1)))) ↔
    zms.vm.Steps _ (zms.write (.inl .omega)) ∧ _
  rw [zms.paths,zms.paths]
  constructor
  · rintro ⟨z,h,eq⟩
    obtain ⟨g,c,a,rfl,l⟩ := (below_seed_iff ..).mp h
    refine ⟨⟨_,g,eq⟩,?_⟩
    have e := Rect.rows.inj eq
    rw [e]
    simpa [grid] using l
  · rintro ⟨⟨z,h,eq⟩,l⟩
    obtain ⟨c,a,_,rfl,_⟩ := replay h
    refine ⟨_,(below_seed_iff ..).mpr ⟨h,c,a,rfl,?_⟩,eq⟩
    have e := Rect.rows.inj eq
    rw [e] at l
    simpa [grid] using l

theorem word_cut (k n : Nat) (r : Word) :
    zss.vm.Steps (0 :: k :: r) [1,n+1] ↔
      zss.vm.Steps (0 :: k :: r) [1] ∧ k ≤ n := by
  change zss.vm.Steps _ (zss.write (.inl (.finite (n+1)))) ↔
    zss.vm.Steps _ (zss.write (.inl .omega)) ∧ _
  rw [zss.paths,zss.paths]
  constructor
  · rintro ⟨z,h,eq⟩
    obtain ⟨g,c,a,rfl,l⟩ := (below_seed_iff ..).mp h
    have e : k = index c := (List.cons.inj (List.cons.inj eq).2).1
    exact ⟨⟨_,g,eq⟩,e ▸ l⟩
  · rintro ⟨⟨z,h,eq⟩,l⟩
    obtain ⟨c,a,_,rfl,_⟩ := replay h
    have e : k = index c := (List.cons.inj (List.cons.inj eq).2).1
    exact ⟨_,(below_seed_iff ..).mpr ⟨h,c,a,rfl,e ▸ l⟩,eq⟩

end Googology.Z.Trial
