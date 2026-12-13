import GoogologyProofs.Y.One.SpineDeep

noncomputable section
namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

theorem Trace.keep {m j : ℕ} (t : Trace x i b) (z : x 0 = [1,n+3]) (le : m ≤ j) :
    (x m).dropLast <+: (x j).dropLast := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (t.prefix z _)

theorem four_of_hard {w : Word} (h : Hard w) (f : ¬Deep w) : ∃ p : Word, w = p ++ [4] := by
  obtain ⟨q,a,l,e⟩ := h.2
  have hi : ¬4 < a := fun u => f ⟨h.1,_,_,u,e⟩
  exact ⟨q,by rwa [show a = 4 by omega] at e⟩

theorem Trace.has_two (t : Trace x i b) (z : x 0 = [1,n+3]) {m : ℕ}
    (f : ∀ j ≥ m, ¬Deep (x j)) : ∃ j ≥ m, 2 ∈ (x j).dropLast := by
  obtain ⟨l,lo,h⟩ := t.hard z m
  obtain ⟨p,e⟩ := four_of_hard h (f l lo)
  have three : 3 ∈ (x (l+1)).dropLast := by
    have g := t.node z l
    have u := t l
    rw [e] at g u
    rw [u.2.2.2,List.dropLast_concat]
    have pre : p ++ [3] <+: read (p ++ [4]) (i l) := by
      rw [← one (a := 3) g.std (by decide)]
      exact nested g.std g.active u.1
    exact pre.mem (by simp)
  obtain ⟨j,le,hj⟩ := t.hard z (l+1)
  have hit := (t.keep z le).mem three
  obtain ⟨q,eq⟩ := four_of_hard hj (f j (by omega))
  have g := t.node z j
  rw [eq] at hit g hj
  rw [List.dropLast_concat] at hit
  refine ⟨j,by omega,?_⟩
  rw [eq,List.dropLast_concat]
  by_contra miss
  exact no_three (p := []) (by simpa using g) miss (by simpa using hj.1) hit

theorem bound_track (w : Word) : ∃ k, Bounded k (track w) := by
  suffices ∀ v : Word, ∃ k, Bounded k v from this (track w)
  intro v
  induction v with
  | nil => exact ⟨0,by simp [Bounded]⟩
  | cons a v ih =>
    obtain ⟨k,bv⟩ := ih
    refine ⟨max k (a+1),fun u e => ?_⟩
    rcases List.mem_cons.mp e with rfl|mem
    · omega
    · exact (bv u mem).trans_le (le_max_left _ _)

/-- Arbitrarily many plain steps may separate successive strict decreases. -/
theorem Trace.deep (t : Trace x i b) (z : x 0 = [1,n+3]) (m : ℕ) :
    ∃ j ≥ m, Deep (x j) := by
  by_contra! f
  obtain ⟨a,lo,hit⟩ := t.has_two z f
  obtain ⟨k,bd⟩ := bound_track (x a)
  let r := fun j => score k 0 (track (x j))
  have step (j) (l : a ≤ j) (d : Bounded k (track (x j))) :=
    below_deep (t.node z j) (t.step j) (f _ (lo.trans l)) ((t.keep z l).mem hit) d
  have bound (j) (l : a ≤ j) : Bounded k (track (x j)) := by
    induction l with
    | refl => exact bd
    | step l ih => exact (step _ l ih).1
  have dec (j) (l : a ≤ j) : ∃ s ≥ a, r s < r j := by
    obtain ⟨q,bq,no⟩ := t.nonplain z j
    have less : r q ≤ r j := by
      clear no
      induction bq with
      | refl => exact le_rfl
      | step u ih => exact (step _ (l.trans u) (bound _ (l.trans u))).2.1.trans ih
    exact ⟨q+1,by omega,((step q (l.trans bq) (bound _ (l.trans bq))).2.2 no).trans_le less⟩
  have bad (o : O) : ∀ j ≥ a, r j = o → False := by
    induction o using (wellFounded_lt (α := O)).induction with
    | h o ih =>
      rintro j l rfl
      obtain ⟨s,ls,lt⟩ := dec j l
      exact ih _ lt s ls rfl
  exact bad _ a le_rfl rfl

/-- A visit is witnessed by a finite nonempty path. Endpoints alone
are filtered, so an earlier deep visit can be included in the path. -/
def visits : VM Word Unit where
  exec w _ v := Deep v ∧ machine.Steps v w

theorem seed_visit (n : ℕ) :
    Acc visits.Step [1,n+3] ↔ Acc machine.Step [1,n+3] := by
  constructor
  · intro a
    by_contra h
    obtain ⟨x,i,b,z,t⟩ := (trace_iff _).mp h
    have next (m : ℕ) : ∃ j, visits.Step (x j) (x m) := by
      obtain ⟨j,le,d⟩ := t.deep z (m+1)
      refine ⟨j,(),d,?_⟩
      clear d
      induction le with
      | refl => exact .single (t.step m)
      | step _ ih => exact ih.head (t.step _)
    suffices ∀ v, Acc visits.Step v → ∀ j, x j = v → False from this _ a 0 z
    intro v g
    induction g with
    | intro v _ ih =>
      rintro j rfl
      obtain ⟨q,e⟩ := next j
      exact ih _ e q rfl
  · intro a
    have r : Acc machine.Steps [1,n+3] := a.transGen
    have sub (v : Word) (g : Acc machine.Steps v) : Acc visits.Step v := by
      induction g with
      | intro v _ ih =>
        constructor
        rintro u ⟨_,_,p⟩
        exact ih u p
    exact sub _ r

def VisitAll := ∀ n : ℕ, Acc visits.Step [1,n+4]

theorem visit_all : VisitAll ↔ All := by
  constructor
  · intro h n
    cases n with
    | zero => exact three
    | succ n => exact (seed_visit (n+1)).mp (h n)
  · exact fun h n => (seed_visit (n+1)).mpr (h (n+1))

theorem visit_global : program.Terminates ↔ VisitAll := global.trans visit_all.symm

theorem visit_four : Acc program.Step (One.seed 2) ↔ Acc visits.Step [1,4] := by
  rw [seed_equiv 1,and_iff_right three_accessible]
  exact (seed_visit 1).symm

theorem visit_limit (a : VisitAll) :
    One.limit (visit_global.mpr a) = ⨆ n, cumulative (visit_all.mp a) n :=
  limit (visit_all.mp a)

end Googology.Y.One.Spine
