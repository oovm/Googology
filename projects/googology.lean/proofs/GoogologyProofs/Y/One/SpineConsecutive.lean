import GoogologyProofs.Y.One.SpineBacktrack

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l n j : ℕ} {p q u v : Word}

/-- Consecutive permanent changes need not be consecutive visits. -/
structure Consecutive (i time : ℕ → ℕ) (tail : ℕ → Word) (k l : ℕ) : Prop where
  first : FinalChange i time tail k
  later : k < l
  last : FinalChange i time tail l
  minimum : ∀ j > k, offset i time tail l ≤ offset i time tail j

theorem Consecutive.no_middle (h : Consecutive i time tail k l)
    (kj : k < j) (jl : j < l) : ¬FinalChange i time tail j :=
  fun mid => (mid l jl).not_ge (h.minimum j kj)

theorem Residues.consecutive (res : Residues i time tail) (first : FinalChange i time tail k) :
    ∃ l, Consecutive i time tail k l := by
  classical
  have ex := res.final_changes (k+1)
  let m := Nat.find ex
  obtain ⟨km,last⟩ := Nat.find_spec ex
  change k < m at km
  change FinalChange i time tail m at last
  refine ⟨m,first,km,last,?_⟩
  intro j kj
  rcases le_or_gt m j with le|lt
  · rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (last _ lt).le
  have help (s : ℕ) (sm : s ≤ m) (ks : k < s) :
      ∀ t ≥ s, offset i time tail m ≤ offset i time tail t := by
    induction sm using Nat.decreasingInduction with
    | self =>
      intro t mt
      rcases mt.eq_or_lt with eq|h
      · rw [eq]
      exact (last _ h).le
    | of_succ s sm ih =>
      intro t st
      have after := ih (by omega)
      rcases st.eq_or_lt with rfl|h
      · by_contra! bad
        exact Nat.find_min ex sm ⟨ks,fun w sw => bad.trans_le (after w sw)⟩
      exact after _ h
  exact help j lt.le kj j le_rfl

/-- The prefix just before the next permanent replacement is already
present immediately after the previous one, even across temporary changes. -/
theorem Consecutive.prefix (pair : Consecutive i time tail k l)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (pre : v <+: tail l) (size : v.length+1 = offset i time tail l) :
    v <+: tail (k+1) := by
  have le : k+1 ≤ l := pair.later
  suffices ∀ j ≤ l, k < j → v <+: tail j from this _ le (Nat.lt_succ_self _)
  intro j jl
  induction jl using Nat.decreasingInduction with
  | self => exact fun _ => pre
  | of_succ j jl ih =>
    intro kj
    obtain ⟨z,left,right,len⟩ := (chain.pivot t seed pos j).prefix
    change z.length+1 = offset i time tail j at len
    have := pair.minimum j kj
    exact (shorter_prefix (ih (by omega)) right (by omega)).trans left

/-- The old digit at a permanent position is raised only as far as
the actual choice, which may be strictly below the old digit. -/
def AdmitsChoice (p : Word) (a : ℕ) (i r time : ℕ → ℕ) (tail : ℕ → Word) (k : ℕ) : Prop :=
  ∃ u : Word, u.length+1 = offset i time tail k ∧ u <+: tail k ∧
    Standard (p ++ (a :: u) ++ [r (time k)])

theorem AdmitsChoice.at_prefix (ok : AdmitsChoice p a i r time tail k)
    (pre : u <+: tail k) (size : u.length+1 = offset i time tail k) :
    Standard (p ++ (a :: u) ++ [r (time k)]) := by
  obtain ⟨v,len,sub,std⟩ := ok
  rw [(shorter_prefix pre sub (by omega)).eq_of_length (by omega)]
  exact std

theorem Consecutive.right_choice (pair : Consecutive i time tail k l)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a)
    (new : AtContext x time tail a (k+1) q) (pad : Pad q a 0) :
    AdmitsChoice q a i r time tail l := by
  obtain ⟨v,y,len,sub,cap,big,_,_⟩ := chain.final_digit t seed (by omega) pair.last
  have pre := (show v <+: v ++ [y] from ⟨_,rfl⟩).trans sub
  have early := pair.prefix chain t seed (by omega) pre len
  have std := chain.project_common t seed lo new pad pair.later sub early ⟨_,rfl⟩ (by simp)
  rw [← List.cons_append,← List.append_assoc] at std
  exact ⟨v,len,pre,Fan.lower_to std (by omega) cap⟩

end Googology.Y.One.Spine
