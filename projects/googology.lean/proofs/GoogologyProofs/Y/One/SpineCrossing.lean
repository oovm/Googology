import GoogologyProofs.Y.One.SpineReturn

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i b : ℕ → ℕ} {n m l a j : ℕ}

/-- A crossing is counted only in the settled part of the final word.
No condition on the pending value at time l is needed. -/
theorem Trace.crossing (t : Trace x i b) (z : x 0 = [1,n+3]) (le : m ≤ l)
    (g : Boundary (x m) j) (live : j < (x m).length-1) (val : (initial (x m)).value j = a) :
    (∃ k, j < k ∧ k < (x l).length-1 ∧ (initial (x l)).value k ≤ a) ↔
    ∃ s, m ≤ s ∧ s < l ∧ tip (x s) ≤ a+1 := by
  constructor
  · rintro ⟨k,lo,hi,small⟩
    by_contra! avoid
    rcases le.eq_or_lt with rfl|lt
    · have h := g.above k lo (by omega)
      omega
    cases l with
    | zero => omega
    | succ l =>
      have h := avoid l (by omega) (Nat.lt_succ_self _)
      have u := t.preserves z (by omega : m ≤ l) g live val
        (fun s p q => avoid s p (by omega)) (by omega)
      have grow := (t.grows z).monotone (by omega : m ≤ l)
      change (x m).length ≤ (x l).length at grow
      have eq := (t.column z (by omega : m ≤ l) live).trans val
      have out := (t l).2.2.2
      rw [out,List.length_append,List.length_singleton,Nat.add_sub_cancel] at hi
      rw [out,prefix_value_eq (show read (x l) (i l) <+: read (x l) (i l) ++ [b l]
        from ⟨_,rfl⟩) hi] at small
      have bound := u.read_above (t.node z l) (by omega) (by rw [eq];exact h) (i l) lo hi
      omega
  · rintro ⟨s,p,q,sm⟩
    have h := t.fixed_tip z q
    have low := (t.grows z).monotone p
    have upper := t.grows z q
    change (x m).length ≤ (x s).length at low
    change (x s).length < (x l).length at upper
    exact ⟨(x s).length-1,by omega,by omega,by omega⟩

theorem Trace.new_two (t : Trace x i b) (z : x 0 = [1,n+3]) (le : m ≤ l)
    (seen : 2 ∈ (x m).dropLast) :
    (∃ k, (x m).length-1 ≤ k ∧ k < (x l).length-1 ∧ (initial (x l)).value k = 2) ↔
    ∃ s, m ≤ s ∧ s < l ∧ tip (x s) = 3 := by
  obtain ⟨j,g,u,v⟩ := (t.node z m).last_boundary seen
  constructor
  · rintro ⟨k,h,p,q⟩
    obtain ⟨s,lo,hi,bnd⟩ := (t.crossing z le g u v).mp ⟨k,by omega,p,q.le⟩
    have large := (t.node z s).tip_large
    exact ⟨s,lo,hi,by omega⟩
  · rintro ⟨s,p,q,r⟩
    have eq := t.fixed_tip z q
    have low := (t.grows z).monotone p
    have high := t.grows z q
    change (x m).length ≤ (x s).length at low
    change (x s).length < (x l).length at high
    exact ⟨(x s).length-1,by omega,by omega,by omega⟩

theorem Trace.recurrent_two (t : Trace x i b) (z : x 0 = [1,n+3]) :
    (∀ m, ∃ l ≥ m, ∃ k, (x m).length-1 ≤ k ∧ k < (x l).length-1 ∧
      (initial (x l)).value k = 2) ↔
    ∀ m, ∃ s ≥ m, tip (x s) = 3 := by
  constructor
  · intro many m
    obtain ⟨l,le,k,_,hi,e⟩ := many m
    have seen : 2 ∈ (x l).dropLast := by
      have h : k < (x l).dropLast.length := by rwa [List.length_dropLast]
      rw [prefix_value_eq (List.dropLast_prefix (x l)) h] at e
      simp only [initial,List.getElem?_eq_getElem h,Option.getD_some] at e
      exact e ▸ List.getElem_mem h
    obtain ⟨r,p,u⟩ := many l
    obtain ⟨s,a,_,b⟩ := (t.new_two z p seen).mp u
    exact ⟨s,le.trans a,b⟩
  · intro many m
    obtain ⟨s,lo,e⟩ := many m
    have h := t.fixed_tip z (Nat.lt_succ_self s)
    have low := (t.grows z).monotone lo
    have high := t.grows z (Nat.lt_succ_self s)
    change (x m).length ≤ (x s).length at low
    change (x s).length < (x (s+1)).length at high
    have live := List.length_pos_iff.mpr (t.node z s).single.1
    rw [e] at h
    exact ⟨s+1,by omega,(x s).length-1,by omega,by omega,Nat.succ.inj h⟩

end Googology.Y.One.Spine
