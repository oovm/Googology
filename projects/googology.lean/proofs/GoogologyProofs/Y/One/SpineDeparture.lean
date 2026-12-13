import GoogologyProofs.Y.One.SpineForceNext

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c d e k l h : ℕ} {p q s u f v : Word}

/-- A legal raise just after a settled segment is either the actual
next state or the alternative ending exactly at the next record. -/
theorem Consecutive.next_or_change (pair : Consecutive i time tail k l)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a (k+1) p) (new : AtContext x time tail a (l+1) q)
    (st : StablePrefix tail (v ++ [e])) (limit : v.length < offset i time tail l)
    (hi : h < time (k+1)) (start : (x h).dropLast.length < (p ++ a :: v).length)
    (part : p ++ a :: v <+: (x (h+1)).dropLast)
    (std : Standard (p ++ (a :: v) ++ [e+1])) :
    (v.length+1 < offset i time tail l ∧ x (h+1) = p ++ (a :: v) ++ [e+1]) ∨
    (v.length+1 = offset i time tail l ∧ r (time l) = e+1 ∧
      Ready (p ++ (a :: v) ++ [e+1]) ∧ x (time l+1) = q ++ (a :: v) ++ [e+1] ∧
      ∃ j, (j < i h ∨ (j = i h ∧ e+1 < r h)) ∧
        machine.exec (x h) (j,e+1) (p ++ (a :: v) ++ [e+1])) := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big;omega
  rcases (show v.length+1 ≤ offset i time tail l from limit).eq_or_lt with eq|lt
  · obtain ⟨digit,ready,form⟩ := pair.at_change cut chain old new st eq
    have ge := chain.stable_high st e (by simp)
    obtain ⟨m,j,hm,mh,smaller,op⟩ :=
      cut.branch_to (Nat.le_succ h) start part (by omega) ready
    have id : m = h := by omega
    subst m
    exact .inr ⟨eq,digit,ready,form,j,smaller,op⟩
  left
  refine ⟨lt,cut.trace.force_next seed hi start part ?_ std⟩
  have here := chain.touch_prefix cut.trace seed (Nat.zero_lt_of_lt lo) st
    (k := k) (fun m km => by
      rw [List.length_append,List.length_singleton];exact lt.trans_le (pair.minimum m km))
  rw [show x (time (k+1)) = _ from old,List.dropLast_concat]
  obtain ⟨z,eq⟩ := here
  exact ⟨z,by simp [← eq]⟩

/-- At the first lower digit e after a copied marker, the same instruction
that wrote the marker can select e+1. Only an exact coincidence with the
next permanent replacement can prevent that choice on the actual run. -/
theorem Consecutive.departure (pair : Consecutive i time tail k l)
    (cut : Cut x i r) (chain : TailChain x a time tail) (floor : StableFloor tail b c)
    (old : AtContext x time tail a (k+1) p) (new : AtContext x time tail a (l+1) q)
    (high : ∀ y ∈ s, b < y) (pre : u ++ [d] <+: s) (drop : e < d)
    (st : StablePrefix tail (f ++ (b :: s) ++ (b :: u) ++ [e]))
    (late : c < offset i time tail k)
    (lo : offset i time tail k ≤ (f ++ b :: s).length+1)
    (hi : (f ++ b :: s).length+1 < offset i time tail l) :
    let v := f ++ (b :: s) ++ (b :: u)
    ∃ h, time k < h ∧ h < time (k+1) ∧
      (x h).dropLast <+: p ++ (a :: (f ++ b :: s)) ∧
      p ++ a :: v <+: (x (h+1)).dropLast ∧
      ((v.length+1 < offset i time tail l ∧ x (h+1) = p ++ (a :: v) ++ [e+1]) ∨
       (v.length+1 = offset i time tail l ∧ r (time l) = e+1 ∧
        Ready (p ++ (a :: v) ++ [e+1]) ∧ x (time l+1) = q ++ (a :: v) ++ [e+1] ∧
        ∃ j, (j < i h ∨ (j = i h ∧ e+1 < r h)) ∧
          machine.exec (x h) (j,e+1) (p ++ (a :: v) ++ [e+1]))) := by
  intro v
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big;omega
  have same := ((show u <+: u ++ [d] from ⟨_,rfl⟩).trans pre).trans
    (show s <+: s ++ [b] from ⟨_,rfl⟩)
  obtain ⟨⟨h,kh,hk,start,part,full⟩,far⟩ :=
    chain.copy_run cut.trace seed pos floor (st.sub ⟨[e],rfl⟩) high same late lo
      (fun m km => hi.trans_le (pair.minimum m km)) old
  have short : (x h).dropLast.length < (p ++ a :: v).length := by
    have := start.length_le
    simp only [v,List.length_append,List.length_cons,List.length_nil] at this ⊢
    omega
  have readPart : p ++ a :: v <+: (x (h+1)).dropLast := by simpa [v] using part
  refine ⟨h,kh,hk,by simpa using start,readPart,
    pair.next_or_change cut chain old new st (far l pair.later) hk short readPart ?_⟩
  obtain ⟨z,eq⟩ := pre
  apply Fan.lower_to _ (Nat.succ_pos e) drop
  exact prefix_standard full ⟨z ++ [b],by simp [v,← eq]⟩

end Googology.Y.One.Spine
