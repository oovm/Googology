import GoogologyProofs.Y.One.SpineLiftBefore

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s v z : Word} {l k j m t b : ℕ}

/-- Failure data for an actual visit with marker three. The index is
measured in the original trace. The comparison at equality uses the
short machine's current bound. -/
structure LiftPass (x : ℕ → Word) (i r : ℕ → ℕ) (p s : Word) (l k j : ℕ) : Prop where
  later : l < k
  index : j = p.length + i l % (s.length+1)
  plan : Profile (x k) 0 1 0
  used : j ≤ i k
  earlier : ∀ m, l < m → m < k → Profile (x m) 0 1 0 → i m ≤ j
  witness : ∃ h : ℕ, ∃ w : Word, ∃ y : ℕ, let u := copies (3 :: s) h
    w ++ [y] <+: s ∧ 3 < r l ∧ r l ≤ y ∧ i l % (s.length+1) = w.length+1 ∧
    x (l+1) = p ++ u ++ 3 :: (w ++ [r l]) ∧
    (∀ m, l < m → m < k → Replays x i r p u m) ∧ Fault x i r p u 3 k j 0 1 0 ∧
    digit (eraseAt p u (x k)) j + y ≤ digit (x k) j + (r l-1) ∧
    (j = i k → digit (eraseAt p u (x k)) j < r k) ∧
    ∀ m, l < m → m < k → Profile (x m) 0 1 0 → i m = j →
      r m ≤ digit (eraseAt p u (x m)) j

theorem Cut.lift_pass (c : Cut x i r) (hi : ∀ y ∈ s, 3 < y)
    (start : x l = p ++ (3 :: s) ++ [4]) (floor : AboveFrom x 3 (l+1)) :
    ∃ k j, LiftPass x i r p s l k j := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨h,w,y,sub,large,cap,idx,out,ins,old,ready,band⟩ :=
    c.replay_origin (by decide : 0 < 3) hi start floor
  have init : eraseAt p (copies (3 :: s) h) (x (l+1)) = p ++ 3 :: (w ++ [r l]) := by
    rw [out,eraseAt_eq]
  obtain ⟨k,lk,prev,_,j,q,d,row,fault⟩ :=
    c.trace.fault seed (by decide : 0 < 3) ins floor (by rwa [init]) (by rwa [init]) band
  obtain ⟨rfl,rfl,rfl⟩ := fault.three_plan
  obtain ⟨eq,gap⟩ := fault.lift_read c.trace seed lk floor sub large cap ins out
  have before (m) (lm : l < m) (mk : m < k) (hit : Profile (x m) 0 1 0) :=
    c.trace.lift_before seed lm floor sub large cap out ins old band
      (fun a la am => prev a la (am.trans_lt mk)) (List.length_pos_iff.mp fault.left) hit
  obtain ⟨v,_,form,_,_,_,mis⟩ := fault.mismatch
  have used : j ≤ i k := mis.used.elim le_of_lt (fun e => e.1.le)
  refine ⟨k,j,lk,by rw [idx,eq],fault.longPlan,used,?_,h,w,y,sub,large,cap,idx,out,prev,
    fault,gap,?_,?_⟩
  · intro m lm mk hit
    rw [eq]
    exact (before m lm mk hit).1
  · intro e
    rw [form,eraseAt_eq,e]
    exact (mis.used.resolve_left (by omega)).2
  · intro m lm mk hit
    rw [eq]
    exact (before m lm mk hit).2

theorem LiftPass.ordered (early : LiftPass x i r p s l k j)
    (late : LiftPass x i r v z m b t) (lm : l < m) (jt : j < t) : k ≤ b := by
  by_contra! lt
  exact (jt.trans_le late.used).not_ge (early.earlier b (lm.trans late.later) lt late.plan)

end Googology.Y.One.Spine
