import GoogologyProofs.Y.One.SpineReplayPass

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s f v : Word} {a l k j q m b t : ℕ}

structure FirstPass (x : ℕ → Word) (i r : ℕ → ℕ) (p s : Word) (a l k j q : ℕ) : Prop where
  later : l < k
  replay : ReplayAt x i r p s a l k j q
  passed : Passes x i r a l q j k
  before : ∀ m, l < m → m < k → ¬Passes x i r a l q j m

/-- The first failed replay is exactly the first crossing detectable
on the unmodified trace, including the case of a choice at equality. -/
theorem Cut.first_pass (c : Cut x i r) (anc : NearAnchor p a) (hi : ∀ y ∈ s, a < y)
    (start : x l = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (l+1)) :
    ∃ k j q, FirstPass x i r p s a l k j q := by
  obtain ⟨n,seed⟩ := c.seed
  have pos : 0 < a := by obtain ⟨_,_,_,e,_⟩ := anc;omega
  obtain ⟨h,w,y,sub,large,cap,idx,out,ins,old,ready,band⟩ := c.replay_origin pos hi start floor
  have init : eraseAt p (copies (a :: s) h) (x (l+1)) = p ++ a :: (w ++ [r l]) := by
    rw [out,eraseAt_eq]
  obtain ⟨k,lk,prev,_,j,q,d,row,fault⟩ :=
    c.trace.fault seed pos ins floor (by rwa [init]) (by rwa [init]) band
  obtain ⟨rfl,rfl,val,eq,low,high⟩ := fault.exact_read c.trace seed anc lk floor sub large cap out
  have replay : ReplayAt x i r p s a l k j q :=
    ⟨h,w,y,sub,large,cap,idx,out,prev,fault,val,eq,low,high⟩
  refine ⟨k,j,q,lk,replay,⟨fault.longPlan.hit (legal (c.critical k).std),
    replay.bounds.2.2.2.1⟩,?_⟩
  intro m lm mk
  rw [eq]
  exact c.trace.before_pass seed anc lm floor sub large cap out ins old band
    (fun z lz zm => prev z lz (zm.trans_lt mk)) fault.left

/-- Every earlier threshold has already been crossed by the time a
later, strictly larger one is first crossed at the same root. -/
theorem FirstPass.ordered (early : FirstPass x i r p s a l k j q)
    (late : FirstPass x i r f v a m b t q) (lm : l < m) (jt : j < t) : k ≤ b := by
  by_contra! lt
  have tb : t ≤ i b := late.replay.bounds.1.bounds.2.2.2.2.2
  exact early.before b (lm.trans late.later) lt ⟨late.passed.1,.inl (jt.trans_le tb)⟩

theorem FirstPass.same_step (early : FirstPass x i r p s a l k j q)
    (late : FirstPass x i r f v a m k t q) (jt : j < t) :
    j < i k ∧ r l + tip (x k) < digit (x k) j + a :=
  ⟨jt.trans_le late.replay.bounds.1.bounds.2.2.2.2.2,early.replay.bounds.2.2.2.2⟩

end Googology.Y.One.Spine
