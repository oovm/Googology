import GoogologyProofs.Y.One.SpineDistantFault

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m : ℕ}

/-- 单一的原生方案（包括其深度和终止行）必须在那些复制
不是平凡的回归处读取任意远。 -/
def LongReturns (x : ℕ → Word) (i : ℕ → ℕ) (a m : ℕ) : Prop :=
  ∃ q < (x m).dropLast.length, ∃ d row, Budget (x m) q a d row ∧
    ∀ b, ∃ k > b, b < i k ∧ a+1 < tip (x k) ∧ ¬Plain (x k) ∧ Profile (x k) q d row

theorem Cut.long_returns (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) : LongReturns x i a m := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨q,hq,d,_,row,_,rep⟩ := c.fixed_fault pos f many
  have far (b : ℕ) : ∃ k > b, b < i k ∧ Profile (x k) q d row := by
    obtain ⟨t,bt,l,k,j,_,tl,lk,tj,u,s,_,_,_,fault⟩ := rep b
    obtain ⟨_,_,_,plan,_,ji⟩ := fault.bounds
    exact ⟨k,by omega,by omega,plan⟩
  have ret : Returns x q := by
    intro b
    obtain ⟨k,gt,_,plan⟩ := far b
    exact ⟨k,gt.le,plan.hit (legal (c.critical k).std)⟩
  obtain ⟨w,_,late⟩ := c.late_budget f many
  obtain ⟨k,gt,_,plan⟩ := far w
  have budget := late k gt q ret d row plan
  obtain ⟨l,_,plain⟩ := c.minimal_plain pos f many
  refine ⟨q,hq,d,row,budget,fun b => ?_⟩
  obtain ⟨v,lt,big,prof⟩ := far (max (max m l) b)
  have mv : m ≤ v := by omega
  have top := (f v mv).1
  have same := c.trace.column z mv (by rwa [← List.length_dropLast] : q < (x m).length-1)
  have no : ¬Plain (x v) := by
    intro pl
    have eq := pl.root_value (c.critical v).toNode (prof.hit (legal (c.critical v).std))
    have := budget.2.1
    omega
  have ne : tip (x v) ≠ a+1 := fun eq => no (plain v (by omega) eq)
  exact ⟨v,by omega,by omega,by omega,no,prof⟩

/-- 每个固定方案可以有自己的阈值和读取界。
只需对它在该阈值之后的非平凡使用加以界定。 -/
theorem Cut.plan_bounds_drift (c : Cut x i r)
    (bound : ∀ q d row, ∃ b l, ∀ k ≥ l, ¬Plain (x k) → Profile (x k) q d row → i k ≤ b) :
    Drift x := by
  rcases c.drift_or_floor with drift|⟨_,_,a,m,_,_,ab,f,many,_⟩
  · exact drift
  obtain ⟨q,_,d,row,_,long⟩ := c.long_returns (by omega : 0 < a) f many
  obtain ⟨b,l,small⟩ := bound q d row
  obtain ⟨k,lt,big,_,no,plan⟩ := long (max b l)
  have := small k (by omega) no plan
  omega

theorem Cut.bounded_reads_drift (c : Cut x i r)
    (bound : ∃ b l, ∀ k ≥ l, ¬Plain (x k) → i k ≤ b) : Drift x := by
  obtain ⟨b,l,small⟩ := bound
  exact c.plan_bounds_drift fun _ _ _ => ⟨b,l,fun k le no _ => small k le no⟩

def WindowCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  TailCandidate x i r ∧
    ∀ a m, 0 < a → AboveFrom x a m → Often (Settles x a) → LongReturns x i a m

theorem Cut.window_candidate (c : Cut x i r) : WindowCandidate x i r :=
  ⟨c.tail_candidate,fun _ _ => c.long_returns⟩

theorem window_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ WindowCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => tail_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.window_candidate⟩

theorem window_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ WindowCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => tail_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.window_candidate⟩

end Googology.Y.One.Spine
