import GoogologyProofs.Y.One.EvenStep

noncomputable section
namespace Googology.Y.One.Even
open Prime Graft Triangle Ordinal Nest Ribbon

theorem triple (d) : group 0 d = block 0 (payload d) := by
  have e : group 0 d = (Stride.branch d).drop 2 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change group 0 d ++ up ((d+1)*3) (row 0) = _
      rw [ih,Stride.branch]
      have len : 2 ≤ (Stride.branch d).length := by rw [Nest.branch];simp
      rw [List.drop_append_of_le_length len]
      rfl
  rw [e,Nest.branch];rfl

theorem shifted_runs (n k : ℕ) : Runs k (body k (n+1)) (fun d => up k (group n d)) := by
  intro s p ctx hw d
  unfold body at hw ⊢
  rw [shifted,Nat.add_comm s k] at hw ⊢
  rw [shifted,Nat.add_comm s k]
  exact expanded n (k+s) p (by rw [Nat.zero_add];exact ctx) hw d

theorem level_limit (B : Base) (n k : ℕ) (b : ℕ → Ordinal.{0})
    (ih : ∀ d, level B k (up k (group n d)) (b d)) :
    level B k (body k (n+1)) (⨆ d, b d) := by
  have len : (body k (n+1)).length = n+3+1 := size _ _
  have big : 2 < (initial (body k (n+1))).value (n+3) := by
    rw [body_next,← size k n]
    simp [initial];omega
  exact closed B k (Even.rooted _ _) len big _ _ (shifted_runs n k) ih

theorem uniform (B : Base) (k : ℕ) : level B k (body k 1) ceiling := by
  apply level_limit B 0 k (fun d => arg (d+1))
  intro d
  rw [triple,up,← Ribbon.raised,Nat.zero_add]
  exact (realize d B).2 k

theorem carried (B : Base) : Holds B [1,3] ceiling := by
  refine ⟨?_,fun k => ?_⟩
  · intro i l;change i < 2 at l;rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  rw [weight_eq]
  have e : block k [1,3] = body k 1 := by
    rw [body,up,show row 1 = block 0 [1,3] from rfl,← Ribbon.raised,Nat.zero_add]
  rw [e];exact uniform B k

theorem envelope (f : ℕ → ℕ) (a : Acc program.Step top) :
    before a = ⨆ n, before ((cofinal f).mp a n) := by
  have le (n d) : (child n).val ≤ (piece n d).val := by
    induction d with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (rise _ _).le
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (run d)
    have h := lt_of_lt_of_le (growing d) (le (d+1) (f d))
    exact (Offset.rank_lt _ ((cofinal f).mp a d) h).trans_le
      (Ordinal.le_iSup (fun i => before ((cofinal f).mp a i)) d)
  · refine Ordinal.iSup_le fun d => (Offset.rank_lt _ a ?_).le
    exact lt_trans (One.sound ⟨_,piece_step (d+1) (f d)⟩) (One.sound ⟨_,run (d+2)⟩)

end Googology.Y.One.Even
