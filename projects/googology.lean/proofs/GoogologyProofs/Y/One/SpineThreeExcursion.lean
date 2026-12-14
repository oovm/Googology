import GoogologyProofs.Y.One.SpineClosedExcursion

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {k l m n h j : ℕ} {p u f w : Word}

/-- 整个旧块（包括结尾的三）都在第一个不同的列之前被读取。
它的两个新端点相等。 -/
theorem IntervalFault.closed_return
    (event : IntervalFault x i r time tail p u 3 m l h j 0 1 0)
    (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (pre : f ++ ((3 :: w) ++ [3]) <+: p) (pos : 0 < f.length) (le : p.length ≤ j)
    (high : ∀ y ∈ w, 3 < y) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, offset i time tail m ≤ z.length+1 ∧ t.length = w.length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ (∀ y ∈ t, b < y) ∧
      (z ++ b :: (t ++ [b])).length < offset i time tail l :=
  event.block_return cut chain pre pos le high

/-- 每个较早的尾部都在任意晚的位置给出一个具有相同宽度的稳定
游走，并返回到起始数字。 -/
theorem Cut.three_excursion (cut : Cut x i r) (chain : TailChain x 3 time tail) (k c : ℕ) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ t.length = (tail k).length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ ∀ y ∈ t, b < y :=
  cut.closed_excursion chain k c

/-- 任意长的闭游走与固定非平坦流的相继头部处的严格后缀
最小值不相容。 -/
theorem Cut.no_three_stream (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (g : Node w) (follows : FollowsStream p tail w) : False :=
  cut.no_fixed_stream chain g follows

theorem Cut.three_barrier (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (ctx : AtContext x time tail 3 k p) :
    ∃ u y m, Barrier (p ++ [3]) tail u y m :=
  cut.fixed_barrier chain ctx

/-- 初始的一与受支持的非初始锚点，现在对最近的递归标记
得到相同的结论。 -/
theorem Cut.nearest_barriers (cut : Cut x i r) {a : ℕ} (missing : Missing x a m)
    (lo : 2 ≤ a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  rcases lo.eq_or_lt with rfl|lt
  · obtain ⟨time,tail,late,chain,_⟩ := cut.floor_chain (Nat.succ_pos 2) missing.floor many
    exact ⟨time,tail,late,chain,fun _ _ ctx => cut.three_barrier chain ctx⟩
  exact cut.nearest_chain missing lt many

end Googology.Y.One.Spine
