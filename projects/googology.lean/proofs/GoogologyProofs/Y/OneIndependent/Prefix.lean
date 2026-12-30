import GoogologyProofs.Y.OneIndependent.Dynamics

/-!
P2 前缀结构与下闭包。

保留自有 `Y/One` 已证明的屏障、同源分支可比和种子覆盖，并在新命名空间中
推出任意固定起点后代集的向下闭包恒等式与“字典序 = 非空展开路径”。
-/

namespace GoogologyProofs.Y.OneIndependent

open Googology
open Googology.Sequence
open Googology.Y.One

private theorem reflTransGen_eq_or_transGen {r : List ℕ → List ℕ → Prop} {a b : List ℕ}
    (p : Relation.ReflTransGen r a b) : a = b ∨ Relation.TransGen r a b := by
  induction p with
  | refl => exact .inl rfl
  | tail p e ih =>
    rcases ih with eq | h
    · subst eq
      exact .inr (.single e)
    · exact .inr (.tail h e)

/-- 任意有限展开路径都落在字典序下方。 -/
theorem reach_le {a b : List ℕ} (hb : Legal b) (p : Reach a b) : a ≤ b := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head x y e path ih =>
    have hy : Legal y := reach_legal hb path
    exact le_trans (step_lt hy e).le ih

private theorem prefix_append_lt (p : List ℕ) (a : ℕ) (t : List ℕ) :
    p < p ++ a :: t := by
  induction p with
  | nil => exact .nil
  | cons b p ih =>
    exact .cons ih

/-- 前缀屏障：有限展开若从某个前缀上方越过，只能先经过该前缀。 -/
theorem barrier {p x z : List ℕ} (hx : Legal x) (pre : p <+: x)
    (path : Reach z x) (le : z ≤ p) : Reach z p := by
  rcases Googology.Y.One.barrier hx pre path with reached | pre_zp
  · exact reached
  · rcases pre_zp with ⟨t, rfl⟩
    cases t with
    | nil =>
      rw [List.append_nil]
      exact .refl
    | cons a t =>
      exact (not_le_of_gt (prefix_append_lt p a t) le).elim

/-- 同一原词的任意两个展开结果在前缀关系下可比。 -/
theorem compare_from {s a b : List ℕ} (h : Legal s) (p : Reach a s) (q : Reach b s) :
    Reach a b ∨ Reach b a :=
  Googology.Y.One.compare_from h p q

/-- 种子 `(1,j+2)` 能有限展开到 `(1,i+2)`（`i ≤ j`）。 -/
theorem seed_run {i j : ℕ} (le : i ≤ j) : Reach [1, i + 2] [1, j + 2] :=
  Googology.Y.One.seed_run le

theorem generated_iff {w : List ℕ} : Standard w ↔ ∃ n : ℕ, Reach w [1, n + 2] :=
  Googology.Y.One.generated_iff

/-- 标准生成域的标准并集表述与 `Standard` 一致。 -/
theorem G_iff_standard {w : List ℕ} : G w ↔ Standard w := by
  rw [generated_iff]
  constructor
  · rintro ⟨m, hm, p⟩
    refine ⟨m - 2, ?_⟩
    have h : m = m - 2 + 2 := by omega
    rwa [← h]
  · rintro ⟨n, p⟩
    exact ⟨n + 2, by omega, p⟩

/-- 固定起点后代集的下闭包恒等式（逐点形式）。 -/
theorem desc_downward {x y z : LegalWord} (step : LegalStep y x) :
    Reach z.val y.val ↔ Reach z.val x.val ∧ z.val ≤ y.val := by
  constructor
  · intro p
    exact ⟨p.tail step, reach_le y.property p⟩
  · rintro ⟨p, le⟩
    rcases compare_from x.property p (.single step) with q | q
    · exact q
    · have hyz : y.val ≤ z.val := reach_le z.property q
      have eq : y.val = z.val := le_antisymm hyz le
      rw [eq]
      exact .refl

/-- 非空展开路径严格降低字典序。 -/
theorem transGen_lt {a b : List ℕ} (hb : Legal b)
    (h : Relation.TransGen raw.Step a b) : a < b := by
  induction h using Relation.TransGen.head_induction_on with
  | @single a e => exact step_lt hb e
  | @head a c e rest ih =>
    have hc : Legal c := reach_legal hb rest.to_reflTransGen
    exact lt_trans (step_lt hc e) ih

/-- 在后代集内，严格字典序恰好等于非空展开路径。 -/
theorem desc_lt_iff_transGen {x : LegalWord} {a b : Desc x} :
    Lex a.val.val b.val.val ↔ Relation.TransGen raw.Step a.val.val b.val.val := by
  constructor
  · intro lt
    rcases compare_from x.property a.property b.property with h | h
    · rcases reflTransGen_eq_or_transGen h with eq | htr
      · exact (ne_of_lt lt eq).elim
      · exact htr
    · exact (not_le_of_gt lt (reach_le a.val.property h)).elim
  · exact transGen_lt b.val.property

/-- 若 `y ∈ D(x)` 且 `z ∈ D(x)`、`z ≤ y`，则 `z ∈ D(y)`；等价地
`D(y) = D(x) ∩ (-∞, y]`。 -/
theorem desc_member_of_le {x y z : LegalWord} (hy : Reach y.val x.val)
    (hz : Reach z.val x.val) (le : z.val ≤ y.val) : Reach z.val y.val := by
  rcases compare_from x.property hz hy with h | h
  · exact h
  · have hyz : y.val ≤ z.val := reach_le z.property h
    have eq : y.val = z.val := le_antisymm hyz le
    rw [eq]
    exact .refl

end GoogologyProofs.Y.OneIndependent