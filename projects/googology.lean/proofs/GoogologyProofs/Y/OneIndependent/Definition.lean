import Googology.Ordinal.Sequence
import GoogologyProofs.Y.One.Order

/-!
独立 1-Y 证明的冻结入口。

本文件只复用自有 `Googology.Y.One` 的定义；不导入 `OneY`、`ZeroY`、
`OneYTruth` 或依赖它们的探索模块。所有最终定理都在本命名空间陈述。
-/

namespace GoogologyProofs.Y.OneIndependent

open Googology
open Googology.Sequence
open Googology.Y.One

/-- 全部合法词：正项且为空或以 1 开头。 -/
abbrev LegalWord := Word

/-- 自有 1-Y 展开关系，只限制在合法词上。 -/
def LegalStep (v w : LegalWord) : Prop := raw.Step v.val w.val

/-- 反向方向与项目其余部分一致：`Reach a b` 表示 `b` 有限展开到 `a`。 -/
def Reach (a b : List ℕ) : Prop := Relation.ReflTransGen raw.Step a b

/-- 字典序严格关系（与项目既有 `WordLt` 的定义一致）。 -/
def Lex (a b : List ℕ) : Prop := a < b

def LexLe (a b : List ℕ) : Prop := a ≤ b

/-- 从 `x` 出发的有限展开闭包，包含 `x` 自身。 -/
def Desc (x : LegalWord) : Type :=
  { z : LegalWord // Reach z.val x.val }

/-- 固定起点后代集上的字典序。 -/
def DescLt {x : LegalWord} (a b : Desc x) : Prop := Lex a.val.val b.val.val

/-- 标准生成域上的字典序；`Term` 即 `raw.Generated entry`。 -/
def GeneratedLt (a b : Term) : Prop := WordLt a b

/-- 标准生成域的并集形式 `G = ⋃_{m≥2} D((1,m))`。 -/
def G (w : List ℕ) : Prop := ∃ m : ℕ, 2 ≤ m ∧ Reach w [1, m]

/-- 一条按任意指标逐步展开的序列；非空时必须真正前进一步。 -/
def Chain (c : ℕ → LegalWord) : Prop :=
  ∀ n, (c n).val = [] ∨ ∃ _ : ℕ, raw.Step (c (n + 1)).val (c n).val

/-- 严格全序的良序：良基且任意两元素可比较。 -/
structure StrictWellOrder {α : Type} (r : α → α → Prop) : Prop where
  wf : WellFounded r
  trichotomous : ∀ a b, r a b ∨ a = b ∨ r b a

/-- Y1：全部合法词上的实际展开关系良基。 -/
def Y1 : Prop := WellFounded LegalStep

/-- Y3：任意固定起点后代集的字典序严格良序。 -/
def Y3 : Prop := ∀ x : LegalWord, StrictWellOrder (DescLt (x := x))

/-- Y4：标准生成域按字典序严格良序。 -/
def Y4 : Prop := StrictWellOrder GeneratedLt

/-- N：全部合法词按字典序不是良序。 -/
def N : Prop := ¬ WellFounded (fun a b : LegalWord => Lex a.val b.val)

end GoogologyProofs.Y.OneIndependent