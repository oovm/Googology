import GoogologyProofs.Y.OneIndependent.Definition

/-!
P1 基本动力学：合法性保持、末项局部性、严格字典序下降、非空可展开。
这些定理取自自有 `Y/One` 树，并在独立命名空间重新导出。
-/

namespace GoogologyProofs.Y.OneIndependent

open Googology
open Googology.Sequence
open Googology.Y.One

theorem legal_preserved {w v : List ℕ} (h : Legal w) (step : raw.Step v w) : Legal v :=
  Googology.Y.One.preserves h step

theorem step_lt {w v : List ℕ} (h : Legal w) (step : raw.Step v w) : v < w :=
  Googology.Y.One.step_lt h step

/-- 末项局部性：每次展开至少保留原词去掉末项后的全部前缀。 -/
theorem unchanged_prefix {w v : List ℕ} (h : Legal w) (step : raw.Step v w) :
    w.dropLast <+: v :=
  Googology.Y.One.unchanged h step

theorem nonempty_step {w : List ℕ} (h : Legal w) (ne : w ≠ []) (d : ℕ) :
    ∃ v, raw.exec w d v :=
  Googology.Y.One.progress h ne d

theorem step_irrefl (w : LegalWord) : ¬ LegalStep w w := by
  intro h
  exact lt_irrefl w.val (step_lt w.property h)

theorem reach_legal {a b : List ℕ} (h : Legal b) (p : Reach a b) : Legal a :=
  Googology.Y.One.legal_reach h p

end GoogologyProofs.Y.OneIndependent