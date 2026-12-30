import GoogologyProofs.Y.OneIndependent.Prefix

/-!
P5 的自有下降见证接口。

本文件只规定“一个真正可用的 1-Y 下降见证”应包含什么：标签类型、良基
标签序、有效标签谓词，以及每一步合法展开都能把有效标签严格降低。它不
宣称这样的见证已经构造；构造它（语义 Adequate/R 与有限反射）仍是 P5 的
核心义务，且不得通过导入外部 1-Y 证明树获得。
-/

namespace GoogologyProofs.Y.OneIndependent.Witness

open GoogologyProofs.Y.OneIndependent

/-- 一个可用于证明 `Y1` 的下降见证：任意合法词有有效标签，且每次前行
都能找到一个严格更小的有效标签。 -/
structure OwnWitness where
  Label : Type
  lt : Label → Label → Prop
  valid : LegalWord → Label → Prop
  wellFounded : WellFounded lt
  total : ∀ w : LegalWord, ∃ a : Label, valid w a
  lower : ∀ {v w : LegalWord} {a : Label},
    valid w a → LegalStep v w → ∃ b : Label, lt b a ∧ valid v b

end GoogologyProofs.Y.OneIndependent.Witness