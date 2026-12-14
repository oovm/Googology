import GoogologyProofs.Framework

-- 小例子已在核心包中检查过。这里我们使用
-- 泛型接口，使该证明对每个实现都成立。
open Googology Ordinal

example {I : Type} (M : VM Nat I) (wf : M.Terminates)
    (sound : M.Sound (· < ·)) (covers : M.Covers (· < ·)) (n : Nat) :
    M.ordinalRank wf n = typein (α := Nat) LT.lt n :=
  (M.covers_iff_rank wf LT.lt sound).mp covers n
