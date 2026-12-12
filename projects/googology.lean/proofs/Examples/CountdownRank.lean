import GoogologyProofs.Framework

-- The small example is checked in the core package. Here we use the
-- generic interface so this proof works for every implementation.
open Googology Ordinal

example {I : Type} (M : VM Nat I) (wf : M.Terminates)
    (sound : M.Sound (· < ·)) (covers : M.Covers (· < ·)) (n : Nat) :
    M.ordinalRank wf n = typein (α := Nat) LT.lt n :=
  (M.covers_iff_rank wf LT.lt sound).mp covers n
