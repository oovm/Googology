import Googology.Framework

namespace Countdown
open Googology

def machine : VM Nat Unit where
  exec s _ t := s = t + 1

theorem sound : machine.Sound (· < ·) := by
  rintro t s ⟨_, e⟩
  change s = t + 1 at e
  exact e.symm ▸ Nat.lt_succ_self t

theorem terminates : machine.Terminates :=
  machine.terminates_of_rank Nat.lt_wfRel.wf id (fun {_ i _} h => sound ⟨i, h⟩)

theorem covers : machine.Covers (· < ·) := by
  intro a b lt
  cases b with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n =>
    exact ⟨n, ⟨(), rfl⟩, by omega⟩

theorem paths : machine.Steps = (· < ·) :=
  (machine.covers_iff_paths (· < ·) terminates sound Nat.lt_trans).mp covers

end Countdown
