import GoogologyProofs.Y.One.Double

namespace Googology.Y.One.Return

def branch (d : ℕ) := [1,3] ++ (List.range (d+1)).map fun i => 2^(i+1)

theorem instruction_eq (d) : instruction [1,3,2,5] d = some (branch d) :=
  Double.instruction_eq (w := [1,3]) (by simp [Sequence.Legal]) d

end Googology.Y.One.Return
