module

public import GoogologyProofs.GrahamCube.Blocks

/-! Bound the four-step budget symbolically; never expand the large towers. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid

def tower : Nat → Nat
  | 0 => 1
  | h+1 => 2 ^ tower h

private theorem advance {k l h : Nat} (hk : k ≤ 3) (hl : 10 ≤ l) (e : 4*l < tower h) :
    10 ≤ step k l ∧ 4 * step k l < tower (h+1) := by
  unfold step width
  rw [← Nat.pow_add]
  have p : l < 2 ^ (k+l+(k+l)) := lt_of_le_of_lt (by omega : l ≤ k+l+(k+l)) (Nat.lt_two_pow_self)
  constructor
  · omega
  · rw [tower]
    have q : k+l+(k+l)+3 < tower h := by omega
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) q)
    rw [Nat.pow_add _ _ 3]; omega

theorem budget_lt {l : Nat} (small : 10 ≤ l) (big : 4*l < 65536) : budget l < tower 8 := by
  have e : 4*l < tower 4 := big
  obtain ⟨a,h⟩ := advance (k := 3) (by decide) small e
  obtain ⟨b,i⟩ := advance (k := 2) (by decide) a h
  obtain ⟨d,j⟩ := advance (k := 1) (by decide) b i
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (advance (k := 0) (by decide) d j).2

theorem eight_bound : budget (258+1800) < tower 8 := budget_lt (by decide) (by decide)

end GoogologyProofs.GrahamCube.Grid
