module
public import GoogologyProofs.PFR.TranslatedCenter

@[expose] public section

namespace Googology.PFR

/-! ## Bounding the additive constant along a short path by a common multiplier -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem shortSlot {n w g b : ℕ} (hs : RootSlot n w g b) {d : ℕ} (ht : ¬ Tall d n)
    (hw : 1 < w) : ∃ k l : ℕ, k+l = d ∧ ¬ Tall l w ∧
      ∀ X m : ℕ, 0 < X → X ≤ m → g ∣ X*(n+6) → b+6 ≤ 6*(m+1)^k := by
  induction hs with
  | root => exact ⟨0,d,by omega,ht,fun _ _ _ _ _ => by simp⟩
  | @descend w g b p c hs hp hc he ih =>
    have hw' : 1 < w := by
      rw [he];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hc)
    obtain ⟨k,l,hkl,hl,hb⟩ := ih hw'
    cases l with
    | zero => exact (hl hw').elim
    | succ l =>
      have ht' : ¬ Tall l (p-1) := fun h => hl ⟨p,hp,he ▸ dvd_mul_left p c,h⟩
      refine ⟨k+1,l,by omega,ht',?_⟩
      intro X m hx hxm hd
      have h0 := hb X m hx hxm ((dvd_mul_right g c).trans hd)
      have hn : n+6 = g*c*p+(b+6) := by
        rw [(slotIdentity hs).2,he,← Nat.mul_assoc,Nat.add_assoc]
      rw [hn,Nat.mul_add] at hd
      have hh : g*c ∣ X*(b+6) := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right (g*c) p) X)).mp hd
      have h1 := (Nat.le_of_dvd (Nat.mul_pos hx (Nat.succ_pos _)) hh).trans (Nat.mul_le_mul hxm h0)
      rw [pow_succ,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ m]
      omega

end Googology.PFR
