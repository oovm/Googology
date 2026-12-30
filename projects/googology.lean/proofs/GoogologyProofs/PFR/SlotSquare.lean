module
public import GoogologyProofs.PFR.SlotSlope

@[expose] public section

namespace Googology.PFR

/-! ## A square bound for every actual ternary predecessor order -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotTwelve {n w g b : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n) (hw : 2 < w) :
    12 ∣ g ∧ 12 ∣ b ∧ b+6 < 2*g ∨ b = 0 := by
  rcases slotSlope h hn hw with h0 | ⟨hg,hb⟩
  · exact Or.inr h0
  have hv := hn
  rw [(slotIdentity h).2] at hv
  exact Or.inl ⟨hg,(Nat.dvd_add_right (dvd_mul_of_dvd_left hg w)).mp hv,hb⟩

theorem slotScale {n w g b k : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n) (hw : 2 < w)
    (hb : 0 < b) (hk : 3^k ∣ n+6) (hd : 3^k ∣ g*w) : 3^k < g := by
  obtain ⟨_,h12,hs⟩ := (slotTwelve h hn hw).resolve_right hb.ne'
  rw [(slotIdentity h).2,Nat.add_assoc] at hk
  have h3 := (Nat.dvd_add_right hd).mp hk
  have h6 := ((show Nat.Coprime 2 3 by decide).pow_right k).mul_dvd_of_dvd_of_dvd
    (show 2 ∣ b+6 by omega) h3
  have := Nat.le_of_dvd (Nat.succ_pos _) h6
  omega

theorem slotSquare {n w g b u : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n) (hw : 2 < w)
    (hb : 0 < b) (he : n+6 = 3^u*(2*u+6)) (hm : 2*u+6 ≤ 3^u) :
    let e := w.factorization 3
    e < u ∧ 6*3^(2*e) < n := by
  let e := w.factorization 3
  obtain ⟨h12,_,_⟩ := (slotTwelve h hn hw).resolve_right hb.ne'
  have h3 : 3 ∣ g := (by decide : 3 ∣ 12).trans h12
  have h2 := slotParity h hn (by omega)
  have hw3 : 3^e ∣ w := Nat.ordProj_dvd _ _
  have hn3 : 3^u ∣ n+6 := he.symm ▸ dvd_mul_right _ _
  have hh := (slotIdentity h).2
  have hl : e < u := by
    by_contra! hu
    have hd := Nat.pow_dvd_of_le_of_pow_dvd hu hw3
    have h1 := slotScale h hn hw hb hn3 (dvd_mul_of_dvd_right hd g)
    have h2' := Nat.mul_le_mul h1.le (Nat.le_of_dvd (by omega) hd)
    have h3' := Nat.mul_le_mul_left (3^u) hm
    omega
  have hd : 3^(e+1) ∣ g*w := by rw [pow_succ,Nat.mul_comm];exact Nat.mul_dvd_mul h3 hw3
  have h1 := slotScale h hn hw hb (Nat.pow_dvd_of_le_of_pow_dvd hl hn3) hd
  have hw6 := ((show Nat.Coprime 2 3 by decide).pow_right e).mul_dvd_of_dvd_of_dvd h2 hw3
  have h5 := Nat.mul_le_mul h1.le (Nat.le_of_dvd (by omega) hw6)
  refine ⟨hl,?_⟩
  change 6*3^(2*e) < n
  rw [Nat.two_mul,pow_add,show 6*(3^e*3^e) = 3^(e+1)*(2*3^e) by rw [pow_succ,show (6 : ℕ) = 3*2 by decide];ac_rfl]
  exact h5.trans_lt (by omega)

end Googology.PFR
