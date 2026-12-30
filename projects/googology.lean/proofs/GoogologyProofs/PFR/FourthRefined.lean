module
public import GoogologyProofs.PFR.BigReduced

@[expose] public section

namespace Googology.PFR

/-! ## Two possible residues for the last exponent and the exact inverse -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem originalOffsets {m w : ℕ} (ho : OriginalFive m w) (hf : EndFilter (m*257)) :
    2^w%81 = 52 ∨ 2^w%81 = 7 := by
  obtain ⟨a,k,rfl,ha,hk,hke,he⟩ := ho
  by_cases h : k = 2
  · subst k
    have h8 : 8 ∣ 2^a := pow_dvd_pow 2 (by omega : 3 ≤ a)
    have h17 : ¬ 17 ∣ 2^a := fun hd => (by decide : ¬ 17 ∣ 2)
      ((by decide : Nat.Prime 17).dvd_of_dvd_pow hd)
    have ht := reduceTwoPeriod (by decide : 1 < 27) (by decide : 2^18%27 = 1) a
    have h3 : ¬ 3 ∣ 2^a := fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hn : 2^a%27 = 2 := by
      rcases hf with h|h|h|h|h
      · omega
      · omega
      · omega
      · have := (by decide : 9 ∣ 9^3).trans h;omega
      · have := (by decide : 17 ∣ 17^3).trans h;omega
    have h1 : ∀ i : Fin 18, 2^i.val%27 = 2 → i.val = 1 := by decide +kernel
    have hr : a%18 = 1 := h1 ⟨_,Nat.mod_lt _ (by decide)⟩ (ht.symm.trans hn)
    left;omega
  · have hd : 81 ∣ 2*(a+6)*3^k := dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 4 ≤ k)) _
    right;omega

theorem bigOffsets {m w s : ℕ} (hr : OriginalFive m w ∨ GeneratedFive m w)
    (hf : EndFilter (m*257)) (hs : w+4 = 2^s) :
    (w%54 = 10 ∧ s%18 = 17) ∨ (w%54 = 16 ∧ s%18 = 7) := by
  have hw : 2^w%81 = 52 ∨ 2^w%81 = 7 := by
    rcases hr with ho|⟨_,k,z,_,_,_,_,hp,hk,_,_,he,_⟩
    · exact originalOffsets ho hf
    · have hd : 81 ∣ (z+6)*3^k := dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 4 ≤ k)) _
      right;omega
  rw [reduceTwoPeriod (by decide : 1 < 81) (by decide : 2^54%81 = 1)] at hw
  have hw' : ∀ i : Fin 54, (2^i.val%81 = 52 ∨ 2^i.val%81 = 7) →
      i.val = 10 ∨ i.val = 16 := by decide +kernel
  have hx : w%54 = 10 ∨ w%54 = 16 := hw' ⟨_,Nat.mod_lt _ (by decide)⟩ hw
  have hu := reduceTwoPeriod (by decide : 1 < 27) (by decide : 2^18%27 = 1) s
  have hy : ∀ i : Fin 18, (2^i.val%27 = 14 → i.val = 17) ∧
      (2^i.val%27 = 20 → i.val = 7) := by decide +kernel
  obtain ⟨hs1,hs2⟩ := hy ⟨_,Nat.mod_lt s (by decide)⟩
  change 2^(s%18)%27 = 14 → s%18 = 17 at hs1
  change 2^(s%18)%27 = 20 → s%18 = 7 at hs2
  omega

def RefinedBig (n : ℕ) : Prop :=
  ∃ m w s : ℕ, 0 < m ∧ n = m*257 ∧ (∀ r : ℕ, r.Prime → r ∣ m → r < 257) ∧
    finish m 1+256 = 2^w ∧ w+4 = 2^s ∧ (OriginalFive m w ∨ GeneratedFive m w) ∧
    ((w%54 = 10 ∧ s%18 = 17) ∨ (w%54 = 16 ∧ s%18 = 7))

theorem fourthRefinedIff : BinaryValue (after 52969 3) ↔
    FiveCase (after 52969 1) ∨ RefinedBig (after 52969 1) := by
  constructor
  · intro h
    have hf := returnFilter (returnSupport h)
    rcases fourthOnly h with hfive|⟨m,w,hm,he,hl,hw,s,hs⟩
    · exact .inl hfive
    rw [he] at hf
    have hr := bigReduced hm hl hw ⟨s,hs⟩ hf
    exact .inr ⟨m,w,s,hm,he,hl,hw,hs,hr,bigOffsets hr hf hs⟩
  · intro h
    apply fourthBinaryIff.mpr
    rcases h with hfive|⟨m,w,s,hm,he,hl,hw,hs,_⟩
    · exact .inl hfive
    exact .inr ⟨m,w,hm,he,hl,hw,s,hs⟩

theorem fifthOffsets (h : BinaryValue (after 52969 3)) (hd : 257 ∣ after 52969 1) :
    after 52969 4%18 = 2 ∨ after 52969 4%18 = 10 := by
  rcases fourthRefinedIff.mp h with ⟨a,b,_,he,_⟩|⟨m,w,s,hm,he,hl,hw,hs,_,hr⟩
  · rw [he] at hd
    have hp : Nat.Prime 257 := by decide
    simp only [hp.dvd_mul] at hd
    rcases hd with (h|h)|h
    · exact False.elim ((by decide : ¬ 257 ∣ 2) (hp.dvd_of_dvd_pow h))
    · exact False.elim ((by decide : ¬ 257 ∣ 3) (hp.dvd_of_dvd_pow h))
    · exact False.elim ((by decide : ¬ 257 ∣ 5) h)
  · have h3 : after 52969 2 = 2^w*3^2 := by
      rw [afterNext 52969 1,bigTopAction hm he hl,hw,Nat.mul_comm,show 3^2 = 9 by decide]
    have h4 : after 52969 3 = 2^(s+2) := by
      rw [afterNext 52969 2,h3,pow_add,← hs]
      have := twoThreeAction w 2;omega
    have h5 : after 52969 4 = s+3 := by
      rw [afterNext 52969 3,h4,power Nat.prime_two,two];omega
    omega

end Googology.PFR
