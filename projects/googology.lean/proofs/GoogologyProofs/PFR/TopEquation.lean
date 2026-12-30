module
public import GoogologyProofs.PFR.FourthRefined
public import GoogologyProofs.PFR.PairedModels

@[expose] public section

namespace Googology.PFR

/-! ## The actual top-five case has only three possible terminal slopes -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def TopEquation (a b d u s : ℕ) : Prop :=
  2 ≤ s ∧ a+5 = d*2^u ∧ ((d = 1 ∧ b+u+3 = 2^s) ∨ (d = 3 ∧ b+u+4 = 2^s))

theorem topParameters {a b d w s c : ℕ} (hd : d = 1 ∨ d = 3) (hc : 3 ≤ c)
    (he : (a+5)*2^b = d*2^w) (hs : w+c = 2^s) :
    2 ≤ s ∧ ∃ u : ℕ, b+u = w ∧ a+5 = d*2^u := by
  have hh : 2 ≤ s := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 1);omega
  have hl : b ≤ w := by
    by_contra! h
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    have hm := Nat.mul_le_mul_right (2^b) (show 5 ≤ a+5 by omega)
    have := Nat.two_pow_pos w
    rcases hd with rfl|rfl <;> omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨hh,u,hu.symm,?_⟩
  rw [hu,Nat.add_comm b u,pow_add,← Nat.mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) he

theorem topEquationIff {n : ℕ} : FiveCase n ↔
    ∃ a b d u s : ℕ, n = 2^a*3^b*5 ∧ TopEquation a b d u s := by
  constructor
  · rintro ⟨a,b,w,hn,⟨he,s,hs⟩|⟨he,s,hs⟩⟩
    · obtain ⟨hl,u,hu,ha⟩ := topParameters (Or.inl rfl) (by decide : 3 ≤ 3)
        (show (a+5)*2^b = 1*2^w by omega) hs
      exact ⟨a,b,1,u,s,hn,hl,ha,.inl ⟨rfl,by omega⟩⟩
    · obtain ⟨hl,u,hu,ha⟩ := topParameters (Or.inr rfl) (by decide : 3 ≤ 4) he hs
      exact ⟨a,b,3,u,s,hn,hl,ha,.inr ⟨rfl,by omega⟩⟩
  · rintro ⟨a,b,d,u,s,hn,_,ha,hh⟩
    refine ⟨a,b,b+u,hn,?_⟩
    rw [ha,Nat.mul_assoc,← pow_add,Nat.add_comm u b]
    rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl ⟨Nat.one_mul _,s,h⟩
    · exact .inr ⟨rfl,s,h⟩

theorem topTerminal {a b d u s : ℕ} (he : TopEquation a b d u s)
    (hn : after 52969 1 = 2^a*3^b*5) :
    (b = 1 ∧ 3^6 ∣ 5*2^a+2) ∨ (b = 2 ∧ 3^6 ∣ 5*2^a+32) ∨ 25 ∣ 2^a*3^b+4 := by
  have hb := fourthBinaryIff.mpr (.inl (topEquationIff.mpr ⟨a,b,d,u,s,hn,he⟩))
  obtain ⟨q,e,k,z,hq,_,hq1,hk,_,hv,hf⟩ := supportedTerminal (returnSupport hb)
  have ht : (e+1)^8 ∣ e*(2^a*3^b*5)+(e+1)*2^e := by
    rw [← hn,hf,affineBlock hq hq1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 8 ≤ k)) _
  clear hb hn hf hk hq1 hq
  have h3 : ¬ 3 ∣ 2^a := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h2 : ¬ 2 ∣ 3^b := fun h => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · have ha : a = 2 := by
      rw [Nat.one_mul] at ht
      by_cases h : 3 ≤ a
      · have : 8 ∣ 2^a*3^b*5 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _) _
        omega
      · interval_cases a <;> omega
    obtain ⟨_,he,h⟩ := he
    have hr : 7 ∣ d*2^u := by rw [← he,ha]
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp hr with h'|h'
    · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    · exact False.elim ((by decide : ¬ 7 ∣ 2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h'))
  · have hu : 81 ∣ 3^b*(2^a*5)+6 := by rw [show 3^b*(2^a*5) = 2^a*3^b*5 by ring];omega
    have h := threeOrNine (by rw [Nat.prime_three.dvd_mul];omega : ¬ 3 ∣ 2^a*5) (Or.inl hu)
    rcases h.1 with rfl|rfl <;> omega
  · replace ht := (by decide : 125 ∣ 5^8).trans ht
    right;right;omega
  · replace ht := (by decide : 3^8 ∣ 9^8).trans ht
    have hu : 729 ∣ 3^b*(2^a*5)+288 := by rw [show 3^b*(2^a*5) = 2^a*3^b*5 by ring];omega
    have h := threeOrNine (by rw [Nat.prime_three.dvd_mul];omega : ¬ 3 ∣ 2^a*5) (Or.inr hu)
    rcases h.1 with rfl|rfl <;> omega
  · have hp : Nat.Prime 17 := by decide
    have h : 17 ∣ 2^a*3^b*5 := by replace ht := (by decide : 17 ∣ 17^8).trans ht;omega
    simp only [hp.dvd_mul] at h
    rcases h with (h|h)|h
    · exact False.elim ((by decide : ¬ 17 ∣ 2) (hp.dvd_of_dvd_pow h))
    · exact False.elim ((by decide : ¬ 17 ∣ 3) (hp.dvd_of_dvd_pow h))
    · omega

end Googology.PFR
