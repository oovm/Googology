module
public import GoogologyProofs.PFR.TerminalAffine

@[expose] public section

namespace Googology.PFR

/-! ## Arithmetic information that survives the original linear suffix -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem tailPreserves {a d b : ℕ} (ht : TailMap b a d) (c : ℕ) :
    finish b c ≡ c [MOD tailModulus] := by
  have hd : tailModulus ∣ d := (pow_dvd_pow 2 (by decide : 20 ≤ 1048576)).trans ht.2.2.1
  have h0 : d ≡ 0 [MOD tailModulus] := Nat.modEq_zero_iff_dvd.mpr hd
  rw [ht.2.2.2]
  simpa only [Nat.one_mul,Nat.add_zero] using (ht.1.mul_right c).add h0

theorem signalThree {k z : ℕ} (hk : 20 ≤ k) :
    (finish 3)^[k] z + 4 ≡ 0 [MOD tailModulus] := by
  rw [three]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 2 hk) _)

/-- Detect the end of a long block in the actual output after the tail map. -/
theorem shiftedSignal {b a d q e k z : ℕ} (ht : TailMap b a d)
    (hq : q.Prime) (he : q-1 = 2^e) :
    e*finish b ((finish q)^[k] z)+a*((e+1)*2^e) =
      e*d+a*(e+1)^k*(e*z+(e+1)*2^e) := by
  rw [ht.2.2.2,Nat.mul_assoc a ((e+1)^k),← affineBlock hq he];ring

/-- All quantities belong to one cut, without permuting the factors. -/
def TerminalData (x b p q e k z a d : ℕ) : Prop :=
  0 < x ∧ 0 < b ∧ rest = x*b ∧ LinearTail b ∧
  p.Prime ∧ p ∣ x ∧ Tall 1 (p-1) ∧ (∀ r : ℕ, r.Prime → r ∣ x → r ≤ p) ∧
  (∀ r : ℕ, r.Prime → r ∣ b → p ≤ r) ∧
  q.Prime ∧ 2 < q ∧ q < p ∧ q-1 = 2^e ∧ 2^528 < k ∧ k ≤ z ∧
  finish x 130 = (finish q)^[k] z ∧ TailMap b a d ∧
  after 52969 1 = finish b (finish x 130) ∧
  (graham 2 < after 52969 1 ↔ graham 2 < finish x 130)

theorem terminalExists : ∃ x b p q e k z a d : ℕ, TerminalData x b p q e k z a d := by
  obtain ⟨x,b,p,hx,hb,he,hs,hp,hd,hu,hl,hr,⟨q,e,k,z,hq,h1,h2,h3,h4,h5,h6⟩,hy,hf⟩ := secondBlock
  obtain ⟨a,d,ht⟩ := affineTail hb (by rw [he];exact dvd_mul_left _ _) hs
  exact ⟨x,b,p,q,e,k,z,a,d,hx,hb,he,hs,hp,hd,hu,hl,hr,hq,h1,h2,h3,h4,h5,h6,ht,hy,hf⟩

theorem terminalEquation {x b p q e k z a d : ℕ} (h : TerminalData x b p q e k z a d) :
    (∃ j : ℕ, e = 2^j ∧ (j ≤ 4 ∨ 20 ≤ j)) ∧
    e*after 52969 1+a*((e+1)*2^e) = e*d+a*(e+1)^k*(e*z+(e+1)*2^e) ∧
    after 52969 1 ≡ (finish q)^[k] z [MOD tailModulus] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hq,hl,_,he,_,_,hy,ht,hr,_⟩ := h
  rw [hr,hy]
  exact ⟨blockIndex hq hl he,shiftedSignal ht hq he,tailPreserves ht _⟩

theorem terminalThree {x b p e k z a d : ℕ} (h : TerminalData x b p 3 e k z a d) :
    tailModulus ∣ after 52969 1 + 4 := by
  have hs := (terminalEquation h).2.2.add_right 4
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hk,_⟩ := h
  have hl := (by decide : 20 ≤ 2^528).trans hk.le
  exact Nat.modEq_zero_iff_dvd.mp (hs.trans (signalThree hl))

end Googology.PFR
