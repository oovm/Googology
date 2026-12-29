module
public import GoogologyProofs.PFR.NoSmallReturn

@[expose] public section

namespace Googology.PFR

/-! ## Exact inverse test for a power of two in round four -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- The last original prime is five. The exponent of three in the input is unrestricted. -/
def FiveCase (n : ℕ) : Prop :=
  ∃ a b w : ℕ, n = 2^a*3^b*5 ∧
    (((a+5)*2^b = 2^w ∧ BinaryValue (w+3)) ∨
      ((a+5)*2^b = 3*2^w ∧ BinaryValue (w+4)))

/-- The last original prime is 257, with only smaller primes before it. -/
def BigCase (n : ℕ) : Prop :=
  ∃ a w : ℕ, 0 < a ∧ n = a*257 ∧ (∀ r : ℕ, r.Prime → r ∣ a → r < 257) ∧
    finish a 1 + 256 = 2^w ∧ BinaryValue (w+4)

theorem strictTopAct {n a p : ℕ} (ha : 0 < a) (hp : p.Prime) (he : n = a*p)
    (hl : ∀ r : ℕ, r.Prime → r ∣ a → r < p) : finish n 1 = finish p (finish a 1) := by
  rw [he,joined ha hp.pos (q:=p) (fun r hr h => (hl r hr h).le)
    (fun _ hr hd => ((hp.dvd_iff_eq hr.ne_one).mp hd).le)]

theorem fiveTopAction (a b : ℕ) : finish (2^a*3^b*5) 1 = 3*((a+5)*2^b) := by
  have hl : ∀ r : ℕ, r.Prime → r ∣ 2^a*3^b → r < 5 := by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h|h
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow h)) (by decide)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 3) (hr.dvd_of_dvd_pow h)) (by decide)
  rw [strictTopAct (by positivity) Nat.prime_five rfl hl,(low _).2,twoThreeAction]

theorem bigTopAction {n a : ℕ} (ha : 0 < a) (he : n = a*257)
    (hl : ∀ r : ℕ, r.Prime → r ∣ a → r < 257) : finish n 1 = 9*(finish a 1+256) := by
  have hp : Nat.Prime 257 := by decide
  rw [strictTopAct ha hp he hl,fermatAction hp (by decide : 257-1 = 2^8)];rfl

theorem fourthOnly (h : BinaryValue (after 52969 3)) :
    FiveCase (after 52969 1) ∨ BigCase (after 52969 1) := by
  change BinaryValue (finish (after 52969 2) 1) at h
  obtain ⟨w,d,hy,hs⟩ := binarySource (afterPos 2) h
  have hf := hy
  change finish (after 52969 1) 1 = 2^w*d at hf
  rcases returnTop (by have := secondHuge;omega) hs hf with hl|⟨a,p,ha,hp,he,hl,hh⟩
  · exact False.elim (noSmallReturn hs hy hl)
  rcases hh with ⟨rfl,hd⟩|⟨rfl,rfl⟩
  · have hl' : ∀ r : ℕ, r.Prime → r ∣ a → r ≤ 3 := by
      intro r hr hrd;have := hl r hr hrd;have := hr.eq_two_or_odd;omega
    obtain ⟨v,b,hb⟩ := twoThreeShape ha hl'
    rw [hb] at he
    rw [he,fiveTopAction] at hf
    left;refine ⟨v,b,w,he,?_⟩
    rcases hs with ⟨h1,_⟩|⟨h3,hb3⟩|⟨h9,hb9⟩
    · omega
    · rw [h3] at hf;exact .inl ⟨by omega,hb3⟩
    · rw [h9] at hf;exact .inr ⟨by omega,hb9⟩
  · right;rw [bigTopAction ha he hl] at hf
    refine ⟨a,w,ha,he,hl,by omega,?_⟩
    rcases hs with ⟨h1,_⟩|⟨h3,_⟩|⟨_,hb⟩ <;> omega

theorem fourthBinaryIff : BinaryValue (after 52969 3) ↔
    FiveCase (after 52969 1) ∨ BigCase (after 52969 1) := by
  refine ⟨fourthOnly,?_⟩
  change _ → BinaryValue (finish (finish (after 52969 1) 1) 1)
  rintro (⟨a,b,w,he,hs⟩|⟨a,w,ha,he,hl,hw,hb⟩)
  · rw [he,fiveTopAction]
    rcases hs with ⟨hw,hb⟩|⟨hw,hb⟩
    · rw [hw,Nat.mul_comm,binaryFeedback w 3 (by decide)];exact .inr (.inl ⟨rfl,hb⟩)
    · rw [hw,show 3*(3*2^w) = 2^w*9 by ring,binaryFeedback w 9 (by decide)];exact .inr (.inr ⟨rfl,hb⟩)
  · rw [bigTopAction ha he hl,hw,Nat.mul_comm,binaryFeedback w 9 (by decide)]
    exact .inr (.inr ⟨rfl,hb⟩)

end Googology.PFR
