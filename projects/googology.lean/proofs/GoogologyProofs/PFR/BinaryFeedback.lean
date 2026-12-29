module
public import GoogologyProofs.PFR.ThirdOddPart

@[expose] public section

namespace Googology.PFR

/-! ## Exact classification of the feedback inputs that produce a power of two -/

def BinaryValue (n : ℕ) : Prop := ∃ k : ℕ, n = 2^k

theorem binaryDouble (n : ℕ) : BinaryValue (2*n) ↔ BinaryValue n := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => rw [pow_zero] at h;omega
    | succ k => rw [pow_succ'] at h;exact ⟨k,by omega⟩
  · rintro ⟨k,h⟩;exact ⟨k+1,by rw [h,pow_succ']⟩

theorem binaryForbidden {n : ℕ} (hn : HasOdd 3 n) : ¬ BinaryValue n := by
  rintro ⟨k,h⟩
  obtain ⟨d,hd,ho,hm⟩ := hn
  rw [h] at hm
  have hu := oddDivisorCancel (v:=k) (d:=1) ho (by simpa using hm)
  have := Nat.dvd_one.mp hu;omega

theorem binaryPrefix (v d c : ℕ) (hd : 0 < d) :
    finish (2^v*d) c = finish d (c+v) := by
  rw [joined (Nat.two_pow_pos _) hd (q:=2)
    (fun _ hp h => Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h))
    (fun _ hp _ => hp.two_le),power Nat.prime_two,two]

theorem binaryFeedback (v d : ℕ) (ho : d%2 = 1) :
    BinaryValue (finish (2^v*d) 1) ↔
      (d = 1 ∧ BinaryValue (v+1)) ∨ (d = 3 ∧ BinaryValue (v+3)) ∨
      (d = 9 ∧ BinaryValue (v+4)) := by
  rw [binaryPrefix _ _ _ (by omega),Nat.add_comm 1]
  by_cases h1 : d = 1
  · subst d;rw [finish.eq_1 1,dite_eq_right (by decide)];simp
  by_cases h3 : d = 3
  · subst d;rw [(low _).1,binaryDouble];simp
  by_cases h9 : d = 9
  · subst d
    have he : finish 9 (v+1) = 2*(2*(v+4)) := by
      rw [show 9 = 3^2 by rfl,power Nat.prime_three]
      have := three 2 (v+1);omega
    rw [he,binaryDouble,binaryDouble];simp
  have hn := binaryForbidden (oddPartSurvives (by omega) ho h9 (v+1))
  simp [h1,h3,h9,hn]

theorem fourthDecomposition : ∃ v d : ℕ, 3 ≤ d ∧ d%2 = 1 ∧
    after 52969 2 = 2^v*d ∧ after 52969 3 = finish d (v+1) := by
  obtain ⟨v,d,h,he⟩ := Nat.exists_eq_two_pow_mul_odd (afterPos 2).ne'
  have ho := Nat.odd_iff.mp h
  have hd : d ≠ 1 := by intro hh;rw [hh,Nat.mul_one] at he;exact thirdNotPow _ he
  refine ⟨v,d,by omega,ho,he,?_⟩
  change finish (after 52969 2) 1 = _
  rw [he,binaryPrefix _ _ _ (by omega),Nat.add_comm 1]

end Googology.PFR
