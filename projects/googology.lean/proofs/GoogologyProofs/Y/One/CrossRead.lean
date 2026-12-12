import GoogologyProofs.Y.One.Cross

namespace Googology.Y.One.Cross

theorem even (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ i) :
    integrate (tape d) (up d).value (i*2) r = 2^(i-r) := by
  induction i generalizing r with
  | zero =>
    rw [integrate,dite_eq_right (by have := (even_col d 0 hi).1;omega),(cap d 0 hi).1];simp
  | succ i ih =>
    obtain ⟨height,par⟩ := even_col d (i+1) hi
    induction hr using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),(cap d _ hi).1];simp
    | of_succ r lt next =>
      have e : (BM4.cell (tape d) ((i+1)*2)).parent r = i*2 := par r lt
      rw [integrate,dite_eq_left (by omega),e,next,ih r (by omega) (by omega),
        show i+1-(r+1) = i-r by omega,show i+1-r = i-r+1 by omega,
        Nat.pow_succ,Nat.mul_two]

theorem odd (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ i+1) :
    integrate (tape d) (up d).value (i*2+1) r = 2^(i+1-r)+1 := by
  obtain ⟨height,par⟩ := odd_col d i hi
  induction hr using Nat.decreasingInduction with
  | self => rw [integrate,dite_eq_right (by omega),(cap d i hi).2];simp
  | of_succ r lt next =>
    have e := par r lt
    rw [integrate,dite_eq_left (by omega),e,next,even d i r hi (by omega),
      show i+1-(r+1) = i-r by omega,show i+1-r = i-r+1 by omega,
      Nat.pow_succ,Nat.mul_two]
    omega

def digit (n : ℕ) : ℕ := if n % 2 = 0 then 2^(n/2) else 2^(n/2+1)+1
def branch (d : ℕ) := (List.range (2+d*2)).map digit

theorem instruction_eq (d : ℕ) : instruction [1,3,3] d = some (branch d) := by
  change (resolve m 2 d).map (emit 2 d) = _
  rw [run,Option.map_some]
  apply congrArg some
  simp only [emit,out,rebuild,root,Nat.sub_zero,branch]
  apply List.map_congr_left
  intro i h
  rw [List.mem_range] at h
  rcases (show i = i/2*2 ∨ i = i/2*2+1 by omega) with a | a
  · have e := even d (i/2) 0 (by omega) (by omega)
    rw [← a,Nat.sub_zero] at e
    rw [digit,ite_eq_left (by omega)]
    exact e
  · have e := odd d (i/2) 0 (by omega) (by omega)
    rw [← a,Nat.sub_zero] at e
    rw [digit,ite_eq_right (by omega)]
    exact e

theorem standard : Standard [1,3,3] := by
  have h : Standard [1,3,9] := .next (One.seed 2).property ⟨2,by decide,seed_instruction 2 2⟩
  have step (k) (g : Standard [1,3,k+2]) : Standard [1,3,k+1] :=
    lower_last (w := [1,3]) g
  exact step 2 (step 3 (step 4 (step 5 (step 6 (step 7 h)))))

theorem child_standard (d) : Standard (branch d) := .next standard ⟨d,by decide,instruction_eq d⟩

theorem boundary : Standard [1,3,2,5,3] := by
  have h : Standard [1,3,2,5,4,9] := child_standard 2
  have g : Standard [1,3,2,5,4] := prefix_standard h ⟨[9],rfl⟩
  exact lower_last (w := [1,3,2,5]) g

end Googology.Y.One.Cross
