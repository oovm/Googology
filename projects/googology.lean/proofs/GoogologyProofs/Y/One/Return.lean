import GoogologyProofs.Y.One.ShiftBound

namespace Googology.Y.One.Return
open BM4

def branch (d : ℕ) := [1,3] ++ (List.range (d+1)).map fun i => 2^(i+1)

private def m := initial [1,3,2,5]
private def t := m.extract
private def up (d) := terminal t 3 d
private def out (d) := rebuild m 3 d (up d)
private def tape (d) := tab (3+d) (lifted m 3 2)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem lower : (m.col 2).height = 1 ∧ (m.col 3).height = 2 ∧
    (m.col 3).parent 0 = 2 ∧ (m.col 3).parent 1 = 2 ∧ m.roof 3 = 2 := by
  decide +kernel

private theorem upper : (t.col 3).height = 1 ∧ (t.col 3).parent 0 = 2 ∧ t.roof 3 = 1 := by
  decide +kernel

private theorem root (d) : (up d).root = 2 := by
  simp [up,terminal,upper.1,upper.2.1]

private theorem run (d) : resolve m 3 d = some (out d) := by
  rw [resolve,dite_eq_left (by rw [lower.2.1];decide),ite_eq_right (by rw [lower.2.2.2.2];decide)]
  change (resolve t 3 d).map _ = _
  rw [resolve,dite_eq_left (by rw [upper.1];decide),ite_eq_left upper.2.2];rfl

private theorem valid (d) : Correct m 3 d (out d) :=
  correct (anchored (w := [1,3,2,5]) (by simp [Sequence.Legal]) rfl) (by decide) (run d)

private theorem cap (d i : ℕ) (h : i ≤ d) : (up d).value (2+i) = 1 := by
  have e := Period.read (by decide : 2 < 3) upper.1 upper.2.1 d (2+i) (by omega)
  have q : origin 3 2 (2+i) = 2 := by
    unfold origin
    split <;> simp <;> omega
  rw [q] at e
  exact e.trans (by decide +kernel)

private theorem cols (d i : ℕ) (h : i ≤ d) :
    (cell (tape d) (2+i)).height = i+1 ∧
    ∀ r, r < i+1 → (cell (tape d) (2+i)).parent r = (if i = 0 then 0 else 1+i) := by
  unfold tape
  rw [read_tab (by omega)]
  cases i with
  | zero =>
    refine ⟨by decide +kernel,?_⟩
    intro r l
    rw [show r = 0 by omega];decide +kernel
  | succ i =>
    have a : 2+(i+1)-3 = i := by omega
    have src : origin 3 2 (2+(i+1)) = 2 := by simp [origin,show ¬ 2+(i+1) < 3 by omega,Nat.mod_one]
    simp only [lifted,show ¬ 2+(i+1) < 3 by omega,ite_false,src,ite_true,a,
      show 3-2 = (1 : ℕ) by decide,Nat.div_one,mul_one,lower.1,lower.2.1,stretch]
    refine ⟨by omega,?_⟩
    intro r l
    by_cases b : r < 1
    · rw [ite_eq_left b,show r = 0 by omega,lower.2.2.1]
      simp [bump];omega
    · rw [ite_eq_right b,show max 1 (r-i) = 1 by omega,lower.2.2.2.1]
      simp [bump];omega

private theorem read (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ i+1) :
    integrate (tape d) (up d).value (2+i) r = 2^(i+1-r) := by
  induction i generalizing r with
  | zero =>
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have a : (out d).value 2 = 2 := (valid d).before 2 (by decide)
      simp only [out,rebuild,root,show 3-2 = (1 : ℕ) by decide,mul_one] at a
      exact a
    · rw [integrate,dite_eq_right (by have := (cols d 0 hi).1;omega),cap d 0 hi];rfl
  | succ i ih =>
    obtain ⟨height,par⟩ := cols d (i+1) hi
    induction hr using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap d _ hi];simp
    | of_succ r lt next =>
      have e : (cell (tape d) (2+(i+1))).parent r = 2+i := by rw [par r lt];simp;omega
      rw [integrate,dite_eq_left (by omega),e,next,ih r (by omega) (by omega),
        show i+1+1-(r+1) = i+1-r by omega,show i+1+1-r = i+1-r+1 by omega,
        Nat.pow_succ,Nat.mul_two]

theorem instruction_eq (d) : instruction [1,3,2,5] d = some (branch d) := by
  change (resolve m 3 d).map (emit 3 d) = _
  rw [run,Option.map_some]
  apply congrArg some
  have rt : (out d).root = 2 := root d
  simp only [emit,rt,show 3-2 = (1 : ℕ) by decide,mul_one,branch]
  apply List.ext_getElem
  · simp;omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  rcases lt_or_ge i 2 with l | l
  · rw [(valid d).before i (by omega)]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [List.length_map,List.length_range] at hi
  have h : (out d).value (2+i) = 2^(i+1) := by
    simp only [out,rebuild,root,show 3-2 = (1 : ℕ) by decide,mul_one]
    exact read d i 0 (by omega) (by omega)
  rw [h,List.getElem_append_right (by simp),List.getElem_map,List.getElem_range]
  simp

end Googology.Y.One.Return
