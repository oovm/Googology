import GoogologyProofs.Y.One.DoubleShape

namespace Googology.Y.One.Double
open BM4

def powers (d : ℕ) := (List.range (d+1)).map fun i => 2^(i+1)

variable {m : Layer} {j δ : ℕ} (h : Shape m j δ)
private def up (m : Layer) (j d : ℕ) := terminal m.extract (j+1) d
private def out (m : Layer) (j d : ℕ) := rebuild m (j+1) d (up m j d)
private def tape (m : Layer) (j d : ℕ) := tab (j+1+d) (lifted m (j+1) j)

include h

private theorem root (d) : (up m j d).root = j := by
  simp [up,terminal,(upper h).1,(upper h).2.1]

private theorem run (d) : resolve m (j+1) d = some (out m j d) := by
  rw [resolve,dite_eq_left (by rw [h.ht];decide),ite_eq_right (by rw [h.top];decide)]
  rw [resolve,dite_eq_left (by rw [(upper h).1];decide),ite_eq_left (upper h).2.2];rfl

private theorem cap (d i : ℕ) (hi : i ≤ d) : (up m j d).value (j+i) = 1 := by
  have e := Period.read (Nat.lt_succ_self j) (upper h).1 (upper h).2.1 d (j+i)
    (by rw [show j.succ-j = 1 by omega,mul_one];omega)
  have q : origin (j+1) j (j+i) = j := by
    unfold origin
    split
    · omega
    · rw [Nat.add_sub_cancel_left,Nat.mod_one,Nat.add_zero]
  rw [q] at e
  exact e.trans h.cap

private theorem cols (d i : ℕ) (hi : i+1 ≤ d) :
    (cell (tape m j d) (j+(i+1))).height = i+2 ∧
    ∀ r, r < i+2 → (cell (tape m j d) (j+(i+1))).parent r = j+i := by
  unfold tape
  rw [read_tab (by omega)]
  have a : j+(i+1)-(j+1) = i := by omega
  have src : origin (j+1) j (j+(i+1)) = j := by
    simp [origin,show ¬ j+(i+1) < j+1 by omega,Nat.mod_one]
  simp only [lifted,show ¬ j+(i+1) < j+1 by omega,ite_false,src,ite_true,a,
    Nat.add_sub_cancel_left,Nat.div_one,mul_one,h.base,h.ht,stretch,show 2-1 = (1 : ℕ) from rfl]
  refine ⟨by omega,?_⟩
  intro r l
  by_cases b : r < 1
  · rw [ite_eq_left b,show r = 0 by omega,h.low]
    simp [bump]
  · rw [ite_eq_right b,show max 1 (r-i) = 1 by omega,h.high]
    simp [bump]

private theorem read (a : Anchored m (j+1)) (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ i+1) :
    integrate (tape m j d) (up m j d).value (j+i) r = 2^(i+1-r) + (if r = 0 then δ else 0) := by
  induction i generalizing r with
  | zero =>
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have t := correct a (by rw [h.tip];omega) (run h d)
      have b : (out m j d).value j = 2+δ := (t.before j (by omega)).trans h.root
      simp only [out,rebuild,root h,Nat.add_sub_cancel_left,mul_one] at b
      exact b
    · have e : (cell (tape m j d) (j+0)).height = 1 := by
        unfold tape
        rw [read_tab (by omega),lifted,ite_eq_left (by omega)];exact h.base
      rw [integrate,dite_eq_right (by omega),cap h d 0 hi];rfl
  | succ i ih =>
    obtain ⟨height,par⟩ := cols h d i hi
    induction hr using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap h d _ hi];simp
    | of_succ r lt next =>
      have e := par r lt
      rw [integrate,dite_eq_left (by omega),e,next,ih r (by omega) (by omega),
        show i+1+1-(r+1) = i+1-r by omega,show i+1+1-r = i+1-r+1 by omega,
        Nat.pow_succ,Nat.mul_two]
      simp [Nat.add_assoc]

omit h in
theorem instruction_at {w : List ℕ} {δ : ℕ} (hw : Sequence.Legal (w ++ [2+δ,5+δ]))
    (h : Shape (initial (w ++ [2+δ,5+δ])) w.length δ) (d) :
    instruction (w ++ [2+δ,5+δ]) d = some (w ++ (powers d).map (· + δ)) := by
  let m := initial (w ++ [2+δ,5+δ])
  let j := w.length
  change Shape m j δ at h
  have len : (w ++ [2+δ,5+δ]).length = j+1+1 := by simp [j]
  have a : Anchored m (j+1) := anchored hw len
  have ne : (w ++ [2+δ,5+δ])[j+1]?.getD 1 ≠ 1 := h.tip.trans_ne (by omega)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map (emit (j+1) d) = _
  rw [run h,Option.map_some]
  apply congrArg some
  have rt : (out m j d).root = j := root h d
  simp only [emit,rt,Nat.add_sub_cancel_left,mul_one,powers]
  apply List.ext_getElem
  · simp [j];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  rcases lt_or_ge i j with l | l
  · have t := correct a (by rw [h.tip];omega) (run h d)
    rw [t.before i (by omega),List.getElem_append_left l]
    simp [m,initial,List.getElem?_append_left l,List.getElem?_eq_getElem l]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [List.length_map,List.length_range] at hi
  have f : (out m j d).value (j+i) = 2^(i+1)+δ := by
    simp only [out,rebuild,root h,Nat.add_sub_cancel_left,mul_one]
    exact read h a d i 0 (by omega) (by omega)
  rw [f,List.getElem_append_right (Nat.le_add_right j i),List.getElem_map,List.getElem_map,List.getElem_range]
  simp [j]

omit h in
theorem instruction_eq {w : List ℕ} (hw : Sequence.Legal (w ++ [2,5])) (d) :
    instruction (w ++ [2,5]) d = some (w ++ powers d) := by
  simpa using instruction_at (w := w) (δ := 0) hw (shape hw) d

end Googology.Y.One.Double
