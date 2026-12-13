import GoogologyProofs.Y.One.Ray

namespace Googology.Y.One.Ray
open BM4

structure Shape (m : Layer) (j k : ℕ) : Prop where
  base : (m.col j).height = k
  cap : m.roof j = 1
  rows : ∀ r, r ≤ k → (m.atRow r).value j = 2^(k-r)
  ht : (m.col (j+1)).height = k+1
  top : m.roof (j+1) = 2
  par : ∀ r, r < k+1 → (m.col (j+1)).parent r = j

theorem shape (k) : Shape (layer k) (k*2) k := by
  obtain ⟨a,b,c⟩ := spine (le_refl k)
  obtain ⟨d,e,f⟩ := tip k
  exact ⟨a,b,c,d,e,f⟩

variable {m : Layer} {j k : ℕ} (h : Shape m j k)
include h

theorem upper : (m.extract.col (j+1)).height = 1 ∧
    (m.extract.col (j+1)).parent 0 = j ∧ m.extract.roof (j+1) = 1 := by
  have p : m.extract.prior (j+1) = j := by
    have a : link m.col k (j+1) = j := by simp [link,h.ht,h.par k (by omega)]
    have b : link m.col k j = j := by simp [link,h.base]
    change (match (m.col (j+1)).height with
      | 0 => j+1 | r+1 => ancestor m.col r (j+1)) = j
    rw [h.ht]
    change ancestor m.col k (j+1) = j
    rw [ancestor,a,dite_eq_left (by omega),ancestor,b,dite_eq_right (lt_irrefl _)]
  have v : m.extract.value j = 1 := h.cap
  have u : m.extract.value (j+1) = 2 := h.top
  have e : m.extract.parent (j+1) = some j := by
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),v,u,ite_eq_left (by decide)]
  exact Period.tip e (by rw [u,v])

private def up (m : Layer) (j d : ℕ) := terminal m.extract (j+1) d
private def out (m : Layer) (j d : ℕ) := rebuild m (j+1) d (up m j d)
private def tape (m : Layer) (j d : ℕ) := tab (j+1+d) (lifted m (j+1) j)

private theorem root (d) : (up m j d).root = j := by
  simp [up,terminal,(upper h).1,(upper h).2.1]

private theorem run (d) : resolve m (j+1) d = some (out m j d) := by
  rw [resolve,dite_eq_left (by rw [h.ht];omega),ite_eq_right (by rw [h.top];decide)]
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
    (cell (tape m j d) (j+(i+1))).height = k+i+1 ∧
    ∀ r, r < k+i+1 → (cell (tape m j d) (j+(i+1))).parent r = j+i := by
  unfold tape
  rw [read_tab (by omega)]
  have a : j+(i+1)-(j+1) = i := by omega
  have src : origin (j+1) j (j+(i+1)) = j := by
    simp [origin,show ¬ j+(i+1) < j+1 by omega,Nat.mod_one]
  simp only [lifted,show ¬ j+(i+1) < j+1 by omega,ite_false,src,ite_true,a,
    Nat.add_sub_cancel_left,Nat.div_one,mul_one,h.base,h.ht,stretch]
  refine ⟨by omega,?_⟩
  intro r l
  rw [h.par _ (by split <;> omega)]
  simp [bump]

private theorem read (a : Anchored m (j+1)) (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ k+i) :
    integrate (tape m j d) (up m j d).value (j+i) r = 2^(k+i-r) := by
  induction i generalizing r with
  | zero =>
    have old (i) (l : i < j+1) : cell (tape m j d) i = m.col i := by
      unfold tape
      rw [read_tab (by omega),lifted,ite_eq_left l]
    have c := terminal_correct (d := d) a.extract (by rw [(upper h).1];decide) (upper h).2.2
    have roofs (i) (l : i < j+1) : (up m j d).value i = m.roof i := c.before i l
    exact (prefix_value old roofs j (by omega) r (by rw [h.base];omega)).trans (h.rows r hr)
  | succ i ih =>
    obtain ⟨height,par⟩ := cols h d i hi
    induction hr using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap h d _ hi];simp
    | of_succ r lt next =>
      have e := par r (by omega)
      rw [integrate,dite_eq_left (by omega),e,next,ih r (by omega) (by omega),
        show k+(i+1)-(r+1) = k+i-r by omega,show k+(i+1)-r = k+i-r+1 by omega,
        Nat.pow_succ,Nat.mul_two]

theorem values (a : Anchored m (j+1)) (d : ℕ) :
    ∃ o, resolve m (j+1) d = some o ∧ o.root = j ∧
      ∀ i, i ≤ d → o.value (j+i) = 2^(k+i) := by
  refine ⟨out m j d,run h d,root h d,fun i hi => ?_⟩
  simp only [out,rebuild,root h,Nat.add_sub_cancel_left,mul_one]
  exact read h a d i 0 hi (Nat.zero_le _)

end Googology.Y.One.Ray
