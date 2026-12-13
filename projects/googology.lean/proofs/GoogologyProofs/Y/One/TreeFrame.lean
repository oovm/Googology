import GoogologyProofs.Y.One.TreeLayer

namespace Googology.Y.One.TreeSum
open Spine BM4 SharedRoot

variable {v : Word} {n i k d : ℕ}

/-- An arbitrary tree of waiting columns, ending with a call to 3. -/
structure Call (v : Word) (n : ℕ) : Prop extends Input v n where
  last : (initial v).value n = 3
  large : ∀ k, 0 < k → k < n → 2 < (initial v).value k

namespace Call
variable (h : Call v n)
include h

theorem frame : Grid.Frame (initial v) n := Grid.frame h.one h.last h.large

theorem head : Head (initial (code v)) 1 n := by
  have a := h.toInput
  have f := h.frame
  refine ⟨f.positive,?_,?_,le_rfl,a.base,?_,?_,?_⟩
  · rw [a.ht (Nat.zero_le _),f.start]
  · rw [a.roof (Nat.zero_le _),f.base]
  · rw [a.ht le_rfl,f.height]
  · intro r hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · rw [a.bottom f.positive le_rfl,f.parent]
    · rw [a.par le_rfl (show 0 < ((initial v).col n).height by rw [f.height];decide),f.parent]
  · rw [a.roof le_rfl,f.peak]

theorem pending : (initial (code v)).value (1+n) = 5 := by
  have f := h.frame
  have e : (initial v).parent n = some 0 := by
    have eq := (initial v).edge n 0 f.live
    rwa [f.parent] at eq
  rw [h.toInput.add le_rfl e,h.last,h.toInput.base]

theorem anchor : Anchored (initial (code v)) (1+n) := by
  constructor
  · intro j b
    rcases Nat.eq_zero_or_pos j with rfl|p
    · exact Nat.zero_lt_one
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
    exact lt_of_lt_of_le (by decide : 0 < 2) (h.toInput.above (by omega))
  · intro j _ big
    change j-1 < j
    have : j ≠ 0 := by rintro rfl;exact (lt_irrefl 1 big)
    omega

theorem asc (b : k ≤ n) : ascends (initial (code v)) 1 1 (1+k) = true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · rw [ascends,ite_eq_left le_rfl];rfl
    have l := (h.frame.bottom p b).1
    have back := (initial v).backward _ _ l
    have e : link (initial (code v)).col 1 (1+k) = 1+((initial v).col k).parent 0 := by
      rw [link,ite_eq_left (by rw [h.toInput.ht b];omega)]
      exact h.toInput.par b l
    rw [ascends,ite_eq_right (by omega),e,dite_eq_left (by omega)]
    exact ih _ back (back.le.trans b)

theorem column (a : i ≤ d) (p : 0 < k) (b : k < n) :
    cell (tape (initial (code v)) 1 n d) (1+i*n+k) =
      stretch ((initial (code v)).col (1+k)) 1 (i*n) 1 i := by
  have pos := h.frame.positive
  unfold tape
  rw [read_tab (Head.inside a b)]
  cases i with
  | zero =>
    have eq : (fun l : ℕ => if l = 0 then l else max 1 l) = id := by
      funext l
      change (if l = 0 then l else max 1 l) = l
      split <;> omega
    have fix (l : ℕ) : (if l = 0 then l else max 1 l) = l := congrFun eq l
    simp [lifted,b,stretch,bump,fix]
  | succ i =>
    have q : (1+(i+1)*n+k-(1+n))/n = i := by
      rw [show 1+(i+1)*n+k-(1+n) = n*i+k by rw [Nat.succ_mul,Nat.mul_comm n i];omega,
        Nat.mul_add_div pos,Nat.div_eq_of_lt b,Nat.add_zero]
    simp only [lifted,ite_eq_right (by rw [Nat.succ_mul];omega : ¬ 1+(i+1)*n+k < 1+n),
      Head.src (i+1) b,ite_eq_right (by omega : 1+k ≠ 1),Nat.add_sub_cancel_left,q,
      h.head.base,h.head.ht,h.asc b.le,ite_true,mul_one]

theorem height (a : i ≤ d) (p : 0 < k) (b : k < n) :
    (cell (tape (initial (code v)) 1 n d) (1+i*n+k)).height =
      (cell (Grid.tape (initial v) n (d+1)) ((i+1)*n+k)).height := by
  rw [h.column a p b,Grid.column h.frame (Nat.succ_le_succ a) p b]
  simp only [stretch,h.toInput.ht b.le]
  omega

theorem parent (a : i ≤ d) (p : 0 < k) (b : k < n) {r}
    (l : r < (cell (Grid.tape (initial v) n (d+1)) ((i+1)*n+k)).height) :
    ∃ u, u < k ∧
      (cell (Grid.tape (initial v) n (d+1)) ((i+1)*n+k)).parent r = (i+1)*n+u ∧
      (cell (tape (initial (code v)) 1 n d) (1+i*n+k)).parent r = 1+i*n+u := by
  rw [Grid.column h.frame (Nat.succ_le_succ a) p b] at l ⊢
  rw [h.column a p b]
  let t := r-(i+1)
  have u : t < ((initial v).col k).height := by
    have := (h.frame.bottom p b.le).1
    change r < ((initial v).col k).height+(i+1) at l
    omega
  refine ⟨_,(initial v).backward k t u,?_,?_⟩
  · simp [stretch,bump,t,Nat.add_comm]
  · have eq : ((initial (code v)).col (1+k)).parent
        (if r < 1 then r else max 1 (r-i)) = 1+((initial v).col k).parent t := by
      rcases Nat.eq_zero_or_pos r with rfl|pos
      · simpa [t] using h.toInput.bottom p b.le
      · rw [show (if r < 1 then r else max 1 (r-i)) = t+1 by unfold t;split <;> omega]
        exact h.toInput.par b.le u
    simp only [stretch,eq,bump,ite_eq_right (by omega : ¬ 1+((initial v).col k).parent t < 1)]
    omega

end Call
end Googology.Y.One.TreeSum
