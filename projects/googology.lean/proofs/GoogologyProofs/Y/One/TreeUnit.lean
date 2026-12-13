import GoogologyProofs.Y.One.TreeVM

namespace Googology.Y.One.TreeSum.Input
open Spine

variable {x y : Word} {n j d : ℕ} (h : Input x n)
include h

theorem decode : Pitch.decode (code x) = x := by
  unfold Pitch.decode
  apply List.ext_getElem
  · simp [code,row]
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,h.diff (by rw [h.len] at hi;omega)]
  simp [initial,List.getElem?_eq_getElem hi]

/-- Both rows use the original parent address. Its argument, rather
than its accumulated value, is the stride of the physical copies. -/
theorem unit_frame (old : (initial x).parent n = some j)
    (gap : (initial x).value n = (initial x).value j + 1) :
    Pitch.Frame (initial (code x)) (1+j) (n-j) 0 ((initial x).value j) := by
  obtain ⟨lt,pos,_⟩ := Layer.hit old
  have endAt : 1+j+(n-j) = 1+n := by omega
  obtain ⟨ht,ref,top⟩ := Period.tip old (by omega)
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.ht lt.le];omega
  · rw [endAt,h.ht le_rfl,ht]
  · rw [endAt,h.bottom (by omega) le_rfl,ref,Nat.add_zero]
  · rw [endAt,h.par le_rfl (show 0 < ((initial x).col n).height by omega),ref]
  · rw [endAt,h.roof le_rfl,top]
  · rw [h.diff lt.le,Nat.add_zero]
  intro i left right
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  have l : k < n := by omega
  have p : 0 < k := by omega
  have high : (initial x).value j < (initial x).value k := by
    by_contra! lo
    have := seek_floor l ((anchored h.legal h.len).pos k l.le) (by omega) old
    omega
  have live := (anchored h.legal h.len).active l.le (h.high k p l.le)
  have floor := seek_floor (show j < k by omega) pos high ((initial x).edge k 0 live)
  rw [h.ht l.le,h.bottom p l.le]
  exact ⟨Nat.succ_pos _,Nat.add_le_add_left floor _⟩

theorem visible (old : (initial x).parent n = some j)
    (gap : (initial x).value n = (initial x).value j + 1) :
    Pitch.Visible (code x) := by
  have lt := (Layer.hit old).1
  refine ⟨j,n-j,0,_,by simp [code,row,h.len];omega,h.unit_frame old gap,?_⟩
  intro i left right
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  rw [h.diff lt.le,h.diff (by omega : k ≤ n)]
  by_contra! lo
  have := seek_floor (show k < n by omega) ((anchored h.legal h.len).pos k (by omega)) (by omega) old
  omega

/-- Decoding, unlike re-encoding, commutes with the complete step.
There is no restriction on the block length or the branch index. -/
theorem unit_step (old : (initial x).parent n = some j)
    (gap : (initial x).value n = (initial x).value j + 1)
    (run : instruction (code x) d = some y) :
    Pitch.returns.exec (code x) d y ∧ Plain x ∧ instruction x d = some (Pitch.decode y) := by
  have v := h.visible old gap
  have e := Pitch.project v h.code_legal run
  rw [h.decode] at e
  exact ⟨⟨h.code_legal,⟨by simp [code],run⟩,.inr v⟩,e⟩

end Googology.Y.One.TreeSum.Input
