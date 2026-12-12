import GoogologyProofs.Y.One.ShiftBound

namespace Googology.Y.One.Double
open BM4

structure Shape (m : Layer) (j : ℕ) (δ : ℕ := 0) : Prop where
  root : m.value j = 2+δ
  tip : m.value (j+1) = 5+δ
  base : (m.col j).height = 1
  cap : m.roof j = 1
  ht : (m.col (j+1)).height = 2
  low : (m.col (j+1)).parent 0 = j
  high : (m.col (j+1)).parent 1 = j
  top : m.roof (j+1) = 2

theorem from_link {m : Layer} {j i δ : ℕ} (v : m.value j = 2+δ)
    (t : m.value (j+1) = 5+δ) (b : m.prior (j+1) = j)
    (p : m.parent j = some i) (one : m.value i = 1+δ) : Shape m j δ := by
  obtain ⟨base,_,cap⟩ := Period.tip p (by rw [one,v];omega)
  have q : m.parent (j+1) = some j := by
    rw [Layer.parent,Layer.seek,b,dite_eq_left (by omega),v,t,ite_eq_left (by omega)]
  have b : m.next.value j = 1 := by simp only [Layer.next,p,one,v];omega
  have u : m.next.value (j+1) = 3 := by simp only [Layer.next,q,t,v];omega
  have edge : m.next.parent (j+1) = some j := by
    have g : m.next.prior (j+1) = j := by simp [Layer.next,q]
    rw [Layer.parent,Layer.seek,g,dite_eq_left (by omega),b,u,ite_eq_left (by decide)]
  have next : m.next.next.value (j+1) = 2 := by
    change (match m.next.parent (j+1) with
      | none => 0 | some k => m.next.value (j+1) - m.next.value k) = 2
    rw [edge];simp [u,b]
  have stop : m.next.next.parent (j+1) = none := by
    have back : m.next.next.prior (j+1) = j := by
      change (m.next.parent (j+1)).getD (j+1) = j
      rw [edge];rfl
    have blank : m.next.next.value j = 0 := by
      change (match m.next.parent j with
        | none => 0 | some k => m.next.value j - m.next.value k) = 0
      rw [Layer.stop b.le]
    have endAt : m.next.next.prior j = j := by
      change (m.next.parent j).getD j = j
      rw [Layer.stop b.le];rfl
    rw [Layer.parent,Layer.seek,back,dite_eq_left (by omega),blank,ite_eq_right (by omega),
      Layer.seek,endAt,dite_eq_right (lt_irrefl _)]
  have e : (m.col (j+1)).height = 2 ∧ (m.col (j+1)).parent 0 = j ∧
      (m.col (j+1)).parent 1 = j ∧ m.roof (j+1) = 2 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,q]
    simp only
    rw [Layer.climb,edge]
    simp only
    rw [Layer.climb,stop]
    exact ⟨rfl,rfl,rfl,next⟩
  exact ⟨v,t,base,cap,e.1,e.2.1,e.2.2.1,e.2.2.2⟩

theorem shape {w : List ℕ} (hw : Sequence.Legal (w ++ [2,5])) :
    Shape (initial (w ++ [2,5])) w.length := by
  let m := initial (w ++ [2,5])
  let j := w.length
  have a : Anchored m (j+1) := anchored hw (by simp [j])
  have v : m.value j = 2 := by simp [m,j,initial]
  have t : m.value (j+1) = 5 := by simp [m,j,initial]
  obtain ⟨i,h⟩ := seek_hit a (i := j) (z := 2) (by omega) (by decide) v.ge
  have one : m.value i = 1 := by have := Layer.seek_spec h;omega
  have p : m.parent j = some i := by rw [Layer.parent,v,h]
  exact from_link v t rfl p one

variable {m : Layer} {j δ : ℕ} (h : Shape m j δ)
include h

theorem upper : (m.extract.col (j+1)).height = 1 ∧
    (m.extract.col (j+1)).parent 0 = j ∧ m.extract.roof (j+1) = 1 := by
  have p : m.extract.prior (j+1) = j := by
    have a : link m.col 1 (j+1) = j := by simp [link,h.ht,h.high]
    have b : link m.col 1 j = j := by simp [link,h.base]
    change (match (m.col (j+1)).height with
      | 0 => j+1 | r+1 => ancestor m.col r (j+1)) = j
    rw [h.ht]
    change ancestor m.col 1 (j+1) = j
    rw [ancestor,a,dite_eq_left (by omega),ancestor,b,dite_eq_right (lt_irrefl _)]
  have v : m.extract.value j = 1 := h.cap
  have u : m.extract.value (j+1) = 2 := h.top
  have e : m.extract.parent (j+1) = some j := by
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),v,u,ite_eq_left (by decide)]
  exact Period.tip e (by rw [u,v])

end Googology.Y.One.Double
