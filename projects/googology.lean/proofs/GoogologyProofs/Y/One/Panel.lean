import GoogologyProofs.Y.One.GraftLast

namespace Googology.Y.One.Panel
open Prime Graft

def pack (w : List ℕ) : List ℕ := [2,5] ++ w.tail.map Nat.succ
abbrev off (p : List ℕ) := p.length+1
def atCol (k i : ℕ) := if i = 0 then k-1 else k+i

theorem layout (k) : Layout k (atCol k) := by
  refine ⟨?_,fun _ h => ite_eq_right h.ne'⟩
  intro i j l
  unfold atCol
  split <;> split <;> omega

abbrev src (x : State) := initial (word x)
abbrev dst (p : List ℕ) (x : State) := initial (p ++ pack (word x))
variable {x : State} (p : List ℕ) {i n : ℕ}

theorem at_root (x) : (dst p x).value p.length = 2 := by simp [dst,initial,pack]
theorem at_five (x) : (dst p x).value (p.length+1) = 5 := by simp [dst,initial,pack]

theorem value (h : i < (word x).length) :
    (dst p x).value (atCol (off p) i) = (src x).value i + 1 := by
  cases i with
  | zero =>
    simp only [atCol,ite_true,off,Nat.add_sub_cancel,at_root]
    rw [show (src x).value 0 = 1 from first x]
  | succ i =>
    rw [(layout _).pos _ (by omega)]
    simp [dst,src,initial,off,pack,Nat.add_assoc,List.getElem?_append_right,
      show 1+(i+1) = i+1+1 by omega,List.getElem?_eq_getElem h]

theorem outside (h : (word x).length ≤ i) : (src x).value i = 1 ∧
    (dst p x).value (atCol (off p) i) = 1 := by
  have sz := size x
  have b : (p ++ pack (word x)).length ≤ atCol (off p) i := by
    rw [(layout _).pos _ (by omega)]
    simp [pack,off];omega
  exact ⟨by simp [src,initial,List.getElem?_eq_none h],by simp [dst,initial,List.getElem?_eq_none b]⟩

theorem three (hi : 0 < i) (h : i < (word x).length) :
    (dst p x).seek (atCol (off p) i) 3 = some p.length := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      have a : (dst p x).prior (atCol (off p) 1) = p.length+1 := rfl
      have b : (dst p x).prior (p.length+1) = p.length := rfl
      rw [Layer.seek,a,dite_eq_left (by rw [(layout _).pos _ (by decide)];unfold off;omega),
        at_five,ite_eq_right (by decide),Layer.seek,b,dite_eq_left (by omega),at_root,ite_eq_left (by decide)]
    | succ i =>
      have a : (dst p x).prior (atCol (off p) (i+1+1)) = atCol (off p) (i+1) := rfl
      have b : 1 < (src x).value (i+1) := x.property.2 _ (by omega) (by change _ < (word x).length;omega)
      rw [Layer.seek,a,dite_eq_left ((layout _).mono (by omega)),value p (by omega : i+1 < (word x).length),
        ite_eq_right (by omega)]
      exact ih (by omega) (by omega)

variable (l : word x < [1,3])
include l

theorem search (h : i < (word x).length) (hi : 1 < i) {z} (hz : 2 < z) :
    (dst p x).seek (atCol (off p) i) (z+1) =
      ((src x).seek i z).map (atCol (off p)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a : (dst p x).prior (atCol (off p) (i+1)) = atCol (off p) i := by
      change atCol (off p) (i+1)-1 = _
      rw [(layout _).pos _ (by omega),(layout _).pos _ (by omega)];omega
    have b : (src x).prior (i+1) = i := rfl
    have u : 1 < (src x).value i := x.property.2 _ (by omega) (by change _ < (word x).length;omega)
    rw [Layer.seek,Layer.seek.eq_1 (src x),a,b,dite_eq_left ((layout _).mono (by omega)),
      dite_eq_left (by omega),value p (by omega : i < (word x).length)]
    by_cases g : (src x).value i < z
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)];rfl
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    apply ih (by omega)
    by_contra! j
    have t : (src x).value 1 = 2 := second l (by omega)
    rw [show i = 1 by omega,t] at g;omega

theorem bottom (hi : 0 < i) :
    (dst p x).parent (atCol (off p) i) =
      ((src x).parent i).map (atCol (off p)) := by
  by_cases h : i < (word x).length
  · have u : 1 < (src x).value i := x.property.2 _ hi h
    by_cases g : (src x).value i = 2
    · rw [Layer.parent,value p h,g,three p hi h,show (src x).parent i = some 0 from two_parent g]
      rfl
    have b : 1 < i := by
      by_contra! j
      have t : (src x).value 1 = 2 := second l (by omega)
      rw [show i = 1 by omega,t] at g;contradiction
    rw [Layer.parent,Layer.parent,value p h]
    exact search p l h b (by omega)
  obtain ⟨a,b⟩ := outside p (le_of_not_gt h)
  rw [Layer.stop a.le,Layer.stop b.le];rfl

end Googology.Y.One.Panel
