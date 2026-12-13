import GoogologyProofs.Y.One.TowerRoot

namespace Googology.Y.One.Tower
open Batch Prime Graft

structure Frame where
  n : ℕ
  p : List ℕ
  v : List ℕ
  root : Rooted v (n+2)

def pack (n : ℕ) (v w : List ℕ) := v ++ w.tail.map (· + (n+1))
abbrev off (t : Frame) := (t.p ++ t.v).length-1
def atCol (t : Frame) (i : ℕ) := if i = 0 then t.p.length else off t+i
abbrev src := Panel.src
abbrev dst (t : Frame) (x : State) := initial (t.p ++ pack t.n t.v (word x))
variable {x : State} (t : Frame) {i n : ℕ}

theorem span : (t.p ++ t.v).length = off t+1 := by
  have := nonempty t.root
  unfold off;rw [List.length_append];omega

theorem layout : Layout (off t) (atCol t) := by
  refine ⟨?_,fun _ h => ite_eq_right h.ne'⟩
  intro i j l
  have b := span t
  rw [List.length_append] at b
  unfold atCol
  have := nonempty t.root
  split <;> split <;> omega

theorem size_eq (x : State) : (t.p ++ pack t.n t.v (word x)).length = off t + (word x).length := by
  have := size x
  rw [pack,← List.append_assoc,List.length_append,span,List.length_map,List.length_tail];omega

theorem value (h : i < (word x).length) :
    (dst t x).value (atCol t i) = (src x).value i + (t.n+1) := by
  cases i with
  | zero =>
    rw [show atCol t 0 = t.p.length from rfl,show (src x).value 0 = 1 from first x]
    unfold dst pack
    rw [← List.append_assoc,root_value t.root];omega
  | succ i =>
    rw [(layout t).pos _ (by omega)]
    have e : off t+(i+1) = (t.p ++ t.v).length+i := by rw [span];omega
    rw [e]
    simp [dst,pack,← List.append_assoc,initial,List.getElem?_append_right,src,Panel.src,
      List.getElem?_eq_getElem h]

theorem outside (h : (word x).length ≤ i) : (src x).value i = 1 ∧
    (dst t x).value (atCol t i) = 1 := by
  have sz := size x
  have b : (t.p ++ pack t.n t.v (word x)).length ≤ atCol t i := by
    rw [(layout t).pos _ (by omega),size_eq];omega
  exact ⟨by simp [src,Panel.src,initial,List.getElem?_eq_none h],by simp [dst,initial,List.getElem?_eq_none b]⟩

theorem three (hi : 0 < i) (h : i < (word x).length) :
    (dst t x).seek (atCol t i) (2+(t.n+1)) = some t.p.length := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      rw [(layout t).pos _ (by decide),← span,show 2+(t.n+1) = t.n+2+1 by omega]
      unfold dst pack
      rw [← List.append_assoc];exact find_root t.root _ _
    | succ i =>
      have a : (dst t x).prior (atCol t (i+1+1)) = atCol t (i+1) := rfl
      have b : 1 < (src x).value (i+1) := x.property.2 _ (by omega) (by change _ < (word x).length;omega)
      rw [Layer.seek,a,dite_eq_left ((layout t).mono (by omega)),value t (by omega : i+1 < (word x).length),
        ite_eq_right (by omega)]
      exact ih (by omega) (by omega)

variable (l : word x < [1,3])
include l

theorem search (h : i < (word x).length) (hi : 1 < i) {z} (hz : 2 < z) :
    (dst t x).seek (atCol t i) (z+(t.n+1)) =
      ((src x).seek i z).map (atCol t) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a : (dst t x).prior (atCol t (i+1)) = atCol t i := by
      change atCol t (i+1)-1 = _
      rw [(layout t).pos _ (by omega),(layout t).pos _ (by omega)];omega
    have b : (src x).prior (i+1) = i := rfl
    have u : 1 < (src x).value i := x.property.2 _ (by omega) (by change _ < (word x).length;omega)
    rw [Layer.seek,Layer.seek.eq_1 (src x),a,b,dite_eq_left ((layout t).mono (by omega)),
      dite_eq_left (by omega),value t (by omega : i < (word x).length)]
    by_cases g : (src x).value i < z
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)];rfl
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    apply ih (by omega)
    by_contra! j
    have t : (src x).value 1 = 2 := second l (by omega)
    rw [show i = 1 by omega,t] at g;omega

theorem bottom (hi : 0 < i) :
    (dst t x).parent (atCol t i) =
      ((src x).parent i).map (atCol t) := by
  by_cases h : i < (word x).length
  · have u : 1 < (src x).value i := x.property.2 _ hi h
    by_cases g : (src x).value i = 2
    · rw [Layer.parent,value t h,g,three t hi h,show (src x).parent i = some 0 from two_parent g]
      rfl
    have b : 1 < i := by
      by_contra! j
      have t : (src x).value 1 = 2 := second l (by omega)
      rw [show i = 1 by omega,t] at g;contradiction
    rw [Layer.parent,Layer.parent,value t h]
    exact search t l h b (by omega)
  obtain ⟨a,b⟩ := outside t (le_of_not_gt h)
  rw [Layer.stop a.le,Layer.stop b.le];rfl

end Googology.Y.One.Tower
