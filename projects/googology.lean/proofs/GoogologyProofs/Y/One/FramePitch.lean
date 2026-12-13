import GoogologyProofs.Y.One.FrameSplit
import GoogologyProofs.Y.One.PitchStep

namespace Googology.Y.One.Level
open Spine Pitch Nest

variable {n d i j : ℕ} {s p : Spine.Word}

private theorem seek (b : j < i) (v : (initial s).value j = n+2)
    (high : ∀ r, j < r → r < i → n+4 ≤ (initial s).value r) :
    (initial s).seek i (n+4) = some j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Layer.seek,show (initial s).prior (i+1) = i from rfl,dite_eq_left (by omega)]
    rcases (show j ≤ i by omega).eq_or_lt with rfl|lt
    · rw [v,ite_eq_left (by omega)]
    · have := high _ lt (Nat.lt_succ_self _)
      rw [ite_eq_right (by omega)]
      exact ih lt fun r l u => high r l (by omega)

theorem frame (h : Above (n+2) s) :
    Frame (initial (pad n ++ ((n+2) :: s) ++ [n+4])) (pad n).length
      ((n+2) :: s).length 0 1 := by
  let w := pad n ++ ((n+2) :: s) ++ [n+4]
  let m := initial w
  let j := (pad n).length
  let i := j + ((n+2) :: s).length
  have len : w.length = i+1 := by simp [w,i,j,Nat.add_assoc]
  have pos : j < i := by simp [i]
  have sub : pad n ++ [n+2] <+: w := ⟨s ++ [n+4],by simp [w]⟩
  have root : m.value j = n+2 := by
    rw [show m.value j = _ from prefix_value_eq sub (by simp [j] : j < (pad n ++ [n+2]).length)]
    simp [j,initial]
  have last : m.value i = n+4 := by
    rw [show i = (pad n ++ ((n+2) :: s)).length from List.length_append.symm]
    simp [m,w,initial]
  have low : m.next.value j = 1 :=
    (prefix_difference sub (by simp [j] : j < (pad n ++ [n+2]).length)).trans (unit n)
  have high (r) (l : j < r) (u : r < i) : n+4 ≤ m.value r := by
    have a : pad n ++ ((n+2) :: s) <+: w := ⟨_,rfl⟩
    have b : r < (pad n ++ ((n+2) :: s)).length := by rw [List.length_append];exact u
    obtain ⟨k,rfl⟩ : ∃ k, r = (pad n).length+(k+1) := ⟨r-j-1,by unfold j at *;omega⟩
    have klt : k < s.length := by simp at b;omega
    have val : m.value ((pad n).length+(k+1)) = s[k] := by
      exact (prefix_value_eq a b).trans (by simp [initial,List.getElem?_append_right,
        List.getElem?_eq_getElem klt])
    rw [val]
    exact h _ (List.getElem_mem klt)
  have par : m.parent i = some j := by rw [Layer.parent,last];exact seek pos root high
  have cur : m.next.value i = 2 := by simp [Layer.next,par,last,root]
  have upper : m.next.parent i = some j := by
    rw [Layer.parent,Layer.seek,show m.next.prior i = j by simp [Layer.next,par],
      cur,low,dite_eq_left pos,ite_eq_left (by decide)]
  obtain ⟨ht,b,top⟩ := Period.tip upper (by rw [cur,low])
  have g : Sequence.Legal w := by
    have ok := Above.legal (n := n+1) (s := s ++ [n+4])
      (List.forall_mem_append.mpr ⟨fun x z => by have := h x z;omega,by simp⟩)
    simpa only [w,pad,List.append_assoc,List.cons_append,List.nil_append] using ok
  have anc : Anchored m i := anchored g len
  change Frame m j _ 0 1
  refine ⟨Nat.succ_pos _,anc.active pos.le (by omega),?_,?_,?_,?_,by simp [low],?_⟩
  · change (m.col i).height = 2
    unfold Layer.col at *
    rw [Layer.climb,par];exact congrArg Nat.succ ht
  · change (m.col i).parent 0 = j+0
    unfold Layer.col
    rw [Layer.climb,par];rfl
  · change (m.col i).parent 1 = j
    unfold Layer.col
    rw [Layer.climb,par];exact b
  · change m.roof i = 1
    unfold Layer.roof
    rw [Layer.climb,par];exact top
  intro r l u
  have hi := high r l u
  have live := anc.active u.le (by omega : 1 < m.value r)
  exact ⟨live,seek_floor l (anc.pos _ pos.le) (by omega : m.value j < m.value r) (m.edge _ 0 live)⟩

def tower (n : ℕ) (s : Spine.Word) : ℕ → Spine.Word
  | 0 => s
  | d+1 => s ++ (n+3) :: tower (n+1) (up 1 s) d

theorem chunks_eq (n : ℕ) (s : Spine.Word) (d) :
    chunks ((n+2) :: s) 1 d = (n+2) :: tower n s d := by
  have shift (w : Spine.Word) (k) : up 1 (chunks w 1 k) = chunks (up 1 w) 1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [chunks,chunks,show up 1 (chunks w 1 k ++ up ((k+1)*1) w) =
        up 1 (chunks w 1 k) ++ up 1 (up ((k+1)*1) w) from List.map_append,ih]
      simp [up,Function.comp_def,Nat.add_right_comm]
  have head (w : Spine.Word) (k) : chunks w 1 (k+1) = w ++ up 1 (chunks w 1 k) := by
    induction k with
    | zero => simp [chunks]
    | succ k ih =>
      conv => lhs; rw [chunks,ih]
      conv => rhs; rw [chunks]
      simp [up,List.append_assoc,Function.comp_def,Nat.add_assoc]
  induction d generalizing s n with
  | zero => rfl
  | succ d ih =>
    rw [head,shift,show up 1 ((n+2) :: s) = ((n+1)+2) :: up 1 s from rfl,ih,tower]
    rfl

theorem launch (h : Above (n+2) s) (d : ℕ) :
    (vm (n+1)).exec (s ++ [n+4]) d (tower n s d) := by
  have g := Above.legal (n := n+1) (s := s ++ [n+4])
    (List.forall_mem_append.mpr ⟨fun x z => by have := h x z;omega,by simp⟩)
  rw [pad,← List.append_assoc,show pad n ++ [n+2] ++ s = pad n ++ (n+2) :: s by simp] at g
  have r := instruction_eq (frame h) (by omega) g d
  rw [chunks_eq] at r
  refine .inr ⟨by rw [tip_end];omega,?_⟩
  simpa only [pad,List.append_assoc,List.cons_append,List.nil_append] using r

end Googology.Y.One.Level
