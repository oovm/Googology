import GoogologyProofs.Y.One.SharedRoot

namespace Googology.Y.One.SharedRoot
open Spine

variable {m : Layer} {j i w k a : ℕ}

private theorem spoke (edge : m.parent i = some j) (root : m.value j = 1)
    (top : m.value i = 3) :
    (m.col i).height = 1 ∧ (m.col i).parent 0 = j ∧ m.roof i = 2 := by
  have blank : m.next.value j = 0 := by simp [Layer.next,Layer.stop root.le]
  have fix : m.next.prior j = j := by simp [Layer.next,Layer.stop root.le]
  have back : m.next.prior i = j := by simp [Layer.next,edge]
  have stop : m.next.parent i = none := by
    rw [Layer.parent,Layer.seek,back,dite_eq_left (Layer.hit edge).1,blank,
      ite_eq_right (by omega),Layer.seek,fix,dite_eq_right (lt_irrefl _)]
  unfold Layer.col Layer.roof
  rw [Layer.climb,edge]
  simp only
  rw [Layer.climb,stop]
  exact ⟨rfl,rfl,by simp [Layer.next,edge,root,top]⟩

private theorem same (prev : ∀ t, m.prior t = t-1) (lo : 0 < m.value j)
    (hi : m.value j < a) (flat : ∀ t, 0 < t → t ≤ w → m.value (j+t) = a)
    (p : 0 < k) (l : k ≤ w) : m.parent (j+k) = some j := by
  rw [Layer.parent,flat _ p l]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Layer.seek,prev,dite_eq_left (by omega),show j+(k+1)-1 = j+k by omega]
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · rw [Nat.add_zero,ite_eq_left ⟨lo,hi⟩]
    · rw [ite_eq_right (by rw [flat _ pos (by omega)];omega)]
      exact ih pos (by omega)

def threes (w : ℕ) := 1 :: List.replicate w 3
def fives (w : ℕ) := List.replicate w 5

theorem three_frame (p : 0 < w) : Frame (initial (threes w)) 0 w := by
  let m := initial (threes w)
  have x : m.value 0 = 1 := rfl
  have flat (t) (u : 0 < t) (l : t ≤ w) : m.value (0+t) = 3 := by
    cases t with
    | zero => omega
    | succ t => simp [m,initial,threes,show t < w by omega]
  have f (t) (u : 0 < t) (l : t ≤ w) :=
    spoke (same (m := m) (fun _ => rfl) (by rw [x];decide : 0 < m.value 0)
      (by rw [x];decide) flat u l) x (flat t u l)
  have b : (m.col 0).height = 0 ∧ m.roof 0 = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,Layer.stop x.le];exact ⟨rfl,x⟩
  refine ⟨p,b.1,b.2,by decide,rfl,fun t u l => (f t u l).1,?_,fun t u l => (f t u l).2.2⟩
  intro t u l r hr
  rw [Nat.eq_zero_of_le_zero hr];exact (f t u l).2.1

theorem five_frame (p : 0 < w) : Frame (initial (1 :: 2 :: fives w)) 1 w := by
  let m := initial (1 :: 2 :: fives w)
  have one : m.value 0 = 1 := rfl
  have two : m.value 1 = 2 := rfl
  have e : m.parent 1 = some 0 := by
    rw [Layer.parent,Layer.seek,show m.prior 1 = 0 from rfl,dite_eq_left (by decide),
      one,two,ite_eq_left (by decide)]
  have b := Period.tip e (by rw [one,two])
  have x : m.next.value 1 = 1 := by simp [Layer.next,e,one,two]
  have flat (t) (u : 0 < t) (l : t ≤ w) : m.value (1+t) = 5 := by
    cases t with
    | zero => omega
    | succ t => simp [m,initial,fives,Nat.add_comm 1,show t < w by omega]
  have f (t) (u : 0 < t) (l : t ≤ w) :
      (m.col (1+t)).height = 2 ∧ (∀ r ≤ 1, (m.col (1+t)).parent r = 1) ∧
        m.roof (1+t) = 2 := by
    have a := same (m := m) (fun _ => rfl) (by rw [two];decide : 0 < m.value 1)
      (by rw [two];decide) flat u l
    have v : m.next.value (1+t) = 3 := by simp [Layer.next,a,flat t u l,two]
    have y : m.next.parent (1+t) = some 1 := by
      have eq : m.next.prior (1+t) = 1 := by simp [Layer.next,a]
      rw [Layer.parent,Layer.seek,eq,dite_eq_left (by omega),x,v,ite_eq_left (by decide)]
    obtain ⟨ht,par,roof⟩ := spoke y x v
    unfold Layer.col Layer.roof
    rw [Layer.climb,a]
    refine ⟨congrArg (·+1) ht,?_,roof⟩
    intro r hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · rfl
    · exact par
  exact ⟨p,b.1,b.2.2,le_rfl,rfl,fun t u l => (f t u l).1,
    fun t u l => (f t u l).2.1,fun t u l => (f t u l).2.2⟩

theorem three (w d : ℕ) : instruction (threes (w+1)) d = some (rows 0 (w+1) d) := by
  have g : Sequence.Legal (threes (w+1)) := by simp [threes,Sequence.Legal]
  apply (three_frame (Nat.succ_pos w)).output g (by simp [threes])
    (by simp [initial,threes]) d

theorem five (w d : ℕ) : instruction (1 :: 2 :: fives (w+1)) d =
    some (1 :: rows 1 (w+1) d) := by
  have g : Sequence.Legal (1 :: 2 :: fives (w+1)) := by simp [fives,Sequence.Legal]
  apply (five_frame (Nat.succ_pos w)).output g (by simp [fives];omega)
    (by simp [initial,fives,Nat.add_comm 1]) d

theorem shift (w d : ℕ) : rows 0 (w+1) (d+1) = threes w ++ rows 1 (w+1) d := by
  have p : 0 < w+1 := Nat.succ_pos _
  rw [rows,Nat.succ_mul,Nat.add_comm (d*(w+1)),List.range_add,List.map_append,List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [List.range_succ_eq_map,List.map_cons,List.map_map,threes]
    refine congrArg₂ List.cons (by simp [digit]) ?_
    apply List.ext_getElem
    · simp
    intro i a b
    have l : i+1 < w+1 := by simp at b;omega
    rw [List.getElem_map,List.getElem_range,List.getElem_replicate]
    simp [digit,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l]
  · apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,digit,Nat.add_comm (w+1) t,Nat.add_mod_right,
      Nat.add_div_right _ p,Nat.zero_add,Nat.add_comm 1]

end Googology.Y.One.SharedRoot
