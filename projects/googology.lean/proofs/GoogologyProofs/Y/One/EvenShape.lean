import GoogologyProofs.Y.One.PitchStep

namespace Googology.Y.One.Even
open Nest Tower Batch

abbrev body (k n : ℕ) := up k (row n)
abbrev input (p : Word) (k n : ℕ) := initial (p ++ body k n ++ [k+6+2*n])

theorem size (k n) : (body k n).length = n+3 := by simp [body,up,row]

theorem digit (k n i) (h : i ≤ n) : (body k n)[2+i]?.getD 1 = k+4+2*i := by
  rw [Nat.add_comm 2 i]
  simp [body,up,row,show i < n+1 by omega];omega

theorem rooted (k n) : Rooted (body k n) (k+2) := by
  refine ⟨by omega,by simp [body,up,row];omega,fun i a b => ?_⟩
  rw [size] at b
  rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | l
  · change k+2 < 5+k;omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [digit _ _ _ (by omega)];omega

variable {p : Word} {k n : ℕ}

theorem value (p k n i) (h : i < n+3) :
    (input p k n).value (p.length+i) = (body k n)[i]?.getD 1 := by
  have a : p.length+i < (p ++ body k n).length := by rw [List.length_append,size];omega
  simp only [input,initial,List.getElem?_append_left a,
    List.getElem?_append_right (Nat.le_add_right p.length i),Nat.add_sub_cancel_left]

theorem even_val (p k n i) (h : i ≤ n+1) :
    (input p k n).value (p.length+2+i) = k+4+2*i := by
  rcases h.lt_or_eq with a | rfl
  · rw [Nat.add_assoc,value _ _ _ _ (by omega),digit k n i (by omega)]
  · rw [show p.length+2+(n+1) = (p ++ body k n).length by rw [List.length_append,size];omega]
    simp [input,initial];omega

theorem bottom (p k n i) (h : i ≤ n+1) :
    (input p k n).parent (p.length+2+i) = some (if i = 0 then p.length else p.length+1+i) := by
  let t := input p k n
  have root : t.value p.length = k+2 := root_value (rooted k n) _ _
  have five : t.value (p.length+1) = 5+k := value p k n 1 (by omega)
  rw [Layer.parent,even_val _ _ _ _ h]
  cases i with
  | zero =>
    have q : t.prior (p.length+2+0) = p.length+1 := rfl
    have u : t.prior (p.length+1) = p.length := rfl
    rw [Layer.seek,q,dite_eq_left (by omega),five,ite_eq_right (by omega),Layer.seek,
      u,dite_eq_left (by omega),root,ite_eq_left (by omega),ite_eq_left rfl]
  | succ i =>
    have q : t.prior (p.length+2+(i+1)) = p.length+2+i := rfl
    rw [Layer.seek,q,dite_eq_left (by omega),even_val p k n i (by omega),
      ite_eq_left (by omega),ite_eq_right (by omega)]
    congr 1;omega

theorem difference (p k n i) (h : i ≤ n+1) :
    (input p k n).next.value (p.length+2+i) = 2 := by
  have e := bottom p k n i h
  have base : (input p k n).value p.length = k+2 := root_value (rooted k n) _ _
  simp only [Layer.next,e,even_val p k n i h]
  cases i with
  | zero => rw [ite_eq_left rfl,base];omega
  | succ i =>
    rw [ite_eq_right (by omega),show p.length+1+(i+1) = p.length+2+i by omega,even_val _ _ _ _ (by omega)]
    omega

theorem upper (ctx : Context k p) (hw : Sequence.Legal (p ++ body k n ++ [k+6+2*n]))
    (i) (h : i ≤ n+1) : (input p k n).next.parent (p.length+2+i) = some p.length := by
  let t := input p k n
  obtain ⟨ht,cap⟩ := root_shape (rooted k n) ctx hw
  have a : t.next.value p.length = 1 := by rw [← Layer.cap,ht] at cap;exact cap
  rw [Layer.parent,difference _ _ _ _ h]
  induction i with
  | zero =>
    have prev : t.next.prior (p.length+2+0) = p.length := by simp [t,Layer.next,bottom p k n 0 (by omega)]
    rw [Layer.seek,prev,dite_eq_left (by omega),a,ite_eq_left (by decide)]
  | succ i ih =>
    have prev : t.next.prior (p.length+2+(i+1)) = p.length+2+i := by
      simp [t,Layer.next,bottom p k n (i+1) h];omega
    rw [Layer.seek,prev,dite_eq_left (by omega),difference p k n i (by omega),ite_eq_right (by decide)]
    exact ih (by omega)

theorem frame (ctx : Context k p) (hw : Sequence.Legal (p ++ body k n ++ [k+6+2*n])) :
    Pitch.Frame (input p k n) p.length (body k n).length (n+2) (3+2*n) := by
  let t := input p k n
  obtain ⟨ht,cap⟩ := root_shape (rooted k n) ctx hw
  have a : t.next.value p.length = 1 := by rw [← Layer.cap,ht] at cap;exact cap
  have e := bottom p k n (n+1) le_rfl
  rw [ite_eq_right (by omega)] at e
  have z := upper ctx hw (n+1) le_rfl
  obtain ⟨top,par,roof⟩ := Period.tip z (by rw [difference _ _ _ _ le_rfl,a])
  have col : (t.col (p.length+2+(n+1))).height = 2 ∧
      (t.col (p.length+2+(n+1))).parent 0 = p.length+(n+2) ∧
      (t.col (p.length+2+(n+1))).parent 1 = p.length ∧ t.roof (p.length+2+(n+1)) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,e]
    exact ⟨congrArg Nat.succ top,show p.length+1+(n+1) = p.length+(n+2) by omega,par,roof⟩
  rw [size,show n+3 = 2+(n+1) by omega]
  rw [Nat.add_assoc] at col
  refine ⟨by omega,by rw [ht];decide,col.1,col.2.1,col.2.2.1,col.2.2.2,?_,?_⟩
  · have base : t.value p.length = k+2 := root_value (rooted k n) _ _
    rw [show p.length+(n+2) = p.length+2+n by omega,even_val _ _ _ _ (by omega),base,a]
    omega
  · intro i l u
    rcases (show i = p.length+1 ∨ p.length+2 ≤ i by omega) with rfl | h
    · have b : t.value p.length = k+2 := root_value (rooted k n) _ _
      have f : t.value (p.length+1) = 5+k := value p k n 1 (by omega)
      have e : t.parent (p.length+1) = some p.length := by
        have q : t.prior (p.length+1) = p.length := rfl
        rw [Layer.parent,Layer.seek,q,dite_eq_left (by omega),b,f,ite_eq_left (by omega)]
      unfold Layer.col
      rw [Layer.climb,e];exact ⟨Nat.succ_pos _,le_rfl⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Layer.col
    rw [Layer.climb,bottom p k n i (by omega)]
    refine ⟨Nat.succ_pos _,?_⟩
    change p.length ≤ if i = 0 then p.length else p.length+1+i
    split <;> omega

end Googology.Y.One.Even
