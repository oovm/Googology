import GoogologyProofs.Y.One.Ladder

namespace Googology.Y.One.Ladder
open BM4

def m := initial [1,3,2,5,4]
def tape (d) := BM4.expand (m.diagram 4) d
def cap (i) := m.roof (origin 4 2 i)
def output (d) := terminal m 4 d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem shape : (m.col 2).height = 1 ∧ m.roof 2 = 1 ∧ Twin (m.col 3) 2 ∧
    m.roof 3 = 2 ∧ Twin (m.col 4) 2 ∧ m.roof 4 = 1 := by
  have link (i) (h : i = 3 ∨ i = 4) : Twin (m.col i) 2 := by
    rcases h with rfl | rfl <;> refine ⟨by decide +kernel,fun r hr => ?_⟩ <;>
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,link 3 (.inl rfl),by decide +kernel,
    link 4 (.inr rfl),by decide +kernel⟩

theorem root (d) : (output d).root = 2 := by
  obtain ⟨_,_,_,_,h,_⟩ := shape
  simp [output,terminal,h.1,h.2 1 (by decide)]

theorem pair (d k : ℕ) (l : k < d) : PairAt (tape d) (4+k*2) := by
  obtain ⟨b,_,mid,_,t,_⟩ := shape
  exact pairs (s := m.diagram 4) (j := 2) (tab_length _ _)
    (by rw [Layer.diagram,read_tab (by decide)];exact b)
    (by rw [Layer.diagram,read_tab (by decide)];exact mid)
    (by rw [Layer.diagram,read_tab (by decide)];exact t) d k l

theorem caps (k : ℕ) : cap (4+k*2) = 1 ∧ cap (4+k*2+1) = 2 := by
  obtain ⟨_,a,_,b,_⟩ := shape
  have f : origin 4 2 (4+k*2) = 2 := by unfold origin;split <;> omega
  have g : origin 4 2 (4+k*2+1) = 3 := by unfold origin;split <;> omega
  rw [cap,cap,f,g];exact ⟨a,b⟩

theorem value (d i) : (output d).value i = integrate (tape d) cap i 0 := by
  change integrate (tape d) (fun l => m.roof (origin 4 (output d).root l)) i 0 = _
  rw [root];rfl

theorem correct_at (d) : Correct m 4 d (output d) := by
  obtain ⟨_,_,_,_,h,r⟩ := shape
  exact terminal_correct (anchored (w := [1,3,2,5,4]) (by simp [Sequence.Legal]) rfl)
    (by rw [h.1];decide) r

theorem even (d k) (h : k ≤ d) : integrate (tape d) cap (2+k*2) 0 = 2+k := by
  induction k with
  | zero => rw [← value,(correct_at d).before _ (by decide)];rfl
  | succ k ih =>
    obtain ⟨ht,p,_⟩ := pair d k h
    rw [show 2+(k+1)*2 = 4+k*2 by omega,integrate,dite_eq_left (by constructor <;> omega),
      p,integrate,dite_eq_right (by intro t;omega),(caps k).1,show 4+k*2-2 = 2+k*2 by omega,ih (by omega)]
    omega

theorem odd (d k) (h : k ≤ d) : integrate (tape d) cap (2+k*2+1) 0 = 5+k := by
  cases k with
  | zero => rw [← value,(correct_at d).before _ (by decide)];rfl
  | succ k =>
    obtain ⟨ht,_,u,q⟩ := pair d k h
    have e := even d (k+1) h
    rw [show 2+(k+1)*2 = 4+k*2 by omega] at e ⊢
    have a := q 0 (by decide)
    have b := q 1 (by decide)
    rw [integrate,dite_eq_left (by constructor <;> omega),a,e,show 0+1 = (1 : ℕ) by rfl,
      integrate,dite_eq_left (by constructor <;> omega),b,
      integrate,dite_eq_right (by intro t;omega),integrate,dite_eq_right (by intro t;omega),
      (caps k).1,(caps k).2]
    omega

def digit (i : ℕ) := if i%2 = 0 then 2+i/2 else 5+i/2
def branch (d : ℕ) := [1,3] ++ (List.range (2+d*2)).map digit

theorem instruction_eq (d : ℕ) : instruction [1,3,2,5,4] d = some (branch d) := by
  obtain ⟨_,_,_,_,h,r⟩ := shape
  change (resolve m 4 d).map (emit 4 d) = _
  rw [resolve,dite_eq_left (by rw [h.1];decide),ite_eq_left r,Option.map_some]
  apply congrArg some
  change emit 4 d (output d) = _
  rw [emit,root]
  unfold branch
  apply List.ext_getElem
  · simp;omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases small : i < 2
  · rw [(correct_at d).before _ (by omega),List.getElem_append_left (by exact small)]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  rw [List.getElem_append_right (by simp),List.getElem_map,List.getElem_range,value]
  simp only [List.length_map,List.length_range] at hi
  simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel_left]
  rcases (show k = k/2*2 ∨ k = k/2*2+1 by omega) with a | a
  · have e := even d (k/2) (by omega)
    rw [← a] at e
    rw [e,digit,ite_eq_left (by omega)]
  · have e := odd d (k/2) (by omega)
    rw [Nat.add_assoc,← a] at e
    rw [e,digit,ite_eq_right (by omega)]

end Googology.Y.One.Ladder
