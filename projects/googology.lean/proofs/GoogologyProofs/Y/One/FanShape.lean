import GoogologyProofs.Y.One.FanEntry

namespace Googology.Y.One.Fan
open Nest

def body (z i n : ℕ) := [z] ++ List.replicate n (z+i+4)

def seed (z i k : ℕ) := if k = 0 then 1 else if k = 1 then i+2 else z

variable {z i n : ℕ} {p : Word}

theorem triple {m : Layer} {j k : ℕ} (a : At m j (i+2)) (e : m.parent k = some j)
    (b : m.value k = m.value j + i + 4) :
    Full (m.col k) j 3 ∧ m.roof k = 1 := by
  have h := (Layer.hit e).1
  have x : m.next.value k = i+4 := by simp only [Layer.next,e,b];omega
  have g : m.next.parent k = some j := by
    have prior : m.next.prior k = j := by simp [Layer.next,e]
    rw [Layer.parent,Layer.seek,prior,dite_eq_left h,x,a.gap,ite_eq_left (by omega)]
  have y : m.next.next.value k = 2 := by
    rw [Layer.next];simp only [g,x,a.gap];omega
  have u : m.next.next.value j = 1 := by
    have c := a.cap
    rw [← Layer.cap,a.ht] at c;exact c
  have c : m.next.next.parent k = some j := by
    have prior : m.next.next.prior k = j := by rw [Layer.next];simp [g]
    rw [Layer.parent,Layer.seek,prior,dite_eq_left h,y,u,ite_eq_left (by decide)]
  obtain ⟨ht,par,cap⟩ := Period.tip c (by rw [y,u])
  unfold Layer.col Layer.roof
  rw [Layer.climb,e,Layer.climb,g]
  refine ⟨⟨congrArg Nat.succ (congrArg Nat.succ ht),fun r l => ?_⟩,cap⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · rfl
  · rfl
  · exact par

theorem size (z i n) : (body z i n).length = n+1 := by simp [body]

theorem snoc (z i n) : body z i (n+1) = body z i n ++ [z+i+4] := by
  rw [body,body,List.replicate_succ',List.append_assoc]

theorem shape (pos : 0 < z) (a : At (initial (p ++ body z i (n+1))) p.length (i+2)) :
    Shape (initial (p ++ body z i (n+1))) p.length (n+1) 2 (seed z i) := by
  let m := initial (p ++ body z i (n+1))
  let j := p.length
  have x : m.value j = z := by simp [m,initial,body,j]
  have y (l) (u : 0 < l) (g : l ≤ n+1) : m.value (j+l) = z+i+4 := by
    have len : l-1 < (List.replicate (n+1) (z+i+4)).length := by simp;omega
    cases l with
    | zero => omega
    | succ l =>
      simp only [Nat.succ_sub_one] at len
      simp only [m,initial,j,List.getElem?_append_right (Nat.le_add_right p.length (l+1)),Nat.add_sub_cancel_left]
      simp [body,List.getElem?_eq_getElem len]
  refine ⟨by omega,a.ht.ge,?_,?_⟩
  · intro r l
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact x
    · exact a.gap
    · have c := a.cap
      rw [← Layer.cap,a.ht] at c;exact c
  intro l u g
  have e : m.parent (j+l) = some j := by
    rw [Layer.parent,y l u g]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [← Nat.add_assoc]
    refine Scope.skip (m := m) (fun _ => rfl) (by omega) ?_
    intro b lo hi
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lo.le
    exact (y l (by omega) (by omega)).ge
  exact triple a e (by rw [y _ u g,x])

theorem step (pos : 0 < z) (a : At (initial (p ++ body z i (n+1))) p.length (i+2))
    (hw : Sequence.Legal (p ++ body z i (n+1))) (d) :
    instruction (p ++ body z i (n+1)) d = some (p ++ groups (seed z i) 2 n d) := by
  have c := shape pos a
  rw [snoc,← List.append_assoc] at c hw ⊢
  exact instruction_eq (size _ _ _) c (by omega) hw d

end Googology.Y.One.Fan
