import GoogologyProofs.Y.One.Band

namespace Googology.Y.One.Band
open BM4 Ladder Batch Tower

def block (k n : ℕ) := [k+2,k+5] ++ List.replicate n (k+4)

theorem size (k n) : (block k n).length = n+2 := by simp [block]

theorem at_pos {k n i : ℕ} (l : i < n+2) :
    (block k n)[i]?.getD 1 = k+2+(if i = 0 then 0 else if i = 1 then 3 else 2) := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => simp [block,show i < n by omega]

theorem rooted (k n) : Rooted (block k n) (k+2) := by
  refine ⟨by omega,rfl,fun i a b => ?_⟩
  rw [size] at b
  rw [at_pos b];split_ifs <;> omega

variable {p : List ℕ} {k n : ℕ}
abbrev input (p : List ℕ) (k n : ℕ) := initial (p ++ block k (n+1))

theorem digit (p : List ℕ) (k n i : ℕ) (l : i ≤ n+2) :
    (input p k n).value (p.length+i) = k+2+(if i = 0 then 0 else if i = 1 then 3 else 2) := by
  simp only [input,initial,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact at_pos (by omega)

theorem hit (p : List ℕ) (k n i : ℕ) (u : 0 < i) (l : i ≤ n+2) :
    (input p k n).parent (p.length+i) = some p.length := by
  let m := input p k n
  have seek (b z : ℕ) (a : b ≤ n+2) (t : k+2 < z) (g : b = 0 ∨ z ≤ k+4) :
      m.seek (p.length+b+1) z = some p.length := by
    induction b with
    | zero =>
      have prior : m.prior (p.length+0+1) = p.length+0 := rfl
      rw [Layer.seek,prior,dite_eq_left (by omega),digit p k n 0 (by omega),ite_eq_left (by simp;omega)];rfl
    | succ b ih =>
      have prior : m.prior (p.length+(b+1)+1) = p.length+(b+1) := rfl
      have v : k+4 ≤ m.value (p.length+(b+1)) := by
        rw [digit p k n _ a,ite_eq_right (Nat.succ_ne_zero b)]
        split <;> omega
      rw [Layer.seek,prior,dite_eq_left (by omega),ite_eq_right (by omega)]
      exact ih (by omega) (by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt u)
  rw [Layer.parent,digit p k n _ l]
  simp only [Nat.succ_ne_zero,ite_false]
  by_cases z : b = 0
  · subst b;exact seek 0 _ (by omega) (by simp) (.inl rfl)
  rw [ite_eq_right (show b.succ ≠ 1 by omega)]
  exact seek b _ (by omega) (by omega) (by omega)

theorem column {m : Layer} {j i : ℕ} (root : (m.col j).height = 1) (cap : m.roof j = 1)
    (e : m.parent i = some j) (t : m.value i = m.value j + 2) :
    Twin (m.col i) j ∧ m.roof i = 1 := by
  have a : m.next.value j = 1 := by rw [← m.cap,root] at cap;exact cap
  have b : m.next.value i = 2 := by simp only [Layer.next,e,t];omega
  have f : m.next.parent i = some j := by
    have g : m.next.prior i = j := by simp [Layer.next,e]
    rw [Layer.parent,Layer.seek,g,dite_eq_left (Layer.hit e).1,b,a,ite_eq_left (by decide)]
  obtain ⟨ht,par,roof⟩ := Period.tip f (by omega)
  unfold Layer.col Layer.roof
  rw [Layer.climb,e]
  refine ⟨⟨congrArg Nat.succ ht,fun r h => ?_⟩,roof⟩
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · rfl
  · exact par

theorem shape (ctx : Context k p) (hw : Sequence.Legal (p ++ block k (n+1))) :
    let m := input p k n
    Fan (m.diagram (p.length+(n+2))) p.length (n+2) ∧
      ∀ i, i ≤ n+2 → m.roof (p.length+i) = if i = 1 then 2 else 1 := by
  let m := input p k n
  have b : (m.col p.length).height = 1 ∧ m.roof p.length = 1 := by
    have h := root_shape (rooted k (n+1)) ctx (u := []) (by simpa using hw)
    simpa [m,input] using h
  have base : m.value p.length = k+2 := digit p k n 0 (by omega)
  have twin (i) (a : 0 < i) (l : i ≤ n+2) :
      Twin (m.col (p.length+i)) p.length ∧ m.roof (p.length+i) = if i = 1 then 2 else 1 := by
    by_cases g : i = 1
    · subst i
      have s : Double.Shape m p.length k := by
        cases k with
        | zero =>
          have v : m.value (p.length+1) = 5 := digit p 0 n 1 l
          have q : Anchored m (p.length+(n+2)) := anchored hw (by rw [List.length_append,size];omega)
          obtain ⟨j,h⟩ := seek_hit q (i := p.length) (z := 2) (by omega) (by decide) base.ge
          have := Layer.seek_spec h
          exact Double.from_link base v rfl (by rw [Layer.parent,base];exact h) (by omega)
        | succ k =>
          obtain ⟨w,v,rfl,r⟩ := ctx
          have f := digit (w ++ v) (k+1) n 1 l
          change m.value _ = _ at f
          have e : m.parent (w ++ v).length = some w.length := by
            rw [Layer.parent,base];exact find_root r _ _
          have g : m.value w.length = k+2 := root_value r _ _
          exact Double.from_link (by omega) (by change m.value ((w ++ v).length+1) = k+1+2+3 at f;omega) rfl e (by omega)
      exact ⟨⟨s.ht,fun r h => by rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl;exact s.low;exact s.high⟩,s.top⟩
    rw [ite_eq_right g]
    exact column b.1 b.2 (hit p k n i a l) (by
      rw [base];exact (digit p k n i l).trans (by rw [ite_eq_right a.ne',ite_eq_right g]))
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Layer.diagram,read_tab (by omega)];exact b.1
  · intro i h l
    rw [Layer.diagram,read_tab (by omega)];exact (twin i h l).1
  · intro i l
    by_cases a : i = 0
    · subst i;exact b.2
    exact (twin i (by omega) l).2

end Googology.Y.One.Band
