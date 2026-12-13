import GoogologyProofs.Y.One.SpineDescent

namespace Googology.Y.One.Spine

variable {w v u p : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

theorem last_two (e : 2 ∈ p) : ∃ q t : Word, p = q ++ (2 :: t) ∧ 2 ∉ t := by
  induction p using List.reverseRecOn with
  | nil => simp at e
  | append_singleton l a ih =>
    by_cases h : a = 2
    · exact ⟨l,[],by rw [h],by simp⟩
    obtain ⟨q,t,rfl,f⟩ := ih (by simpa [Ne.symm h] using e)
    exact ⟨q,t ++ [a],by simp,by simp [f,Ne.symm h]⟩

theorem plain_three (g : Node (p ++ [3])) (e : 2 ∈ p) : Plain (p ++ [3]) := by
  obtain ⟨q,t,rfl,f⟩ := last_two e
  refine ⟨q,2,t,by decide,?_,rfl⟩
  intro a h
  obtain ⟨j,u,rfl⟩ := List.mem_iff_getElem.mp h
  have eq : q ++ 2 :: t ++ [3] = (q ++ [2]) ++ t ++ [3] := by simp
  have l := g.single.2 (q.length+1+j) (by omega) (by simp;omega)
  have k : 1 < t[j] := by
    simp only [initial,eq,List.getElem?_append_left (show q.length+1+j <
      ((q ++ [2]) ++ t).length by simp;omega),
      List.getElem?_append_right (show (q ++ [2]).length ≤ q.length+1+j by simp)]
      at l
    simpa [List.getElem?_eq_getElem u] using l
  have ne : t[j] ≠ 2 := fun id => f (id ▸ List.getElem_mem u)
  omega

theorem Node.keeps (g : Node w) (e : machine.Step v w) : w.dropLast <+: v.dropLast := by
  obtain ⟨⟨d,_⟩,_,_,_,rfl⟩ := e
  rw [List.dropLast_concat,← zero g.std g.active]
  exact nested g.std g.active (Nat.zero_le _)

theorem Node.leaves_two (g : Node (p ++ [3])) (e : machine.Step v (p ++ [3])) :
    2 ∈ v.dropLast := by
  obtain ⟨⟨d,_⟩,l,_,_,rfl⟩ := e
  rw [List.dropLast_concat]
  have a : p ++ [2] <+: read (p ++ [3]) d := by
    rw [← one (a := 2) g.std (by decide)]
    exact nested g.std g.active l
  exact a.mem (by simp)

def Hard (w : Word) := ¬ Plain w ∧ ∃ (q : Word) (a : ℕ), 3 < a ∧ w = q ++ [a]

theorem Trace.hard (t : Trace x i b) (z : x 0 = [1,n+3]) (m : ℕ) :
    ∃ j ≥ m, Hard (x j) := by
  have split (r : ℕ) (h : ¬ Plain (x (r+1))) :
      Hard (x (r+1)) ∨ (2 ∉ (x (r+1)).dropLast ∧ 2 ∈ (x (r+2)).dropLast) := by
    have g := t.node z (r+1)
    have e := t.step (r+1)
    obtain ⟨_,l,_,eq⟩ := t r
    by_cases k : 3 < b r
    · exact .inl ⟨h,_,_,k,eq⟩
    rw [show b r = 3 by omega] at eq
    rw [eq] at g h e ⊢
    rw [List.dropLast_concat]
    exact .inr ⟨fun q => h (plain_three g q),g.leaves_two e⟩
  obtain ⟨r,l,h⟩ := t.nonplain z (m+1)
  cases r with
  | zero => omega
  | succ r =>
    rcases split r h with hard|⟨_,two⟩
    · exact ⟨r+1,by omega,hard⟩
    obtain ⟨s,u,v⟩ := t.nonplain z (r+2)
    have keep (a : ℕ) (k : r+2 ≤ a) : 2 ∈ (x a).dropLast := by
      induction a, k using Nat.le_induction with
      | base => exact two
      | succ a _ ih => exact (t.prefix z a).mem ih
    cases s with
    | zero => omega
    | succ s =>
      exact ⟨s+1,by omega,(split s v).resolve_right fun j => j.1 (keep _ u)⟩

end Googology.Y.One.Spine
