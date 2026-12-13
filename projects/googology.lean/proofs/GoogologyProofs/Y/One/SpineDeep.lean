import GoogologyProofs.Y.One.SpineBlock

namespace Googology.Y.One.Spine

variable {v w p t : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n k : ℕ}

theorem last_three (h : 3 ∈ t) : ∃ q u : Word, t = q ++ 3 :: u ∧ 3 ∉ u := by
  induction t using List.reverseRecOn with
  | nil => simp at h
  | append_singleton t a ih =>
    by_cases e : a = 3
    · exact ⟨t,[],by rw [e],by simp⟩
    obtain ⟨q,u,rfl,g⟩ := ih (by simpa [Ne.symm e] using h)
    exact ⟨q,u ++ [a],by simp,by simp [g,Ne.symm e]⟩

theorem single_after (g : Node (p ++ 3 :: t ++ [4])) (l : 2 ∉ t) (u : 3 ∉ t) :
    Plain (p ++ 3 :: t ++ [4]) := by
  refine ⟨p,3,t,by decide,?_,rfl⟩
  intro a h
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp h
  have eq : p ++ 3 :: t ++ [4] = (p ++ [3]) ++ t ++ [4] := by simp
  have e := g.single.2 (p.length+1+j) (by omega) (by simp;omega)
  have k : 1 < t[j] := by
    simp only [initial,eq,List.getElem?_append_left (show p.length+1+j <
      ((p ++ [3]) ++ t).length by simp;omega),
      List.getElem?_append_right (show (p ++ [3]).length ≤ p.length+1+j by simp)] at e
    simpa [List.getElem?_eq_getElem b] using e
  have a : t[j] ≠ 2 := fun id => l (id ▸ List.getElem_mem b)
  have c : t[j] ≠ 3 := fun id => u (id ▸ List.getElem_mem b)
  omega

theorem no_three (g : Node (p ++ t ++ [4])) (l : 2 ∉ t) (h : ¬Plain (p ++ t ++ [4])) :
    3 ∉ t := by
  intro mem
  obtain ⟨q,u,rfl,f⟩ := last_three mem
  rw [← List.append_assoc] at g h
  exact h (single_after g (fun e => l (by simp [e])) f)

theorem four_form (g : Node (p ++ [4])) (h : ¬Plain (p ++ [4])) (seen : 2 ∈ p) :
    ∃ q t : Word, p = q ++ (2 :: t) ∧ ∀ a ∈ t, 3 < a := by
  obtain ⟨q,t,rfl,l⟩ := last_two seen
  have eq : q ++ 2 :: t = (q ++ [2]) ++ t := by simp
  have u : 3 ∉ t := no_three (p := q ++ [2]) (by rwa [← eq]) l (by rwa [← eq])
  refine ⟨q,t,rfl,?_⟩
  intro a mem
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp mem
  have e := g.single.2 (q.length+1+j) (by omega) (by simp;omega)
  have k : 1 < t[j] := by
    simp only [initial,eq,List.getElem?_append_left (show q.length+1+j <
      ((q ++ [2]) ++ t).length by simp;omega),
      List.getElem?_append_right (show (q ++ [2]).length ≤ q.length+1+j by simp)] at e
    simpa [List.getElem?_eq_getElem b] using e
  have a : t[j] ≠ 2 := fun id => l (id ▸ List.getElem_mem b)
  have c : t[j] ≠ 3 := fun id => u (id ▸ List.getElem_mem b)
  omega

def Deep (w : Word) := ¬Plain w ∧ ∃ (p : Word) (a : ℕ), 4 < a ∧ w = p ++ [a]

theorem lower_end (g : Node w) (h : ¬Plain w) (nd : ¬Deep w)
    (seen : 2 ∈ w.dropLast) : ∃ p : Word, w = p ++ [4] := by
  cases w using List.reverseRecOn with
  | nil => exact (g.single.1 rfl).elim
  | append_singleton p a =>
    have l := g.high
    simp [High,initial] at l
    have hi : ¬4 < a := fun e => nd ⟨h,p,a,e,rfl⟩
    have ne : a ≠ 3 := by
      rintro rfl
      rw [List.dropLast_concat] at seen
      exact h (plain_three g seen)
    exact ⟨p,by rw [show a = 4 by omega]⟩

theorem below_deep (g : Node w) (e : machine.Step v w) (nd : ¬Deep w)
    (seen : 2 ∈ w.dropLast) (bd : Bounded k (track w)) :
    Bounded k (track v) ∧ score k 0 (track v) ≤ score k 0 (track w) ∧
      (¬Plain w → score k 0 (track v) < score k 0 (track w)) := by
  by_cases pl : Plain w
  · have a := pl.pays g (r := score k 0 (track w)) ⟨bd,le_rfl⟩ e
    exact ⟨a.1,a.2,fun f => (f pl).elim⟩
  obtain ⟨p,rfl⟩ := lower_end g pl nd seen
  rw [List.dropLast_concat] at seen
  obtain ⟨q,t,rfl,hi⟩ := four_form g pl seen
  have z := four_decreases g hi bd e
  exact ⟨z.1,z.2.le,fun _ => z.2⟩

end Googology.Y.One.Spine
