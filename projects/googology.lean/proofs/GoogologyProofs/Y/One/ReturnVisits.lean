import GoogologyProofs.Y.One.ReturnView

namespace Googology.Y.One.Address
open Spine

variable {s t : Word} {m n : ℕ}

theorem smaller (h : Tail s) (p : Suffix.machine.Steps t s) : Tail t ∧ t < s := by
  have one {u v : Word} (a : Tail u) (e : Suffix.machine.Step v u) : Tail v ∧ v < u := by
    obtain ⟨d,⟨rfl,_⟩|⟨big,run⟩⟩ := e
    · refine ⟨fun y hy => a y (List.mem_append_left _ hy),?_⟩
      exact lt_of_le_of_ne (prefix_le (List.prefix_append _ _)) (by
        intro eq;have := congrArg List.length eq;simp at this)
    obtain ⟨z,g,f,_⟩ := Suffix.exposed a big d
    obtain rfl := SharedRoot.unique big (s := u) (.inr ⟨big,run⟩) (.inr ⟨big,f⟩)
    have l := step_lt a.legal (show raw.Step (1 :: 2 :: v) (1 :: 2 :: u) from
      ⟨d,by simp,run⟩)
    exact ⟨g,by simpa [List.cons_lt_cons_iff] using l⟩
  induction p with
  | single e => exact one h e
  | tail _ e ih =>
    obtain ⟨a,l⟩ := one h e
    obtain ⟨b,r⟩ := ih a
    exact ⟨b,r.trans l⟩

def address (s : Word) (i : Fin m) : Option (Fin m) :=
  match e : (initial (1 :: 2 :: s)).parent (1+i.val) with
  | none => none
  | some p => some ⟨p,by have := (Layer.hit e).1;omega⟩

theorem address_eq (s : Word) (i : Fin m) :
    (address s i).map Fin.val = (initial (1 :: 2 :: s)).parent (1+i.val) := by
  unfold address
  split <;> simp_all

theorem inject (h : Tail s) (e : args s = args t) (len : (args s).length = m)
    (a : address (m := m) s = address t) : s = t := by
  have l : s.length+1 = m := by simpa [args,Pitch.decode] using len
  have r : t.length+1 = m := by rw [e] at len;simpa [args,Pitch.decode] using len
  apply reconstruct h e
  apply List.ext_getElem
  · simp [links,l,r]
  intro i hi _
  have b : i < m := by simpa [links,l] using hi
  have same := congrArg (Option.map Fin.val) (congrFun a ⟨i,b⟩)
  rw [address_eq,address_eq] at same
  simp only [links,List.getElem_map,List.getElem_range]
  exact same

/-- Visits need not be consecutive. Between two visits the VM may
perform an arbitrary nonempty sequence of native suffix instructions. -/
theorem visits (w : Word) (x : Fin n → Word) (live : ∀ i, Tail (x i))
    (read : ∀ i, args (x i) = w)
    (later : ∀ i k, i < k → Suffix.machine.Steps (x k) (x i)) :
    n ≤ (w.length+1)^w.length := by
  let f := fun i => address (m := w.length) (x i)
  have inj : Function.Injective f := by
    intro i k a
    have eq := inject (live i) ((read i).trans (read k).symm) (congrArg List.length (read i)) a
    rcases lt_trichotomy i k with l|e|l
    · exact ((smaller (live i) (later i k l)).2.ne eq.symm).elim
    · exact e
    · exact ((smaller (live k) (later k i l)).2.ne eq).elim
  have c := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun] using c

end Googology.Y.One.Address
