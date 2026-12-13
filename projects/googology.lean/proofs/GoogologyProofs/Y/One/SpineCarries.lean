import GoogologyProofs.Y.One.SpineSynchronize

namespace Googology.Y.One.Spine.Insert
open Prime (copies copies_succ)

variable {p u s : Word} {a : ℕ}

/-- The lower-level obligation must hold after every admissible insertion. -/
def Closes (p : Word) (a : ℕ) := ∀ u : Word, (∀ x ∈ u, a ≤ x) →
  Ready (p ++ u) → Standard (p ++ u ++ [a]) → Ready (p ++ u ++ [a])

def Carries (p : Word) (a : ℕ) (s : Word) := ∀ u : Word, (∀ x ∈ u, a ≤ x) →
  Ready (p ++ u) → Standard (p ++ u ++ a :: s) → Ready (p ++ u ++ a :: s)

theorem Carries.repeat (f : Carries p a s) (pos : 0 < a) (h : ∀ x ∈ s, a < x)
    (ins : ∀ x ∈ u, a ≤ x) (r : Ready (p ++ u)) (d : ℕ)
    (g : Standard (p ++ u ++ copies (a :: s) d)) : Ready (p ++ u ++ copies (a :: s) d) := by
  induction d with
  | zero => exact f u ins r g
  | succ d ih =>
    rw [copies_succ,← List.append_assoc] at g ⊢
    have t := prefix_standard g (show p ++ u ++ copies (a :: s) d <+: _ from ⟨_,rfl⟩)
    have high : ∀ x ∈ a :: s, a-1 < x :=
      List.forall_mem_cons.mpr ⟨by omega,fun x m => by have := h x m;omega⟩
    have more : ∀ x ∈ u ++ copies (a :: s) d, a ≤ x :=
      List.forall_mem_append.mpr ⟨ins,fun x m => by have := many_above high d x m;omega⟩
    have z := ih t
    rw [List.append_assoc p u] at z g ⊢
    exact f _ more z g

theorem Carries.close (f : Carries p a s) (pos : 0 < a) (h : ∀ x ∈ s, a < x)
    (ins : ∀ x ∈ u, a ≤ x) (r : Ready (p ++ u))
    (g : Standard (p ++ u ++ (a :: s) ++ [a+1])) : Ready (p ++ u ++ (a :: s) ++ [a+1]) := by
  apply (ready_iff g).mpr
  constructor
  rintro y ⟨d,_,e⟩
  have k : instruction (p ++ u ++ (a :: s) ++ [a+1]) d = some y.val := e
  have id := Option.some.inj (k.symm.trans (plain_output pos h _ d))
  apply (ready_iff y.property).mp
  rw [id]
  exact f.repeat pos h ins r d (id ▸ y.property)

theorem carries_of_acc (pos : 0 < a) (lower : Closes p a)
    (unit : (initial (p ++ [a])).next.value p.length = 1)
    (x : Term) (r : Acc program.Step x) (s : Word) (h : ∀ y ∈ s, a < y)
    (eq : x.val = p ++ a :: s) : Carries p a s := by
  induction r generalizing s with
  | intro x _ ih =>
    cases s using List.reverseRecOn with
    | nil => exact lower
    | append_singleton s b =>
      have prev : ∀ y ∈ s, a < y := fun y mem => h y (List.mem_append_left _ mem)
      have big := h b (by simp)
      have src : Standard (p ++ a :: (s ++ [b])) := eq ▸ x.property
      rcases (show b = a+1 ∨ a+1 < b by omega) with rfl|lt
      · have form : x.val = p ++ (a :: s) ++ [a+1] := by simpa using eq
        have g : Standard (p ++ a :: s) := prefix_standard x.property ⟨[a+1],form.symm⟩
        let y : Term := ⟨_,g⟩
        have step : program.Step y x := by
          refine ⟨0,by rw [form];simp,?_⟩
          change instruction x.val 0 = some (p ++ a :: s)
          rw [form]
          exact plain_output pos prev _ 0
        have f := ih y step s prev rfl
        intro u ins old std
        rw [show p ++ u ++ a :: (s ++ [a+1]) = p ++ u ++ (a :: s) ++ [a+1] by simp] at std ⊢
        exact f.close pos prev ins old std
      · have top : a+1 < tip (p ++ a :: (s ++ [b])) := by
          rw [show p ++ a :: (s ++ [b]) = p ++ (a :: s) ++ [b] by simp,tip_end]
          exact lt
        intro u ins old std
        apply (ready_iff std).mpr
        constructor
        rintro z ⟨d,_,e⟩
        obtain ⟨v,hv,out,out'⟩ := synchronize pos h unit src top d
        have edge : raw.exec x.val d (p ++ a :: v) := by
          rw [eq];exact ⟨by simp,out⟩
        let y : Term := ⟨_,.next x.property ⟨d,edge⟩⟩
        have f := ih y ⟨d,edge⟩ v hv rfl
        have id : z.val = p ++ u ++ a :: v := Option.some.inj (e.symm.trans (out' u ins std))
        apply (ready_iff z.property).mp
        rw [id]
        exact f u ins old (id ▸ z.property)

theorem append_succ (pos : 0 < a) (lower : Closes p a)
    (unit : (initial (p ++ [a])).next.value p.length = 1)
    (h : ∀ x ∈ s, a < x) (r : Ready (p ++ a :: s))
    (g : Standard (p ++ (a :: s) ++ [a+1])) : Ready (p ++ (a :: s) ++ [a+1]) := by
  obtain ⟨std,acc⟩ := r
  have f := carries_of_acc pos lower unit ⟨_,std⟩ acc s h rfl
  have pre : p <+: p ++ a :: s := ⟨_,rfl⟩
  have l : p < p ++ a :: s := by
    refine lt_of_le_of_ne (prefix_le pre) ?_
    intro e
    have := congrArg List.length e
    simp at this
  have rp := ready_down ⟨std,acc⟩ (prefix_standard std pre) l
  simpa only [List.append_nil] using f.close pos h (u := []) (by simp)
    (by simpa using rp) (by simpa using g)

end Googology.Y.One.Spine.Insert
