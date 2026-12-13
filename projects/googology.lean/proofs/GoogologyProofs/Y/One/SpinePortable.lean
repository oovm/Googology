import GoogologyProofs.Y.One.SpineTransplant

namespace Googology.Y.One.Spine
open Graft (word)
open Prime (Single copies copies_succ)

variable {s w : Word} {p : Prime.State}

def Portable (s : Word) := ∀ q : Prime.State, Ready (word q) →
  Standard (word q ++ 2 :: s) → Ready (word q ++ 2 :: s)

theorem single_extend (u : Single w) (h : ∀ a ∈ s, 1 < a) : Single (w ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simpa using u
  | append_singleton s a ih =>
    rw [List.forall_mem_append] at h
    rw [← List.append_assoc]
    exact single_append (ih h.1) (h.2 a (by simp))

theorem Tail.single (h : Tail s) (u : Single w) : Single (w ++ 2 :: s) :=
  single_extend u (List.forall_mem_cons.mpr ⟨by decide,fun x m => (by decide : 1 < 2).trans (h x m)⟩)

theorem Portable.repeat (f : Portable s) (h : Tail s) (a : Ready (word p)) (d : ℕ)
    (g : Standard (word p ++ copies (2 :: s) d)) : Ready (word p ++ copies (2 :: s) d) := by
  induction d with
  | zero => exact f p a g
  | succ d ih =>
    rw [copies_succ,← List.append_assoc] at g ⊢
    have t := prefix_standard g (show word p ++ copies (2 :: s) d <+: _ from ⟨_,rfl⟩)
    have high : ∀ x ∈ 2 :: s, 1 < x :=
      List.forall_mem_cons.mpr ⟨by decide,fun x m => (by decide : 1 < 2).trans (h x m)⟩
    let q : Prime.State := ⟨⟨_,t⟩,single_extend p.property (many_above high d)⟩
    exact f q (ih t) g

theorem Portable.close (f : Portable s) (h : Tail s) (a : Ready (word p))
    (g : Standard (word p ++ (2 :: s) ++ [3])) :
    Ready (word p ++ (2 :: s) ++ [3]) := by
  apply (ready_iff g).mpr
  constructor
  rintro y ⟨d,_,e⟩
  have k : instruction (word p ++ (2 :: s) ++ [3]) d = some y.val := e
  have id := Option.some.inj (k.symm.trans (plain_output (by decide : 0 < 2) h _ d))
  apply (ready_iff y.property).mp
  rw [id]
  exact f.repeat h a d (id ▸ y.property)

/-- Induct on the accessible source, allowing a different target
prefix for every copy. No standardness of the auxiliary word is used. -/
theorem portable_of_acc (x : Term) (a : Acc program.Step x) (p : Prime.State)
    (s : Word) (h : Tail s) (eq : x.val = word p ++ 2 :: s) : Portable s := by
  induction a generalizing p s with
  | intro x _ ih =>
    cases s using List.reverseRecOn with
    | nil => exact fun q b g => ready_two q.property b g
    | append_singleton s b =>
      have prev : Tail s := fun y mem => h y (List.mem_append_left _ mem)
      have big := h b (by simp)
      have src : Standard (word p ++ 2 :: (s ++ [b])) := eq ▸ x.property
      rcases (show b = 3 ∨ 3 < b by omega) with rfl|lt
      · have form : x.val = word p ++ (2 :: s) ++ [3] := by simpa using eq
        have u : Standard (word p ++ 2 :: s) := prefix_standard x.property ⟨[3],form.symm⟩
        let y : Term := ⟨_,u⟩
        have step : program.Step y x := by
          refine ⟨0,by rw [form];simp,?_⟩
          change instruction x.val 0 = some (word p ++ 2 :: s)
          rw [form]
          exact plain_output (by decide : 0 < 2) prev _ 0
        have f := ih y step p s prev rfl
        intro q a g
        have form' : word q ++ 2 :: (s ++ [3]) = word q ++ (2 :: s) ++ [3] := by simp
        rw [form'] at g ⊢
        exact f.close prev a g
      · intro q a g
        apply (ready_iff g).mpr
        constructor
        rintro z ⟨d,_,e⟩
        obtain ⟨v,out,hv⟩ := h.synchronize (by simp) d
        have high : 3 < tip (1 :: 2 :: (s ++ [b])) := by
          rw [show 1 :: 2 :: (s ++ [b]) = (1 :: 2 :: s) ++ [b] by simp,tip_end]
          exact lt
        have edge : raw.exec x.val d (word p ++ 2 :: v) := by
          rw [eq];exact ⟨by simp,out p src⟩
        let y : Term := ⟨_,.next x.property ⟨d,edge⟩⟩
        have f := ih y ⟨d,edge⟩ p v (hv high) rfl
        have id : z.val = word q ++ 2 :: v := Option.some.inj (e.symm.trans (out q g))
        apply (ready_iff z.property).mp
        rw [id]
        exact f q a (id ▸ z.property)

theorem portable (h : Tail s) (a : Ready (word p ++ 2 :: s)) : Portable s := by
  obtain ⟨g,b⟩ := a
  exact portable_of_acc ⟨_,g⟩ b p s h rfl

end Googology.Y.One.Spine
