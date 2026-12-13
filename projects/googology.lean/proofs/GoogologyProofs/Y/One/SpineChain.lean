import GoogologyProofs.Y.One.SpineCarries

namespace Googology.Y.One.Spine
open Prime (Single)

/-- Each step selects the last occurrence of a below which the suffix
never returns. The base covers an arbitrary single block. -/
inductive Chain : Word → ℕ → Prop
  | base {p} : Single p → Chain p 2
  | step {p a s} : Chain p a → (∀ x ∈ s, a < x) → Chain (p ++ a :: s) (a+1)

variable {p s u w : Word} {a b : ℕ}

theorem Chain.large (f : Chain p a) : 2 ≤ a := by
  induction f with
  | base => exact le_rfl
  | step _ _ ih => omega

theorem Chain.extend (f : Chain p a) (h : ∀ x ∈ u, a ≤ x) : Chain (p ++ u) a := by
  cases f with
  | base t => exact .base (single_extend t fun x m => h x m)
  | @step q b s f hi =>
    rw [List.append_assoc,List.cons_append]
    exact .step f (List.forall_mem_append.mpr ⟨hi,h⟩)

theorem Chain.weaken (f : Chain p a) (lo : 2 ≤ b) (le : b ≤ a) : Chain p b := by
  induction f with
  | base s =>
    rw [show b = 2 by omega]
    exact .base s
  | @step p a s f hi ih =>
    rcases le.eq_or_lt with eq|lt
    · rw [eq];exact .step f hi
    exact (ih (by omega)).extend (List.forall_mem_cons.mpr
      ⟨by omega,fun x m => by have := hi x m;omega⟩)

theorem Chain.unit (f : Chain p a) (g : Standard (p ++ [a])) :
    (initial (p ++ [a])).next.value p.length = 1 := by
  cases f with
  | @base p h =>
    have sub : p <+: p ++ [2] := ⟨_,rfl⟩
    let q : Prime.State := ⟨⟨p,prefix_standard g sub⟩,h⟩
    have e : (initial (p ++ [2])).parent p.length = some 0 := base_two q []
    have one : (initial (p ++ [2])).value 0 = 1 :=
      (prefix_value_eq sub (List.length_pos_iff.mpr h.1)).trans (Graft.first q)
    simp only [Layer.next,e,one]
    simp [initial]
  | @step q b s f h =>
    let w := q ++ (b :: s) ++ [b+1]
    let j := (q ++ b :: s).length
    have large := f.large
    have pos : q.length < j := by simp [j]
    have sub : q ++ b :: s <+: w := ⟨_,rfl⟩
    have left : (initial w).value q.length = b := by
      rw [prefix_value_eq sub pos];simp [initial]
    have right : (initial w).value j = b+1 := by simp [w,j,initial]
    have e : (initial w).parent j = some q.length := by
      rw [Layer.parent,right]
      apply seek_at pos left (by omega)
      intro i l hi
      rw [prefix_value_eq sub hi]
      exact Insert.above h l hi
    change (initial w).next.value j = 1
    simp [Layer.next,e,left,right]

theorem Chain.closes (f : Chain p a) : Insert.Closes p a := by
  induction f with
  | base h =>
    intro u ins r g
    exact ready_two (single_extend h fun x m => ins x m) r g
  | @step p a s f h ih =>
    intro u ins r g
    have std := r.choose
    have sub : p ++ [a] <+: p ++ (a :: s) ++ u := ⟨s ++ u,by simp⟩
    have unit := f.unit (prefix_standard std sub)
    have high : ∀ x ∈ s ++ u, a < x := List.forall_mem_append.mpr ⟨h,ins⟩
    rw [List.append_assoc p (a :: s),List.cons_append] at r g ⊢
    exact Insert.append_succ (by have := f.large;omega) ih unit high r g

theorem Chain.ready (f : Chain p a) (r : Ready p) (g : Standard (p ++ [a])) :
    Ready (p ++ [a]) := by
  simpa only [List.append_nil] using f.closes [] (by simp) (by simpa using r) (by simpa using g)

theorem Chain.iff_ready (f : Chain p a) (g : Standard (p ++ [a])) :
    Ready (p ++ [a]) ↔ Ready p := by
  refine ⟨fun r => ?_,fun r => f.ready r g⟩
  have e := Prime.drop_step (⟨_,g⟩ : Term) (by simp)
  have u : Ready (p ++ [a]).dropLast := ⟨_,((ready_iff g).mp r).inv e⟩
  simpa using u

theorem chain_three (s : Single w) (r : Ready w) (seen : 2 ∈ w) : Chain w 3 := by
  obtain ⟨p,t,rfl,h,_⟩ := split_tail r s seen
  exact .step (.base p.property) h

theorem ready_four (s : Single p) (seen : 2 ∈ p) (h : ∀ x ∈ u, 3 < x)
    (r : Ready (p ++ 3 :: u)) (g : Standard (p ++ (3 :: u) ++ [4])) :
    Ready (p ++ (3 :: u) ++ [4]) := by
  have pre : p <+: p ++ 3 :: u := ⟨_,rfl⟩
  have rp := ready_down r (prefix_standard r.choose pre) (lt_of_le_of_ne (prefix_le pre)
    (by intro e;have := congrArg List.length e;simp at this))
  exact (Chain.step (chain_three s rp seen) h).ready r g

end Googology.Y.One.Spine
