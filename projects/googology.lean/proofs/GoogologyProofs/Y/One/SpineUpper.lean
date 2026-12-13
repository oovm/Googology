import GoogologyProofs.Y.One.SpinePortable

namespace Googology.Y.One.Spine
open Graft (word)
open Prime (Single)

variable {w v : Word} {n b : ℕ}

theorem split_tail (a : Ready w) (s : Single w) (seen : 2 ∈ w) :
    ∃ p : Prime.State, ∃ t : Word, w = word p ++ 2 :: t ∧ Tail t ∧ Ready (word p) := by
  obtain ⟨q,t,rfl,miss⟩ := last_two seen
  obtain ⟨g,e⟩ := a
  have ne : q ≠ [] := by
    rintro rfl
    have h := (legal g).2.resolve_left s.1
    simp at h
  have pre : q <+: q ++ 2 :: t := ⟨_,rfl⟩
  let p : Prime.State := ⟨⟨q,prefix_standard g pre⟩,single_prefix s ne pre⟩
  have lt : q < q ++ 2 :: t := by
    refine lt_of_le_of_ne (prefix_le pre) ?_
    intro eq
    have u := congrArg List.length eq
    simp at u
  refine ⟨p,t,rfl,?_,ready_down ⟨g,e⟩ p.val.property lt⟩
  intro x h
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp h
  have l := s.2 (q.length+(j+1)) (by omega) (by simp;omega)
  have high : 1 < t[j] := by
    simpa [initial,List.getElem?_append_right,List.getElem?_eq_getElem b] using l
  have notTwo : t[j] ≠ 2 := fun id => miss (id ▸ List.getElem_mem b)
  omega

theorem ready_three (s : Single w) (a : Ready w) (seen : 2 ∈ w)
    (g : Standard (w ++ [3])) : Ready (w ++ [3]) := by
  obtain ⟨p,t,rfl,h,b⟩ := split_tail a s seen
  exact (portable h a).close h b g

theorem three_iff (s : Single w) (seen : 2 ∈ w) (g : Standard (w ++ [3])) :
    Ready (w ++ [3]) ↔ Ready w := by
  refine ⟨fun a => ?_,fun a => ready_three s a seen g⟩
  have b := (ready_iff g).mp a
  have e := Prime.drop_step (⟨_,g⟩ : Term) (by simp)
  have u : Ready (w ++ [3]).dropLast := ⟨_,b.inv e⟩
  simpa using u

/-- Inspect only the chosen terminal value, without testing standardness
or any accessibility proof at runtime. -/
def upper : VM Word (ℕ × ℕ) where
  exec w i y := machine.exec w i y ∧ 3 < i.2

theorem upper_iff : upper.Step v w ↔ machine.Step v w ∧ 3 < tip v := by
  constructor
  · rintro ⟨⟨d,a⟩,e,b⟩
    refine ⟨⟨_,e⟩,?_⟩
    rw [e.2.2.2,tip_end];exact b
  · rintro ⟨⟨⟨d,a⟩,e⟩,b⟩
    rw [e.2.2.2,tip_end] at b
    exact ⟨_,e,b⟩

theorem upper_of_acc (a : Acc machine.Step w) : Acc upper.Step w := by
  induction a with
  | intro w _ ih =>
    constructor
    intro v e
    exact ih v (upper_iff.mp e).1

theorem extend_upper (g : Node w)
    (ih : ∀ v, upper.Step v w → Ready (read v 1) → Ready v)
    (first : Ready (read w n) → Standard (read w n ++ [3]) → Ready (read w n ++ [3]))
    (l : 0 < n) (a : Ready (read w n)) (p : 0 < b) (e : b ≤ digit w n) :
    Ready (read w n ++ [b]) := by
  induction b with
  | zero => omega
  | succ b sub =>
    have std := contains g.std g.active p e
    rcases b with _|⟨_|⟨_|b⟩⟩
    · exact ready_one a
    · exact ready_two (g.single_read l) a std
    · exact first a std
    · apply ih _ ⟨(n,b+4),⟨l,by change 2 < b+4;omega,e,rfl⟩,by change 3 < b+4;omega⟩
      rw [one std (by omega)]
      exact sub (by omega) (by omega)

theorem restore_children (g : Node w)
    (ih : ∀ v, upper.Step v w → Ready (read v 1) → Ready v)
    (first : ∀ n, 0 < n → Ready (read w n) → Standard (read w n ++ [3]) →
      Ready (read w n ++ [3])) (k : Ready (read w 1)) : Ready w := by
  have ready (n) : Ready (read w (n+1)) := by
    induction n with
    | zero => exact k
    | succ n prev =>
      rw [next g.std g.active (n+1)]
      exact extend_upper g ih (first _ (by omega)) (by omega) prev
        (positive g.std g.active _) le_rfl
  apply (ready_iff g.std).mpr
  constructor
  rintro y ⟨d,_,e⟩
  have t := original g.std g.active e
  let i := y.val.length - (w.length-1)
  have smaller : y.val < read w (i+1) :=
    lt_of_eq_of_lt t.symm (rise g.std g.active (Nat.lt_succ_self i))
  exact (ready_iff y.property).mp (ready_down (ready i) y.property smaller)

end Googology.Y.One.Spine
