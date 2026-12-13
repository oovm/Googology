import GoogologyProofs.Y.One.SpineLiftFault

namespace Googology.Y.One.Spine
open Prime (copies)

variable {p u s w v z : Word} {a n : ℕ}

theorem Matched.of_steps {r : ℕ} (g : Node (p ++ a :: v)) (ne : v ≠ [])
    (shortRun : machine.exec (p ++ a :: v) (n,r) (p ++ a :: z))
    (longRun : machine.exec (p ++ u ++ a :: v) (n,r) (p ++ u ++ a :: z)) :
    Matched p u a v n := by
  have a1 : p ++ a :: z = read (p ++ a :: v) n ++ [r] := shortRun.2.2.2
  have a2 : p ++ u ++ a :: z = read (p ++ u ++ a :: v) n ++ [r] := longRun.2.2.2
  have nonempty : z ≠ [] := by
    have sz := congrArg List.length a1
    rw [List.length_append,List.length_cons,List.length_append,List.length_singleton,
      length g.std g.active] at sz
    have := List.length_pos_iff.mpr ne
    simp only [List.length_append,List.length_cons] at sz
    exact List.length_pos_iff.mp (by omega)
  have pair : Matched p u a v n := by
    refine ⟨z.dropLast,?_,?_⟩
    · have e := congrArg List.dropLast a1
      rw [List.dropLast_concat,List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil nonempty] at e
      exact e.symm
    · have e := congrArg List.dropLast a2
      rw [List.dropLast_concat,List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil nonempty] at e
      exact e.symm
  exact pair

variable {x : ℕ → Word} {i r : ℕ → ℕ} {l k y h : ℕ}

theorem Trace.lift_before (t : Trace x i r) (seed : x 0 = [1,n+3])
    (lk : l < k) (floor : AboveFrom x a (l+1)) (sub : w ++ [y] <+: s)
    (pos : a < r l) (cap : r l ≤ y)
    (out : x (l+1) = p ++ copies (a :: s) h ++ a :: (w ++ [r l]))
    (ins : ∀ z ∈ copies (a :: s) h, a ≤ z)
    (start : Node (p ++ a :: (w ++ [r l])))
    (band : ∀ m ≥ l+1, ∃ v : Word, x m = p ++ copies (a :: s) h ++ a :: v ∧
      v ≠ [] ∧ ∀ y ∈ v, a ≤ y)
    (agree : ∀ m, l < m → m ≤ k → Replays x i r p (copies (a :: s) h) m)
    (base : p ≠ []) (plan : Profile (x k) 0 1 0) :
    i k ≤ p.length+(w.length+1) ∧ (i k = p.length+(w.length+1) →
      r k ≤ digit (eraseAt p (copies (a :: s) h) (x k)) (p.length+(w.length+1))) := by
  have g : Node (eraseAt p (copies (a :: s) h) (x k)) := by
    have aux (m) (lm : l+1 ≤ m) (mk : m ≤ k) : Node (eraseAt p (copies (a :: s) h) (x m)) := by
      induction lm with
      | refl => rwa [out,eraseAt_eq]
      | @step j lj ih => exact (ih (by omega)).child ⟨_,agree j lj (by omega)⟩
    exact aux k lk le_rfl
  obtain ⟨v,form,ne,hi⟩ := band k lk
  obtain ⟨z,post,_⟩ := band (k+1) (by omega)
  have replay := agree k lk le_rfl
  unfold Replays at replay
  have step : machine.exec (x k) (i k,r k) (x (k+1)) := t k
  have current := t.node seed k
  obtain ⟨u,b,id,_,_,_,first,lower⟩ := t.choice_at seed lk floor sub out form ne hi
  rw [form,eraseAt_eq,post,eraseAt_eq] at replay
  rw [form,eraseAt_eq] at g
  rw [form,post] at step
  rw [form] at plan current
  have ap := (legal g.std).1 a (by simp)
  have short := (plan.shorten ap ins hi base current (List.length_pos_iff.mpr base)).2
  have bounds := g.lift_bounds current short plan ap ins hi id first lower (by omega) (by simp)
  have pair := Matched.of_steps g ne replay step
  constructor
  · by_contra! lt
    have gap := bounds.2
    rw [List.length_cons,pair.before g current ne lt] at gap
    omega
  intro eq
  rw [form,eraseAt_eq,← eq]
  exact replay.2.2.1

end Googology.Y.One.Spine
