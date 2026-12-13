import GoogologyProofs.Y.One.SpineReplayLimit

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s w : Word} {a n l k q y h : ℕ}

/-- A condition using just the original program. The limiting column
is the place of the original choice measured from the shared root. -/
def Passes (x : ℕ → Word) (i r : ℕ → ℕ) (a l q j k : ℕ) : Prop :=
  RowScan.root (x k) = some q ∧
    (j < i k ∨ (j = i k ∧ r l + tip (x k) < r k + a))

theorem Trace.before_pass (t : Trace x i r) (seed : x 0 = [1,n+3]) (anc : NearAnchor p a)
    (lk : l < k) (floor : AboveFrom x a (l+1)) (sub : w ++ [y] <+: s)
    (pos : a < r l) (cap : r l ≤ y)
    (out : x (l+1) = p ++ copies (a :: s) h ++ a :: (w ++ [r l]))
    (ins : ∀ z ∈ copies (a :: s) h, a ≤ z)
    (start : Node (p ++ a :: (w ++ [r l])))
    (band : ∀ m ≥ l+1, ∃ v : Word, x m = p ++ copies (a :: s) h ++ a :: v ∧
      v ≠ [] ∧ ∀ y ∈ v, a ≤ y)
    (agree : ∀ m, l < m → m ≤ k → Replays x i r p (copies (a :: s) h) m)
    (left : q < p.length) : ¬Passes x i r a l q (p.length-q+(w.length+1)) k := by
  rintro ⟨hit,over⟩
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
  have bad : i k > p.length-q+(w.length+1) ∨
      (p.length-q+(w.length+1) = i k ∧ r l + tip (x k) < r k + a) := over
  have current := t.node seed k
  obtain ⟨u,b,id,tall,big,last,first,lower⟩ := t.choice_at seed lk floor sub out form ne hi
  rw [form,eraseAt_eq,post,eraseAt_eq] at replay
  rw [form,eraseAt_eq] at g
  rw [form,post] at step
  rw [form] at hit current
  rw [last] at bad

  have safe := anc.replay_limit g current left hit ins id tall (by omega) first lower pos cap replay step
  rw [List.length_cons] at safe
  omega

end Googology.Y.One.Spine
