import GoogologyProofs.Y.One.ZetaLimit

noncomputable section
namespace Googology.Y.One.Scope
open Nest Ribbon Batch Tower Ordinal

/-- A single index works for every action base and every shift. -/
def Ranked (v : Word) : Prop := ∃ α, ∀ B, Holds B v α

def bind (w : Word) : Word := [1] ++ up 2 w

def Valid : ℕ → Word → Prop
  | 0, v => Ranked v
  | n+1, v => Positive v ∧ ∀ p, Valid n p → Valid n (p ++ bind v)

def Stable (n : ℕ) (w : Word) := ∀ p, Valid n p → Valid n (p ++ w)

inductive Trail : ℕ → (Word → Word) → Prop
  | root : Trail 0 id
  | push {n f p} : Trail n f → Valid n p → Trail (n+1) (fun w => f (p ++ bind w))

variable {v w p : Word} {n k : ℕ} {f : Word → Word}

theorem positive (a : Valid n w) : Positive w := by
  cases n with
  | zero => exact (show Ranked w from a).choose_spec native |>.1
  | succ n => exact a.1

theorem root_bind (w) : Rooted (bind w) 1 := by
  refine ⟨by decide,rfl,fun i l h => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    simp [bind,up] at h
    simp [bind,up,List.getElem?_eq_getElem h]

theorem bind_append (v w : Word) : bind (v ++ w) = bind v ++ up 2 w := by
  simp only [bind,up,List.map_append,List.append_assoc]

theorem trail_append (t : Trail n f) (v w) :
    f (v ++ w) = f v ++ up (2*n) w := by
  induction t generalizing v w with
  | root => simp [up]
  | @push n f p _ _ ih =>
    dsimp only
    rw [bind_append,← List.append_assoc,ih (p ++ bind v) (up 2 w),Even.shifted,show 2*(n+1) = 2*n+2 by omega]

theorem apply_trail (t : Trail n f) (a : Valid n w) : Ranked (f w) := by
  induction t generalizing w with
  | root => exact a
  | push _ c ih => exact ih (a.2 _ c)

theorem of_trail (a : Positive w) (h : ∀ f, Trail n f → Ranked (f w)) : Valid n w := by
  induction n generalizing w with
  | zero => exact h _ .root
  | succ n ih =>
    refine ⟨a,fun p c => ih (append_positive (positive c) (Nest.positive (root_bind w))) ?_⟩
    intro f t
    exact h _ (.push t c)

theorem ranked_limit {g : ℕ → Word} (a : Positive v)
    (r : ∀ k, Runs k (block k v) (fun d => block k (g d)))
    (h : ∀ d, Ranked (g d)) : Ranked v := by
  choose b hb using h
  refine ⟨⨆ d, b d,fun B => ⟨a,fun k => ?_⟩⟩
  have len : (block k v).length = v.length+1+1 := Ribbon.size _ _
  have high : 2 < (initial (block k v)).value (v.length+1) :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k a _ (by omega) (by omega))
  rw [Ribbon.continuous]
  exact closed B k (Ribbon.rooted k a) len high _ _ (r k) (fun d => (hb d B).2 k)

theorem suffix (k n : ℕ) (v w : Word) :
    block k (v ++ up (2*n) w) = block k v ++ up (k+2*n+3) w := by
  rw [Ribbon.join]
  change block k v ++ up (k+3) (up (2*n) w) = _
  rw [Even.shifted,show k+3+2*n = k+2*n+3 by omega]

theorem stable_limit {g : ℕ → Word} (a : Rooted w 1)
    (r : ∀ s p, Sequence.Legal (p ++ up (s+1) w) → ∀ d,
      instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (g d)))
    (h : ∀ d, Stable n (g d)) : Stable n w := by
  intro p c
  refine of_trail (append_positive (positive c) (Nest.positive a)) ?_
  intro f t
  have z := apply_trail t c
  have u : Positive (f (p ++ w)) := by
    rw [trail_append t]
    exact append_positive (z.choose_spec native).1 (Nest.positive (root_up a _))
  refine ranked_limit (g := fun d => f (p ++ g d)) u ?_ (fun d => apply_trail t (h d p c))
  intro k s q _ hw d
  rw [up,← Ribbon.raised,trail_append t,suffix,← List.append_assoc] at hw ⊢
  dsimp only
  rw [show up s (block k (f (p ++ g d))) = block (k+s) (f (p ++ g d)) from (Ribbon.raised _ _ _).symm,
    trail_append t,suffix,← List.append_assoc]
  exact r (k+s+2*n+2) _ hw d

open Prime in
theorem repeated (h : Stable n w) (d) : Stable n (copies w d) := by
  intro p c
  induction d with
  | zero => exact h p c
  | succ d ih => rw [copies_succ,← List.append_assoc];exact h _ ih

open Prime in
theorem repeat_two (a : Rooted w 1) (h : Stable n w) : Stable n (w ++ [2]) := by
  refine stable_limit (extend a ?_) (g := copies w) ?_ (repeated h)
  · intro i l;change i < 1 at l;rw [show i = 0 by omega];decide
  intro s p _ d
  rw [up_copies]
  simpa only [up,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    show 2+(s+1) = 1+(s+1)+1 by omega] using Batch.repeat_eq (root_up a (s+1)) p d

end Googology.Y.One.Scope
