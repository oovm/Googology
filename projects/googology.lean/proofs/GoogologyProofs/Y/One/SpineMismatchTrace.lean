import GoogologyProofs.Y.One.SpineMismatchRoot

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m n a k : ℕ} {p u s : Word}

/-- Deleting the same interval from every state yields a canonical
candidate run. Neither the deletion nor the clock depends on a plan. -/
def eraseAt (p u : Word) (w : Word) : Word :=
  p ++ w.drop (p.length + u.length)

theorem eraseAt_eq (p u v : Word) : eraseAt p u (p ++ u ++ v) = p ++ v := by
  rw [eraseAt,← List.length_append,List.drop_left]

def Replays (x : ℕ → Word) (i r : ℕ → ℕ) (p u : Word) (k : ℕ) :=
  machine.exec (eraseAt p u (x k)) (i k,r k) (eraseAt p u (x (k+1)))

theorem first_failed (start : Node (eraseAt p u (x m)))
    (ready : Ready (eraseAt p u (x m))) (i r : ℕ → ℕ) :
    ∃ k ≥ m, (∀ l, m ≤ l → l < k → Replays x i r p u l) ∧
      Node (eraseAt p u (x k)) ∧ Ready (eraseAt p u (x k)) ∧ ¬Replays x i r p u k := by
  classical
  have ex : ∃ k, m ≤ k ∧ ¬Replays x i r p u k := by
    by_contra! all
    suffices ∀ w, Acc machine.Step w → ∀ k ≥ m, w = eraseAt p u (x k) → False from
      this _ (of_ready start ready) m le_rfl rfl
    intro w acc
    induction acc with
    | intro w _ ih =>
      rintro k mk rfl
      exact ih _ ⟨_,all k mk⟩ (k+1) (by omega) rfl
  obtain ⟨mk,failed⟩ := Nat.find_spec ex
  have prev (l) (ml : m ≤ l) (lt : l < Nat.find ex) : Replays x i r p u l :=
    Classical.byContradiction fun h => Nat.find_min ex lt ⟨ml,h⟩
  have good (l) (ml : m ≤ l) (lk : l ≤ Nat.find ex) :
      Node (eraseAt p u (x l)) ∧ Ready (eraseAt p u (x l)) := by
    induction ml with
    | refl => exact ⟨start,ready⟩
    | @step q mq ih =>
      obtain ⟨g,h⟩ := ih (by omega)
      have e : machine.Step (eraseAt p u (x (q+1))) (eraseAt p u (x q)) :=
        ⟨_,prev q mq lk⟩
      exact ⟨g.child e,ready_down h (g.child e).std (g.smaller e)⟩
  exact ⟨_,mk,prev,(good _ mk le_rfl).1,(good _ mk le_rfl).2,failed⟩

/-- A failure is witnessed by a differing used digit, with identical
search coordinates. The shortened input is still a standard node. -/
structure Fault (x : ℕ → Word) (i r : ℕ → ℕ) (p u : Word) (a k j q d row : ℕ) : Prop where
  old : Node (eraseAt p u (x k))
  left : q < p.length
  shortPlan : Profile (eraseAt p u (x k)) q d row
  longPlan : Profile (x k) q d row
  cost : 0 < d+row ∧ (initial p).value q + d + row + 1 ≤ a
  positive : 0 < j
  mismatch : ∃ s v : Word, x k = p ++ u ++ a :: s ∧ x (k+1) = p ++ u ++ a :: v ∧
    s ≠ [] ∧ (∀ y ∈ s, a ≤ y) ∧ Mismatch p u a s v (i k) (r k) j

theorem Trace.fault (t : Trace x i r) (z : x 0 = [1,n+3]) (pos : 0 < a)
    (ins : ∀ y ∈ u, a ≤ y) (above : AboveFrom x a m)
    (start : Node (eraseAt p u (x m))) (ready : Ready (eraseAt p u (x m)))
    (band : ∀ k ≥ m, ∃ v : Word, x k = p ++ u ++ a :: v ∧ v ≠ [] ∧ ∀ y ∈ v, a ≤ y) :
    ∃ k ≥ m, (∀ l, m ≤ l → l < k → Replays x i r p u l) ∧
      Ready (eraseAt p u (x k)) ∧ ∃ j q d row, Fault x i r p u a k j q d row := by
  obtain ⟨k,le,prev,old,acc,no⟩ := first_failed start ready i r
  obtain ⟨s,form,ne,hi⟩ := band k le
  obtain ⟨v,out,_⟩ := band (k+1) (by omega)
  have big := (above _ le).1
  have current := t.node z k
  have step : machine.exec (x k) (i k,r k) (x (k+1)) := t k
  rw [Replays,form,out,eraseAt_eq,eraseAt_eq] at no
  rw [form,eraseAt_eq] at old
  rw [form] at current big step
  rw [out] at step
  obtain ⟨j,h⟩ := first_mismatch old current ne step no
  obtain ⟨q,lt,d,row,short,long,cost⟩ :=
    h.plans old current ne pos ins hi (by rw [same_tip p u a ne];exact big)
  refine ⟨k,le,prev,acc,j,q,d,row,?_,lt,?_,?_,cost,h.positive old current ne,
    s,v,form,out,ne,hi,h⟩
  · rwa [form,eraseAt_eq]
  · rwa [form,eraseAt_eq]
  · rwa [form]

end Googology.Y.One.Spine
