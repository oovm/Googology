import GoogologyProofs.Y.One.SpineRootBand

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a b m : ℕ}

/-- Every newly settled block eventually clears any fixed bound.
The starting time is allowed to depend on the bound. -/
def Drift (x : ℕ → Word) := ∀ b, ∃ m, AboveFrom x b m

theorem Cut.tip_settles (c : Cut x i r) (k : ℕ) : Settles x (tip (x k)-1) k := by
  obtain ⟨u,e⟩ := (c.critical k).toNode.settle (c.trace.step k)
  exact ⟨[tip (x k)-1] ++ u,by rw [← List.append_assoc,e],by simp⟩

theorem Cut.raise_floor (c : Cut x i r) (f : AboveFrom x a m)
    (rare : ¬Often (Settles x a)) : ∃ l, AboveFrom x (a+1) l := by
  unfold Often at rare
  push Not at rare
  obtain ⟨l,no⟩ := rare
  refine ⟨max m l,fun k le => ?_⟩
  obtain ⟨large,u,eq,lower⟩ := f k (by omega)
  have avoid := no k (by omega)
  refine ⟨?_,u,eq,fun y hy => lt_of_le_of_ne (lower y hy) ?_⟩
  · by_contra! small
    have h := c.tip_settles k
    rw [show tip (x k)-1 = a by omega] at h
    exact avoid h
  · rintro rfl
    exact avoid ⟨u,eq,hy⟩

theorem Cut.floor_cases (c : Cut x i r) (f : AboveFrom x a m) :
    Drift x ∨ ∃ b ≥ a, ∃ l, AboveFrom x b l ∧ Often (Settles x b) := by
  by_cases h : ∃ b ≥ a, ∃ l, AboveFrom x b l ∧ Often (Settles x b)
  · exact .inr h
  left
  intro b
  rcases le_total b a with le|le
  · refine ⟨m,fun k hk => ?_⟩
    obtain ⟨big,u,eq,bound⟩ := f k hk
    exact ⟨le.trans_lt big,u,eq,fun y hy => le.trans (bound y hy)⟩
  induction b, le using Nat.le_induction with
  | base => exact ⟨m,f⟩
  | succ b le ih =>
    obtain ⟨l,g⟩ := ih
    exact c.raise_floor g fun many => h ⟨b,le,l,g,many⟩

theorem Drift.rare (d : Drift x) (a : ℕ) : ¬Often (Settles x a) := by
  obtain ⟨l,f⟩ := d (a+1)
  intro many
  obtain ⟨k,le,u,eq,mem⟩ := many l
  obtain ⟨v,e,hi⟩ := (f k le).2
  obtain rfl := List.append_cancel_left (eq.trans e.symm)
  exact Nat.lt_irrefl a (hi a mem)

theorem Cut.rising_drift (c : Cut x i r)
    (grow : ∀ a, ∃ m, ∀ k ≥ m, a < frontier (x k).dropLast) : Drift x := by
  intro a
  obtain ⟨m,above⟩ := grow a
  refine ⟨m+1,?_⟩
  rintro (_|k) le
  · omega
  have g := (c.critical (k+1)).toNode
  have single := single_prefix g.single (c.prefix_ne _) (List.dropLast_prefix _)
  have gap : frontier (x (k+1)).dropLast < tip (x (k+1)) := by
    have eq : tip (x (k+1)) = r k := by rw [(c.trace k).2.2.2,tip_end]
    rw [eq];exact c.gate k
  obtain ⟨u,e⟩ := g.keeps (c.trace.step (k+1))
  have floor := (frontier_chain single).floor g (c.trace.step (k+1)) gap e
  have lt := above (k+1) (by omega)
  exact ⟨lt.trans gap,u,e,fun y hy => lt.le.trans (floor y hy)⟩

/-- If no fixed column is selected arbitrarily late, all settled
entries tend to infinity, not just the chosen tips. -/
theorem Cut.drift_of_no_return (c : Cut x i r) (no : ∀ j, ¬Returns x j) : Drift x := by
  rcases c.alternatives with ⟨a,m,_,h⟩|grow
  · rcases c.floor_cases h.floor with d|⟨b,le,l,f,many⟩
    · exact d
    obtain ⟨j,_,hit⟩ := c.settled_recurrence (by omega) f many
    exact (no j hit).elim
  · exact c.rising_drift grow

end Googology.Y.One.Spine
