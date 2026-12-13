import GoogologyProofs.Y.One.SpineHeadMinimum

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {n m k b : ℕ}

theorem Trace.above_iff (t : Trace x i r) (z : x 0 = [1,n+3]) :
    AboveFrom x b m ↔ ∀ k ≥ m, b < tip (x k) := by
  refine ⟨fun h k le => (h k le).1,fun h k le => ?_⟩
  obtain ⟨u,eq⟩ := t.prefix z k
  have large := h k le
  have floor := (t.node z k).block_floor (t.step k) eq
  exact ⟨large,u,eq,fun y hy => le_trans (by omega : b ≤ tip (x k)-1) (floor.2 y hy)⟩

theorem Trace.drift_iff (t : Trace x i r) (z : x 0 = [1,n+3]) :
    Drift x ↔ ∀ b, ∃ m, ∀ k ≥ m, b < tip (x k) := by
  unfold Drift
  simp only [t.above_iff z]

theorem Trace.minimum_iff (t : Trace x i r) (z : x 0 = [1,n+3]) (h : b < tip (x k)) :
    Settles x b k ↔ tip (x k) = b+1 := by
  constructor
  · rintro ⟨u,eq,mem⟩
    have := ((t.node z k).block_floor (t.step k) eq).2 b mem
    omega
  intro eq
  obtain ⟨u,e⟩ := t.prefix z k
  have mem := ((t.node z k).block_floor (t.step k) e).1
  rw [eq,Nat.add_sub_cancel] at mem
  exact ⟨u,e,mem⟩

theorem Trace.often_minimum_iff (t : Trace x i r) (z : x 0 = [1,n+3]) (f : AboveFrom x b m) :
    Often (Settles x b) ↔ Often (fun k => tip (x k) = b+1) := by
  constructor
  · intro h l
    obtain ⟨k,le,hit⟩ := h (max m l)
    exact ⟨k,by omega,(t.minimum_iff z (f k (by omega)).1).mp hit⟩
  intro h l
  obtain ⟨k,le,hit⟩ := h (max m l)
  exact ⟨k,by omega,(t.minimum_iff z (f k (by omega)).1).mpr hit⟩

theorem Cut.minimal_plain (c : Cut x i r) (pos : 0 < b) (f : AboveFrom x b m)
    (many : Often (Settles x b)) :
    ∃ l ≥ m, ∀ k ≥ l, tip (x k) = b+1 → Plain (x k) := by
  obtain ⟨l,lo,seen⟩ := c.seen_later many m
  refine ⟨l,lo,fun k le low => ?_⟩
  obtain ⟨v,e,bound⟩ := f.extend (lo.trans le)
  obtain ⟨w,h,mem⟩ := seen k le
  obtain rfl := List.append_cancel_left (e.trans h.symm)
  obtain ⟨u,t,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  refine ⟨(x m).dropLast ++ u,b,t,pos,?_,?_⟩
  · exact fun y hy => lt_of_le_of_ne (bound.2.2 y hy) (by rintro rfl;contradiction)
  rw [List.append_assoc (x m).dropLast u,e,← low];exact word_tip (c.critical k).toNode

/-- Every sufficiently late visit to the floor copies a previous occurrence. -/
theorem Cut.floor_copies (c : Cut x i r) (pos : 0 < b) (f : AboveFrom x b m)
    (many : Often (Settles x b)) :
    Often (fun k => tip (x k) = b+1 ∧ Plain (x k)) := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨l,_,plain⟩ := c.minimal_plain pos f many
  intro q
  obtain ⟨k,le,low⟩ := (c.trace.often_minimum_iff z f).mp many (max q l)
  exact ⟨k,by omega,low,plain k (by omega) low⟩

end Googology.Y.One.Spine
