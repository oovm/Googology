import GoogologyProofs.Y.One.SpineFloorVisits

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a n m : ℕ}

/-- Two visits suffice to locate a previous copy of the floor marker.
This construction does not assume a critical or inaccessible state. -/
theorem Trace.floor_visits (t : Trace x i r) (seed : x 0 = [1,n+3])
    (pos : 0 < a) (floor : AboveFrom x a m) (many : Often (fun k => tip (x k) = a+1)) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x a time tail := by
  obtain ⟨k,mk,low⟩ := many m
  obtain ⟨l,kl,last⟩ := many (k+1)
  have kept := ((t.node seed k).settle (t.step k)).trans (t.keep seed kl)
  rw [low,Nat.add_sub_cancel] at kept
  obtain ⟨v,ev,hv⟩ := (floor.later mk).extend (show k ≤ l by omega)
  obtain ⟨w,ew⟩ := kept
  rw [← ev,List.append_assoc] at ew
  have mem : a ∈ v := by rw [← List.append_cancel_left ew];simp
  obtain ⟨u,s,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at hv
  have start : AtFloor (x l) a s := by
    refine ⟨(x k).dropLast ++ u,?_,fun y hy =>
      lt_of_le_of_ne (hv.2.2 y hy) (by rintro rfl;contradiction)⟩
    rw [List.append_assoc (x k).dropLast u,ev,← last]
    exact word_tip (t.node seed l)
  obtain ⟨time,tail,first,_,chain⟩ := t.tail_chain seed pos floor
    ((t.often_minimum_iff seed floor).mpr many) (by omega : m ≤ l) start
  exact ⟨time,tail,by omega,chain⟩

theorem Trace.recurrent_minimum (t : Trace x i r) (seed : x 0 = [1,n+3])
    (no : ¬Drift x) :
    ∃ a ≥ 2, ∃ m, AboveFrom x a m ∧ Often (fun k => tip (x k) = a+1) := by
  classical
  rw [t.drift_iff seed] at no
  push Not at no
  obtain ⟨b,small⟩ := no
  have bounded : Often (fun k => ∃ y < b+1, tip (x k) = y) := by
    intro l
    obtain ⟨k,lk,le⟩ := small l
    exact ⟨k,lk,_,Nat.lt_succ_of_le le,rfl⟩
  obtain ⟨v,_,rep⟩ := Often.finite_choice (P := fun k y => tip (x k) = y) bounded
  have ex : ∃ y, Often (fun k => tip (x k) = y) := ⟨v,rep⟩
  have low := Nat.find_spec ex
  obtain ⟨k,_,eq⟩ := low 0
  have big := (t.node seed k).tip_large
  have late : ∃ m, ∀ j ≥ m, Nat.find ex ≤ tip (x j) := by
    by_contra! often
    have below : Often (fun j => ∃ y < Nat.find ex, tip (x j) = y) := by
      intro l
      obtain ⟨j,lj,lt⟩ := often l
      exact ⟨j,lj,_,lt,rfl⟩
    obtain ⟨y,lt,hy⟩ := Often.finite_choice (P := fun j y => tip (x j) = y) below
    exact Nat.find_min ex lt hy
  obtain ⟨m,stable⟩ := late
  refine ⟨Nat.find ex - 1,by omega,m,(t.above_iff seed).mpr ?_,?_⟩
  · intro j mj
    have := stable j mj
    omega
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

theorem Trace.deep_or_drift (t : Trace x i r) (seed : x 0 = [1,n+3]) :
    Drift x ∨ ∃ a ≥ 2, ∃ m, AboveFrom x a m ∧
      Often (fun k => tip (x k) = a+1) ∧ DeepCopies x i a := by
  by_cases drift : Drift x
  · exact .inl drift
  obtain ⟨a,lo,m,floor,many⟩ := t.recurrent_minimum seed drift
  obtain ⟨_,_,_,chain⟩ := t.floor_visits seed (by omega) floor many
  exact .inr ⟨a,lo,m,floor,many,chain.deep t seed (by omega)⟩

/-- Even when intermediate nonperiodic steps are unrestricted, a
separate in-block bound for each fixed tip forces the tips to diverge. -/
theorem Trace.offset_bounds_drift (t : Trace x i r) (seed : x 0 = [1,n+3])
    (bounds : ∀ a ≥ 2, ∃ b m, ∀ k ≥ m, ∀ s, AtFloor (x k) a s → i k % (s.length+1) ≤ b) :
    Drift x := by
  rcases t.deep_or_drift seed with drift|⟨a,lo,_,_,many,deep⟩
  · exact drift
  obtain ⟨b,m,bound⟩ := bounds a lo
  obtain ⟨l,late⟩ := deep b
  obtain ⟨k,high,eq⟩ := many (max l m)
  obtain ⟨s,h,big⟩ := late k (by omega) eq
  exact (big.not_ge (bound k (by omega) s h)).elim

end Googology.Y.One.Spine
