import GoogologyProofs.Y.One.SpineReturnGap

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a b j m l : ℕ}

/-- With at most one extra missing digit, every recurrent root is
exactly the last supported column of the old prefix. -/
theorem Cut.pinned (c : Cut x i r) (h : Missing x a m) (lo : 2 ≤ a)
    (f : AboveFrom x b l) (many : Often (Settles x b)) (ab : a < b) (near : b ≤ a+2) :
    ∃ p s : Word, (x m).dropLast = p ++ (a-1) :: s ∧ (∀ y ∈ s, a < y) ∧
      ∀ j, Returns x j ↔ j = p.length := by
  obtain ⟨n,z⟩ := c.seed
  have pre := c.trace.keep z (Nat.zero_le m)
  rw [z] at pre
  obtain ⟨p,s,form,high,ch⟩ := anchor_form (c.critical m).toNode (h m le_rfl).1 pre
  have pos : 0 < b := by omega
  obtain ⟨j,_,ret⟩ := c.settled_recurrence pos f many
  have bound := (c.root_band f many ret).1
  have ceiling := c.return_ceiling f pos many ret
  obtain ⟨k,le,hit⟩ := ret (max m l)
  have mk : m ≤ k := by omega
  have lk : l ≤ k := by omega
  have g := (c.critical k).toNode
  have val := c.trace.column z lk (by rwa [← List.length_dropLast] : j < (x l).length-1)
  have small : (initial (x k)).value j ≤ a := by omega
  obtain ⟨v,e,tall⟩ := h.floor.extend mk
  rw [form,List.append_assoc,List.cons_append] at e
  have tail : ∀ y ∈ s ++ v, a < y := List.forall_mem_append.mpr ⟨high,tall⟩
  have lower : p.length ≤ j := by
    rcases ch with rfl|ch
    · simp
    exact anchor_lower g e.symm ch (fun y hy => by have := tail y hy;omega)
      (by have := (h k mk).2.1;omega) hit
  have id : j = p.length := by
    by_contra! ne
    have live := bound.trans_le (c.trace.keep z lk).length_le
    rw [prefix_value_eq (List.dropLast_prefix _) live,← e] at small
    have inside : j < (p ++ [a-1] ++ (s ++ v)).length := by rw [← e] at live;simpa using live
    have highAt : a < (initial (p ++ (a-1) :: (s ++ v))).value j := by
      let d := j-(p.length+1)
      have ix : d < (s ++ v).length := by simp at inside ⊢;unfold d;omega
      have addr : j = p.length+(d+1) := by unfold d;omega
      rw [addr]
      simpa [initial,List.getElem?_append_right,List.getElem?_eq_getElem ix] using
        tail _ (List.getElem_mem ix)
    exact small.not_gt highAt
  refine ⟨p,s,form,high,fun q => ⟨fun rq => ?_,fun eq => ?_⟩⟩
  · exact (c.unique_return h lo f many ab near rq ret).trans id
  · rw [eq,← id];exact ret

/-- The floor is witnessed by periodic steps. Nonperiodic returns
are separated from it by at least two, and from each other in value. -/
def PinnedFloor (x : ℕ → Word) : Prop :=
  ∃ a m b l, 2 ≤ a ∧ Missing x a m ∧ a < b ∧ (∀ k ≥ l, b < tip (x k)) ∧
    Often (fun k => tip (x k) = b+1 ∧ Plain (x k)) ∧ (∃ j, Returns x j) ∧
    (∀ j, Returns x j → j < (x l).dropLast.length ∧ a-1 ≤ (initial (x l)).value j ∧
      (initial (x l)).value j + 1 < b ∧
      (∀ q, j < q → q < (x l).dropLast.length →
        (initial (x l)).value j + 1 < (initial (x l)).value q) ∧
      Often (fun k => b+1 < tip (x k) ∧ ¬Plain (x k) ∧ RowScan.root (x k) = some j)) ∧
    (b ≤ a+2 → ∃ p s : Word, (x m).dropLast = p ++ (a-1) :: s ∧
      (∀ y ∈ s, a < y) ∧ ∀ j, Returns x j ↔ j = p.length)

theorem Cut.tip_cases (c : Cut x i r) :
    (∀ b, ∃ m, ∀ k ≥ m, b < tip (x k)) ∨ PinnedFloor x := by
  obtain ⟨n,z⟩ := c.seed
  rcases c.drift_or_floor with drift|⟨a,m,b,l,lo,h,ab,f,many,ret,_,_⟩
  · exact .inl ((c.trace.drift_iff z).mp drift)
  have pos : 0 < b := by omega
  refine .inr ⟨a,m,b,l,lo,h,ab,(c.trace.above_iff z).mp f,
    c.floor_copies pos f many,ret,fun j rj => ?_,c.pinned h lo f many ab⟩
  have bound := (c.root_band f many rj).1
  exact ⟨bound,c.return_base h lo rj bound,c.return_ceiling f pos many rj,
    fun q l u => c.return_gap f pos many rj l u,c.high_returns pos f many rj⟩

def TipCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  Trace x i r ∧ (∀ k, frontier (x (k+1)).dropLast < r k) ∧ (∀ k, ¬Erasable (x k)) ∧
    ((∀ b, ∃ m, ∀ k ≥ m, b < tip (x k)) ∨ PinnedFloor x)

theorem Cut.tip_candidate (c : Cut x i r) : TipCandidate x i r :=
  ⟨c.trace,c.gate,fun k => (c.critical k).irreducible,c.tip_cases⟩

theorem tip_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ TipCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,h⟩ => no_trace.mp wf ⟨n,x,i,r,z,h.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.tip_candidate⟩

theorem tip_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ TipCandidate x i r := by
  refine ⟨fun h ⟨x,i,r,z,t⟩ => (trace_iff _).mpr ⟨x,i,r,z,t.1⟩ ((seed_equiv 1).mp h).2,?_⟩
  intro h
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have d := c.critical 0
  rw [z] at d
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  have e := Critical.same_digit (p := [1]) (a := n+3) d four
  rw [e] at z
  exact h ⟨x,i,r,z,c.tip_candidate⟩

end Googology.Y.One.Spine
