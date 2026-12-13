import GoogologyProofs.Y.One.SpineProbeMinimum

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {p z w : Word} {a b j q d row : ℕ}

/-- A raised digit with a positive search cost cannot have a unit
bottom difference, including on nonstandard legal inputs. -/
theorem Profile.not_unit (plan : Profile w q d row) (cost : 0 < d+row)
    (edge : (initial w).parent (w.length-1) = some j) :
    (initial w).value j + 1 < tip w := by
  have low : (initial w).value j < tip w := (Layer.hit edge).2.2
  refine lt_of_le_of_ne low ?_
  intro eq
  obtain ⟨ht,_,one⟩ := Period.tip edge (by rw [Nat.add_comm];exact eq.symm)
  obtain ⟨v,e,_,dep,last⟩ := plan
  rw [RootSearch.search,dite_eq_left (by rw [ht];decide),ite_eq_left one] at e
  obtain rfl := Option.some.inj e
  simp [RootSearch.Plan.depth,terminalRow,ht] at dep last
  omega

/-- The parent of a raised permanent minimum lies in the stable part.
With a difference of two the original digit would be a forbidden successor. -/
theorem ShieldLaw.probe_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (st : StablePrefix tail (z ++ [b])) (perm : Permanent tail z b)
    (form : w = p ++ (a :: z) ++ [b+1]) (leg : Sequence.Legal w)
    (plan : Profile w q d row) (cost : 0 < d+row)
    (edge : (initial w).parent (w.length-1) = some j) :
    p.length ≤ j ∧ (initial w).value j + 2 < tip w := by
  have floor := law.floor_gap chain st b (by simp)
  have tipEq : tip w = b+1 := by rw [form,tip_end]
  have base : w.dropLast = p ++ a :: z := by rw [form,List.dropLast_concat]
  obtain ⟨left,h,t,split,high⟩ := split_parent_of_legal leg base (by omega) edge
  have gap := plan.not_unit cost edge
  refine ⟨left,lt_of_le_of_ne gap ?_⟩
  intro two
  let y := (initial w).value j
  have succ : y+1 = b := by unfold y;omega
  have sh : Shield a (z ++ [b]) y := by
    refine ⟨h,t ++ [b],?_,by simp [succ],?_⟩
    · rw [← List.cons_append,split,List.append_assoc,List.cons_append]
    exact List.forall_mem_append.mpr ⟨fun _ hy => by have := high _ hy;omega,by simp;omega⟩
  obtain ⟨v,later,c,mem,small⟩ := law _ _ st sh (by omega)
  rw [List.append_assoc,List.singleton_append] at later
  have := perm _ later _ mem
  omega

theorem ShieldLaw.exclude_first_row (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (st : StablePrefix tail (z ++ [b])) (perm : Permanent tail z b)
    (leg : Sequence.Legal (p ++ (a :: z) ++ [b+1]))
    (plan : Profile (p ++ (a :: z) ++ [b+1]) q 0 1) (left : q < p.length) :
    (initial p).next.value q ≠ 1 := by
  intro one
  have pre : p <+: p ++ (a :: z) ++ [b+1] := ⟨_,List.append_assoc _ _ _ |>.symm⟩
  obtain ⟨j,_,edge,diff⟩ := plan.row_one (by rwa [prefix_difference pre left])
  exact (law.probe_gap chain st perm rfl leg plan (by decide) edge).2.ne diff.symm

end Googology.Y.One.Spine
