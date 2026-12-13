import GoogologyProofs.Y.One.SpineLiveCross

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c d h n : ℕ} {p v s : Word}

/-- A crossing cannot fall inside a shared prefix after the marker.
The last touch of the marker and of the proposed crossing would agree. -/
theorem LiveCross.outside_copy
    (cross : LiveCross x i time tail a (p ++ (b :: s) ++ b :: v) d)
    (chain : TailChain x a time tail) (t : Trace x i r) (seed : x 0 = [1,n+3])
    (pos : 0 < a) (floor : StableFloor tail b c) (old : ∀ y ∈ s, b < y)
    (late : ∀ m ≥ h, c < offset i time tail m)
    (seen : offset i time tail h ≤ (p ++ b :: s).length+1) :
    ¬v ++ [d] <+: s := by
  intro sub
  obtain ⟨k,q,ctx,le,last,g,_⟩ := cross.source
  obtain ⟨m,hm,first,beyond⟩ := (chain.residues t seed pos).last_touch seen
  obtain ⟨f,earlier⟩ := chain.context (m+1)
  have st := cross.stable
  rw [List.append_assoc (p ++ b :: s),List.cons_append] at st
  obtain ⟨⟨j,_,_,start,part,_⟩,keep⟩ := chain.copy_run t seed pos floor st old
    (sub.trans ⟨[b],rfl⟩) (late m hm) first beyond earlier
  have eq : m = k := by
    rcases lt_trichotomy m k with mk|eq|km
    · have big := keep k mk
      simp only [List.length_append,List.length_cons,List.length_nil] at le big
      omega
    · exact eq
    have big := last m km
    simp only [List.length_append,List.length_cons] at first big
    omega
  subst m
  have std := g.std
  rw [ctx.unique earlier] at std
  apply t.no_inside seed (h := j) _ _ std
  · have := start.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at this ⊢
    omega
  · simpa using part

theorem LiveCross.not_marker
    (cross : LiveCross x i time tail a (p ++ b :: s) b)
    (pos : 0 < b) (old : ∀ y ∈ s, b < y) : False := by
  obtain ⟨k,q,_,_,_,g,j,lt,hit⟩ := cross.source
  have leg := legal g.std
  have eq : q ++ a :: (p ++ b :: s) = (q ++ a :: p) ++ b :: s := by simp
  rw [eq] at leg hit
  have place := unit_root pos old leg hit
  rw [List.length_append] at place
  omega

variable {P S : ℕ → Word} {N : ℕ} {z : Word}

theorem MarkerBlocks.locate (blocks : MarkerBlocks tail b N P S)
    (st : StablePrefix tail (z ++ [d])) (start : (P (n+1)).length ≤ z.length) :
    ∃ j ≥ n, (z = P (j+1) ∧ d = b) ∨
      ∃ v : Word, z = P (j+1) ++ b :: v ∧ v ++ [d] <+: S (j+1) := by
  classical
  have len : StrictMono (fun j => (P j).length) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp [blocks.next j]
  have ex : ∃ j, z.length < (P (j+2)).length :=
    ⟨z.length,by have h : z.length+2 ≤ (P (z.length+2)).length := len.id_le _;omega⟩
  let j := Nat.find ex
  have hi : z.length < (P (j+2)).length := Nat.find_spec ex
  have nj : n ≤ j := le_of_not_gt fun lt =>
    hi.not_ge ((len.monotone (show j+2 ≤ n+1 by omega)).trans start)
  have lo : (P (j+1)).length ≤ z.length := by
    by_cases zero : j = 0
    · rw [zero];exact (len.monotone (Nat.succ_le_succ (Nat.zero_le n))).trans start
    have prev : ¬ z.length < (P (j-1+2)).length := Nat.find_min ex (show j-1 < j by omega)
    rw [show j-1+2 = j+1 by omega] at prev
    exact le_of_not_gt prev
  have sub := st.compare ((blocks.stable (j+2)).sub
    (show P (j+2) <+: P (j+2) ++ [b] from ⟨_,rfl⟩)) (by simpa using hi)
  rw [blocks.next (j+1)] at sub
  obtain ⟨v,eq⟩ := ((blocks.stable (j+1)).sub
    (show P (j+1) <+: P (j+1) ++ [b] from ⟨_,rfl⟩)).compare
    (st.sub (show z <+: z ++ [d] from ⟨_,rfl⟩)) lo
  obtain ⟨w,form⟩ := sub
  rw [← eq,List.append_assoc (P _),List.append_assoc (P _)] at form
  have same := List.append_cancel_left form
  refine ⟨j,nj,?_⟩
  cases v with
  | nil => exact .inl ⟨by simpa using eq.symm,(List.cons.inj same).1⟩
  | cons y v =>
    have id : y = b := (List.cons.inj same).1
    subst y
    exact .inr ⟨v,eq.symm,w,(List.cons.inj same).2⟩

end Googology.Y.One.Spine
