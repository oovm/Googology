import GoogologyProofs.Y.One.SpineCopyRun

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail P S : ℕ → Word}
variable {a b c k h n N : ℕ} {p q s v : Word}

theorem Trace.no_inside (t : Trace x i r) (seed : x 0 = [1,n+3])
    (start : (x h).dropLast.length < v.length) (part : v ++ [b] <+: (x (h+1)).dropLast) :
    ¬Standard (v ++ [b+1]) := by
  intro std
  obtain ⟨j,lo,hi,eq⟩ := (t.raised_iff seed (Nat.le_succ h) start.le part).mp std
  have id : j = h := by omega
  rw [id] at eq
  rw [eq,List.dropLast_concat] at start
  exact (lt_irrefl _ start)

/-- Equal adjacent blocks force both closing markers into a single
instruction, including at the last touch of the third marker. -/
theorem TailChain.equal_markers (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (floor : StableFloor tail b c)
    (st : StablePrefix tail (p ++ (b :: s) ++ (b :: s) ++ [b]))
    (old : ∀ y ∈ s, b < y)
    (late : ∀ m ≥ h, c < offset i time tail m)
    (seen : offset i time tail h ≤ (p ++ b :: s).length+1)
    (le : offset i time tail k ≤ (p ++ (b :: s) ++ (b :: s)).length+1)
    (last : ∀ l > k, (p ++ (b :: s) ++ (b :: s)).length+1 < offset i time tail l)
    (ctx : AtContext x time tail a (k+1) q) :
    ¬Standard (q ++ (a :: (p ++ (b :: s) ++ (b :: s))) ++ [b+1]) := by
  obtain ⟨m,hm,first,beyond⟩ := (chain.residues t seed pos).last_touch seen
  obtain ⟨f,earlier⟩ := chain.context (m+1)
  rw [List.append_assoc (p ++ b :: s),List.cons_append] at st
  obtain ⟨⟨j,_,_,start,part,_⟩,keep⟩ :=
    chain.copy_run t seed pos floor st old (List.prefix_refl _) (late m hm) first beyond earlier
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
  rw [ctx.unique earlier]
  apply t.no_inside seed (h := j)
  · have := start.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at this ⊢
    omega
  · simpa using part

/-- For every sufficiently late pair of blocks, the third marker
is an instruction boundary precisely when the second block dropped. -/
theorem TailChain.marker_iff (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (floor : StableFloor tail b c)
    (blocks : MarkerBlocks tail b N P S) (anti : Antitone S) :
    ∃ M, ∀ j ≥ M, ∀ k, offset i time tail k ≤ (P (j+2)).length+1 →
      (∀ l > k, (P (j+2)).length+1 < offset i time tail l) →
      ∀ q, AtContext x time tail a (k+1) q →
        (S (j+1) < S j ↔ ∃ h, time k < h ∧ h < time (k+1) ∧
          x h = q ++ (a :: P (j+2)) ++ [b+1]) := by
  obtain ⟨m,late⟩ := chain.residues t seed pos c
  have len : StrictMono (fun j => (P j).length) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp [blocks.next j]
  refine ⟨offset i time tail m,fun j mj k le last q ctx => ?_⟩
  have length₁ : j+1 ≤ (P (j+1)).length := len.id_le _
  have length₂ : j+2 ≤ (P (j+2)).length := len.id_le _
  have mk : m ≤ k := le_of_not_gt fun lt => by have := last m lt;omega
  have st := blocks.stable (j+2)
  rw [blocks.next (j+1),blocks.next j] at st le last ⊢
  constructor
  · intro diff
    obtain ⟨h,lo,hi,state⟩ := chain.changed_tip t seed pos floor st
      (blocks.high j) (blocks.high (j+1)) diff.ne (late k mk) le last ctx
    exact ⟨h,lo,hi,by simpa using state⟩
  rintro ⟨h,_,_,state⟩
  apply lt_of_le_of_ne (anti (Nat.le_succ _))
  intro same
  rw [same] at st le last state
  rw [blocks.next j] at length₁
  have no := chain.equal_markers t seed pos floor st (blocks.high j)
    (h := m) late (by omega) le last ctx
  exact no (by rw [← state];exact (t.node seed h).std)

end Googology.Y.One.Spine
