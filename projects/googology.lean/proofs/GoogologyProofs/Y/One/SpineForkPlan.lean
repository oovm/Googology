import GoogologyProofs.Y.One.SpineForkChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {f p u s v : Word} {a n j k q d row : ℕ}

theorem TailChain.context_extension (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (first : AtContext x time tail a 0 f)
    (old : AtContext x time tail a k p) :
    ∃ z : Word, p = f ++ z ∧ (∀ y ∈ z, a ≤ y) ∧ k ≤ z.length := by
  induction k generalizing p with
  | zero => exact ⟨[],by simp [old.unique first],by simp,by simp⟩
  | succ k ih =>
    obtain ⟨b,prev⟩ := chain.context k
    obtain ⟨z,rfl,high,_⟩ := ih prev
    have pad := (chain.padding t seed lo first prev).1
    obtain ⟨u,rfl,h,_⟩ := chain.bridge t seed lo prev old pad
    have len := (chain.padding t seed lo first old).2
    rw [List.length_append,List.length_append] at len
    exact ⟨z ++ u,List.append_assoc _ _ _,List.forall_mem_append.mpr ⟨high,h.inserted⟩,
      by rw [List.length_append];omega⟩

/-- A difference of the two bounds at the same prefix implies
a crossing even when neither machine chose its bound. -/
theorem Runway.crossing (h : Runway p u a n) (ne : v ≠ []) (hi : ∀ y ∈ v, a ≤ y)
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (e : read (p ++ a :: v) j = p ++ a :: s)
    (b : read (p ++ u ++ a :: v) j = p ++ u ++ a :: s)
    (diff : digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j) :
    ∃ q < p.length, ∃ d row, Profile (p ++ a :: v) q d row ∧
      Profile (p ++ u ++ a :: v) q d row ∧ p.length-q ≤ j := by
  have hit : ∃ q < p.length, RowScan.root (p ++ u ++ a :: v) = some q := by
    by_contra! safe
    obtain ⟨t,left,right⟩ := Insert.replay (Nat.zero_lt_of_lt h.floor) hi h.inserted g l ne
      (fun q r => le_of_not_gt fun lt => safe q lt r) (j+1)
    rw [next g.std g.active,e,List.append_assoc,List.cons_append] at left
    rw [next l.std l.active,b,List.append_assoc (p ++ u),List.cons_append] at right
    exact diff (List.singleton_inj.mp (List.append_cancel_left
      (((List.cons.inj (List.append_cancel_left left)).2).trans
        ((List.cons.inj (List.append_cancel_left right)).2).symm)))
  obtain ⟨q,lt,root⟩ := hit
  obtain ⟨d,row,plan⟩ := l.profile root
  have pos := Nat.zero_lt_of_lt h.floor
  have short := (plan.shorten pos h.inserted hi h.single.1 l lt).2
  exact ⟨q,lt,d,row,short,plan,le_of_not_gt fun jt =>
    diff (early_digit g l pos h.inserted hi (short.hit (legal g.std)) jt)⟩

/-- The compressed restart is legal; its standardness is not assumed. -/
theorem Node.compress_plan (g : Node (f ++ p ++ a :: v))
    (pos : 0 < a) (ne : f ≠ []) (ins : ∀ y ∈ p, a ≤ y) (hi : ∀ y ∈ v, a ≤ y)
    (plan : Profile (f ++ p ++ a :: v) q d row) (lt : q < (f ++ p).length) :
    q < f.length ∧ Sequence.Legal (f ++ a :: v) ∧ Profile (f ++ a :: v) q d row ∧
      (initial f).value q + d + row + 1 ≤ a := by
  have left := root_gap pos ins hi ne g (plan.hit (legal g.std)) lt
  obtain ⟨leg,short⟩ := plan.shorten pos ins hi ne g left
  have cost := g.profile_bound plan lt (by simp)
  have pre : f <+: f ++ p ++ a :: v := ⟨_,List.append_assoc _ _ _ |>.symm⟩
  rw [prefix_value_eq pre left,show (initial (f ++ p ++ a :: v)).value (f ++ p).length = a
    by simp [initial]] at cost
  exact ⟨left,leg,short,cost⟩

end Googology.Y.One.Spine
