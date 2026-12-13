import GoogologyProofs.Y.One.CascadeStep

noncomputable section
namespace Googology.Y.One.Cascade
open Triangle Ordinal

def node (k n d : ℕ) : Term :=
  ⟨branch k n d,.next (Ray.node k (n+1)).property
    ⟨d,List.length_pos_iff.mp (by change 0 < (Ray.branch k (n+1)).length;rw [length];omega),instruction_eq k n d⟩⟩

theorem step (k n d) : program.exec (Ray.node k (n+1)) d (node k n d) :=
  ⟨List.length_pos_iff.mp (by change 0 < (Ray.branch k (n+1)).length;rw [length];omega),
    instruction_eq k n d⟩

theorem rising (k n d) : (node k n d).val < (node k n (d+1)).val := by
  change branch k n d < branch k n (d+1)
  rw [next]
  induction branch k n d with
  | nil => exact List.Lex.nil
  | cons x xs ih => exact List.Lex.cons ih

theorem criterion (k n) : Acc program.Step (Ray.node k (n+1)) ↔
    ∀ d, Acc program.Step (node k n (d+1)) := by
  refine ⟨fun a d => a.inv ⟨_,step k n _⟩,fun a => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (step k n d)]
  cases d with
  | zero => exact accessible_of_path (by rw [paths];exact rising k n 0) (a 0)
  | succ d => exact a d

theorem first_iff : Acc program.Step (Cross.child 2) ↔
    ∀ n d, Acc program.Step (node 2 n (d+1)) := by
  simp only [Ray.first_iff,criterion]

theorem limit (k n) (a : Acc program.Step (Ray.node k (n+1))) :
    before a = ⨆ d, before (a.inv ⟨d+1,step k n (d+1)⟩) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (step k n d)
    exact (Offset.rank_lt _ (a.inv ⟨d+1,step k n (d+1)⟩) (rising k n d)).trans_le
      (Ordinal.le_iSup (fun j => before (a.inv ⟨j+1,step k n (j+1)⟩)) d)
  · exact Ordinal.iSup_le fun d => (Offset.rank_lt _ a (One.sound ⟨d+1,step k n (d+1)⟩)).le

/-- Already the zero-th children at increasing depths are cofinal. -/
theorem interleave (k) : (Cross.child k).val < (Ray.node (k+1) 0).val := by
  change Cross.branch k < Ray.branch (k+1) 0
  rw [Ray.zero]
  induction Cross.branch k with
  | nil => exact List.Lex.nil
  | cons x xs ih => exact List.Lex.cons ih

theorem interleave_any (k d) : (Cross.child k).val < (Ray.node (k+1) d).val := by
  induction d with
  | zero => exact interleave k
  | succ d ih => exact lt_trans ih (Ray.rising _ d)

theorem cofinal (f : ℕ → ℕ) : Acc program.Step Cross.top ↔
    ∀ k, Acc program.Step (Ray.node (k+1) (f k)) := by
  refine ⟨fun a k => (a.inv ⟨_,Cross.step (k+1)⟩).inv ⟨_,Ray.step _ _⟩,fun a => ?_⟩
  constructor
  rintro y ⟨k,e⟩
  rw [Offset.unique e (Cross.step k)]
  exact accessible_of_path (by rw [paths];exact interleave_any k (f k)) (a k)

theorem envelope (f : ℕ → ℕ) (a : Acc program.Step Cross.top) :
    before a = ⨆ k, before ((cofinal f).mp a k) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨k,e⟩
    obtain rfl := Offset.unique e (Cross.step k)
    exact (Offset.rank_lt _ ((cofinal f).mp a k) (interleave_any k (f k))).trans_le
      (Ordinal.le_iSup (fun j => before ((cofinal f).mp a j)) k)
  · refine Ordinal.iSup_le fun k => (Offset.rank_lt _ a ?_).le
    exact lt_trans (One.sound ⟨_,Ray.step (k+1) (f k)⟩) (One.sound ⟨_,Cross.step (k+1)⟩)

theorem strict (wf : program.Terminates) : epsilon (Prime.zeroIndex+ω) < One.limit wf := by
  let _ := ordered wf
  have h : One.rank wf Band.endpoint.val = epsilon (Prime.zeroIndex+ω) := by
    rw [One.exact_rank,← type_subrel]
    exact Band.exact_rank
  rw [← h,One.exact_rank]
  exact typein_lt_type _ _

theorem lower_bound (wf : program.Terminates) :
    epsilon (Prime.zeroIndex+ω+1) ≤ One.limit wf := by
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  have h := strict wf
  rw [← e] at h ⊢
  exact Prime.normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (Prime.normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Cascade
