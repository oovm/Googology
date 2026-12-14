import GoogologyProofs.Y.One.SumStep

noncomputable section
namespace Googology.Y.One.SumRow
open Triangle Ordinal

variable {x : Term} {s : Spine.Word}

theorem native (a : Acc program.Step x) : a.rank = before a := by
  induction a with
  | intro x prev ih =>
    have a : Acc program.Step x := .intro x prev
    apply le_antisymm
    · rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,e⟩
      exact Order.succ_le_iff.mpr ((ih y e).trans_lt (Offset.rank_lt _ a (sound e)))
    · apply (Offset.rank_le a _).mpr
      intro y e
      exact (ih y e).symm.trans_lt (a.rank_lt_of_rel e)

/-- 源在 [1] 处多出一次返回。所有其他步骤都消耗
一条真正的后缀指令，索引可能不同。 -/
theorem recover (b : Acc Suffix.machine.Step s) (h : Tracks x.val s) :
    ∃ a : Acc program.Step x, a.rank ≤ 1 + b.rank := by
  exact Cell.simulated (fun z u => Tracks z.val u) (by
    intro z y u g e ne
    exact g.step (One.legal z.property) e ne) b h

theorem iff_seed (n : ℕ) :
    Acc Suffix.machine.Step [n+5] ↔ Acc program.Step (One.seed (n+1)) :=
  ⟨fun b => (recover b (seed n)).choose,Cell.embed n⟩

theorem upper (n : ℕ) (a : Acc program.Step (One.seed (n+1)))
    (b : Acc Suffix.machine.Step [n+5]) : b.rank ≤ a.rank := by
  cases n with
  | zero =>
    rw [native a]
    exact (Grid.five_height.trans One.First.initial_type.symm).le
  | succ n =>
    rw [Acc.rank_eq b,native a]
    apply Ordinal.iSup_le
    rintro ⟨s,d,e⟩
    apply Order.succ_le_iff.mpr
    obtain rfl := (Cell.branches _ _ _).mp e
    have z := accessible_of_path (a := Cell.host n d) (by rw [paths];exact Cell.below n d) a
    exact (Suffix.forget.rank_le z (Cell.simulate n d)).trans_lt
      ((native z).trans_lt (Offset.rank_lt z a (Cell.below n d)))

theorem exact_rank (n : ℕ) (a : Acc program.Step (One.seed (n+1)))
    (b : Acc Suffix.machine.Step [n+5]) : b.rank = a.rank := by
  refine le_antisymm (upper n a b) ?_
  have h : a.rank ≤ 1 + b.rank := (recover b (seed n)).choose_spec
  have big : ω ≤ a.rank := by
    have u : Acc program.Step (One.seed 0) := through_three (by change [1,2] ≤ [1,3];decide)
    have e := Spine.two.power u rfl
    rw [opow_one] at e
    rw [native]
    exact e.ge.trans (Offset.rank_lt u a (by
      change [1,2] < [1,n+3]
      exact List.Lex.cons (.rel (by omega)))).le
  have t : ω ≤ b.rank := by
    by_contra! lt
    obtain ⟨m,eq⟩ := lt_omega0.mp lt
    rw [eq,← Nat.cast_one (R := Ordinal),← Nat.cast_add] at h
    exact (natCast_lt_omega0 _).not_ge (big.trans h)
  rwa [one_add_of_omega0_le t] at h

theorem height (wf : program.Terminates) (n : ℕ) :
    Cell.height wf n = One.rank wf (One.seed (n+1)) :=
  SumRow.exact_rank n (wf.apply _) (Cell.termination.mp wf n)

/-- 每条实际分支都有一个单块见证。分隔符
在原生单块索引之下插入一个 ω 的幂。 -/
theorem branch_index (n d : ℕ) (a : Acc program.Step (One.seed (n+2)))
    (c : Acc Suffix.machine.Step (Cell.branch (n+1) d)) :
    ω ^ c.rank < Prime.index (Prime.seed (n+2)) a := by
  let x := Cell.top n d
  let y : Prime.State := ⟨Cell.host n d,(Cell.tail (n+1) d).single x.property⟩
  have ax : Acc program.Step x.val := a.inv ⟨d,by simp [One.seed],seed_instruction (n+2) d⟩
  have ay : Acc program.Step y.val := accessible_of_path (by rw [paths];exact Cell.below n d) a
  have e := Suffix.index (Cell.tail (n+1) d) (p := x) (z := y) rfl ax c ay
  have l := Prime.index_lt (x := y) (y := Prime.seed (n+2)) ay a (Cell.below n d)
  rw [e] at l
  exact lt_of_le_of_lt le_add_self l

theorem index (n : ℕ) (a : Acc program.Step (One.seed (n+1))) :
    Prime.index (Prime.seed (n+1)) a = a.rank := by
  have p : a.rank = ω ^ Prime.index (Prime.seed (n+1)) a :=
    (native a).trans (Prime.power (Prime.seed (n+1)) a)
  refine le_antisymm ((isNormal_opow one_lt_omega0).strictMono.le_apply.trans_eq p.symm) ?_
  cases n with
  | zero =>
    rw [native,Prime.three_index]
    exact One.First.initial_type.le
  | succ n =>
    have b := Cell.embed (n+1) a
    rw [← exact_rank _ a b,Acc.rank_eq b]
    apply Ordinal.iSup_le
    rintro ⟨s,d,e⟩
    apply Order.succ_le_iff.mpr
    obtain rfl := (Cell.branches _ _ _).mp e
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply.trans_lt
      (branch_index n d a (b.inv ⟨d,e⟩))

theorem fixed (n : ℕ) (a : Acc program.Step (One.seed (n+1))) : ω ^ a.rank = a.rank := by
  have p : a.rank = ω ^ Prime.index (Prime.seed (n+1)) a :=
    (native a).trans (Prime.power (Prime.seed (n+1)) a)
  rw [index] at p
  exact p.symm

theorem call_height (n : ℕ) (a : Acc program.Step (One.seed (n+1)))
    (c : Acc Stack.calls.Step [1,n+3]) : c.rank = a.rank :=
  (Stack.single_height (Prime.seed (n+1)) a c).trans (index n a)

/-- 两台机器在有限宽度下就已经交错。不需要种子
可达性就能把后缀分支放在下一个宽度之下。 -/
theorem tracked_branch (n d : ℕ) :
    Tracks (Cell.top n d).val.val (Cell.branch (n+1) d) := by
  obtain ⟨u,f,g⟩ := (seed (n+1)).active (One.legal (One.seed (n+2)).property)
    (by change 1 < n+4;omega) (seed_instruction (n+2) d)
  rw [← (Cell.branches _ _ _).mp f]
  exact g

theorem between (n d : ℕ) : WordLt (Cell.host n d) (Cell.top n (d+1)).val := by
  change geometric (n+3) d ++ 2 :: Cell.branch (n+1) d < geometric (n+3) (d+1)
  rw [geometric,geometric,List.range_succ (n := d+1),List.map_append,List.map_singleton]
  apply List.Lex.append_left
  apply List.Lex.rel
  exact (show 2 < (n+3)^1 by simp).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem interleave (n d : ℕ) (a : Acc program.Step (Cell.top n (d+1)).val) :
    ∃ c : Acc Suffix.machine.Step (Cell.branch (n+1) d),
      ∃ b : Acc program.Step (Cell.top n d).val,
        b.rank ≤ 1 + c.rank ∧ ω ^ c.rank < Prime.index (Cell.top n (d+1)) a := by
  let x := Cell.top n d
  let y : Prime.State := ⟨Cell.host n d,(Cell.tail (n+1) d).single x.property⟩
  have ay : Acc program.Step y.val := accessible_of_path (by rw [paths];exact between n d) a
  have c := Suffix.forget.accessible ay (Cell.simulate n d)
  obtain ⟨b,h⟩ := recover (x := x.val) c (tracked_branch n d)
  have e := Suffix.index (Cell.tail (n+1) d) (p := x) (z := y) rfl b c ay
  have l := Prime.index_lt (x := y) (y := Cell.top n (d+1)) ay a (between n d)
  rw [e] at l
  exact ⟨c,b,h,lt_of_le_of_lt le_add_self l⟩

/-- [6] 的第二个子节点必须为整个原生段（直到 [1,3,9]）
付出代价，而不仅仅是先前求值的 [5] 分支。 -/
theorem second (b : Acc Suffix.machine.Step [5,14]) :
    before Stack.seven_acc < b.rank := by
  have t : Tracks (Cell.top 0 2).val.val [5,14] := by
    refine ⟨rfl,fun i l => ?_⟩
    change i < 3 at l
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
  obtain ⟨a,h⟩ := recover (x := (Cell.top 0 2).val) b t
  have lt : before Stack.seven_acc < a.rank := by
    rw [native]
    exact Offset.rank_lt Stack.seven_acc a (by change [1,3,2,5,4,8,9,7] < [1,3,9];decide)
  have big : ω ≤ before Stack.seven_acc := by
    have u := omega0_lt_epsilon (before Stack.seven_acc)
    rw [Stack.seven_fixed] at u
    exact u.le
  have abs : 1 + before Stack.seven_acc = before Stack.seven_acc := one_add_of_omega0_le big
  rw [← abs] at lt
  exact (add_lt_add_iff_left _).mp (lt.trans_le h)

theorem certificate {L : Type} {lt : L → L → Prop} (D : Suffix.machine.Descent lt)
    {x : L} (a : Acc lt x) (h : D.holds [5,14] x) : before Stack.seven_acc < a.rank :=
  (second (D.accessible a h)).trans_le (D.rank_le a h)

end Googology.Y.One.SumRow
