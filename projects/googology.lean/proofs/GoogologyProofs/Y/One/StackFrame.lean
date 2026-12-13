import GoogologyProofs.Y.One.Stack

noncomputable section
namespace Googology.Y.One.Stack
open Nest Ribbon Track Prime Triangle Ordinal

def ten : Term :=
  ⟨[1,3,2,5,4,8,10],Fan.lower_to (w := [1,3,2,5,4,8]) (c := 16)
    (Ray.node 2 2).property (by decide) (by decide)⟩

theorem ten_exec (d : ℕ) :
    instruction ten.val d = some ([1,3] ++ Pitch.chunks [2,5,4,8] 7 d) := by
  let t : Ctx 2 4 4 (wrap 4) := by
    simpa only [Nat.zero_add,List.nil_append,id_eq] using
      (Ctx.push Ctx.root (Scope.positive (Scope.nil 0)) (show 2 ≤ 4 by decide))
  have u : Ctx 2 6 2 (fun x => wrap 4 ([] ++ wrap 2 x)) :=
    .push t (Scope.positive (Scope.nil 0)) le_rfl
  have h := ground_run u (Scope.positive (Scope.nil 0)) 0 0 [1,3] trivial
  have e := h (legal ten.property) d
  change instruction ten.val d = some ([1,3] ++ up 0 (Pitch.chunks [2,5,4,8] 7 d)) at e
  simpa [up] using e

/-- In any compatible prefix we can append a run of marked cells
followed by their successor. The last marked cell is the copy root. -/
theorem repeat_run (i n : ℕ) : Core (i+1) (List.replicate (n+1) 2 ++ [3]) := by
  have pv := Track.positive (Fan.flat i (n+1))
  refine ⟨append_positive pv (by intro j l;change j < 1 at l;rw [show j = 0 by omega];decide),?_⟩
  intro Q q
  have r := root_wrap (by omega : 2 ≤ i+3) (List.replicate (n+1) 2 ++ [3])
  let f := fun d => wrap (i+3) (List.replicate n 2 ++ copies [2] d)
  refine local_limit (flatten q.1) r (g := f) ?_ ?_
  · intro s p _ _ d
    have e : ∀ u, up (s+1) (wrap (i+3) (List.replicate n 2 ++ u)) =
        up (s+1) (wrap (i+3) (List.replicate n 2)) ++ up (s+1+(i+3)) u := by
      intro u
      rw [wrap_plus,← Even.shifted (s+1) (i+3)]
      exact List.map_append
    unfold f
    rw [List.replicate_succ' (n := n),List.append_assoc,e,e,up_copies,
      ← List.append_assoc,← List.append_assoc]
    have h : Batch.Rooted [2+(s+1+(i+3))] (2+(s+1+(i+3))) :=
      ⟨by omega,rfl,by intro j l h;change j < 1 at h;omega⟩
    have out := Batch.repeat_eq h (p ++ up (s+1) (wrap (i+3) (List.replicate n 2))) d
    simpa [up,show 3+(s+1+(i+3)) = 2+(s+1+(i+3))+1 by omega] using out
  · intro d
    have eq : copies [2] d = List.replicate (d+1) 2 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [copies,ih,List.replicate_succ];rfl
    unfold f
    rw [eq,← List.replicate_add]
    exact (Fan.flat i _).2 _ q

/-- After any such run the unit rule is still available. -/
theorem frame_family (i n : ℕ) :
    Core (i+1) (List.replicate (n+1) 2 ++ [3] ++ [1]) :=
  Track.unit _ _ (repeat_run i n)

theorem seven_standard : Standard [1,3,2,5,4,8,9,7] := by
  have a : Standard ([1,3] ++ Pitch.chunks [2,5,4,8] 7 1) :=
    .next ten.property ⟨1,by decide,ten_exec 1⟩
  have b : Standard ([1,3,2,5,4,8,9] ++ [12]) :=
    prefix_standard a ⟨[11,15],rfl⟩
  exact Fan.lower_to (b := 7) b (by decide) (by decide)

def seven : State :=
  ⟨⟨_,seven_standard⟩,Spine.single_append Fan.primeHead.property (show 1 < 7 by decide)⟩

theorem seven_exec (d : ℕ) :
    instruction seven.val.val d = some ([1,3,2,5] ++ Pitch.chunks [4,8,9] 2 d) := by
  have h : Positive [2,3] := Track.positive (repeat_run 0 0)
  have a : Track.Path 3 4 3 3 [4,8,9] :=
    wrap_path (f := id) Ctx.root (by decide : 2 ≤ 3) h 3 (by decide)
  exact Track.expand (p := [1,3,2,5]) a (by decide) (by decide)
    (by
      let m := initial [1,3,2,5,4,8,9,7]
      have par : m.parent 4 = some 2 := by
        rw [Layer.parent,Layer.seek,show m.prior 4 = 3 by rfl,dite_eq_left (by decide),
          ite_eq_right (by change ¬ (0 < 5 ∧ 5 < 4);decide),Layer.seek,show m.prior 3 = 2 by rfl,
          dite_eq_left (by decide),ite_eq_left (by change 0 < 2 ∧ 2 < 4;decide)]
      change m.next.value 4 + 1 = 3
      simp only [Layer.next,par];rfl) (legal seven_standard) d

theorem seven_ranked : Scope.Ranked [1,5,6,4] := Track.descend (frame_family 0 0)

theorem seven_rank : ∃ a : Acc program.Step seven.val,
    before a = Double.H * weight seven_ranked.choose := by
  have h : Batch.Factor (block 0 [1,5,6,4]) (weight seven_ranked.choose) :=
    (seven_ranked.choose_spec Nest.native).2 0
  obtain ⟨a,e⟩ := h (p := Prime.seed 1) (z := seven) three_accessible rfl
  exact ⟨a,e.trans (congrArg (· * weight seven_ranked.choose) First.initial_type)⟩

theorem seven_acc : Acc program.Step seven.val := seven_rank.choose

theorem above_fan : Fan.height < before seven_acc :=
  Fan.exact_rank.symm.trans_lt (Offset.rank_lt Fan.accessible seven_acc
    (by change [1,3,2,5,4,8,9] < [1,3,2,5,4,8,9,7];decide))

theorem through_seven {x : Term} (h : x.val ≤ [1,3,2,5,4,8,9,7]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) seven_acc
  · rw [show x = seven.val from Subtype.ext e];exact seven_acc

theorem seven_weight : before seven_acc = weight seven_ranked.choose := by
  have h : before seven_acc = Double.H * weight seven_ranked.choose := seven_rank.choose_spec
  have u : 0 < seven_ranked.choose := by
    by_contra! le
    have eq : seven_ranked.choose = 0 := le_antisymm le bot_le
    have g : Double.H * Double.H < Fan.height :=
      Return.exact_rank.symm.trans_lt ((Offset.rank_lt Return.accessible Fan.accessible
        (by change [1,3,2,5] < [1,3,2,5,4,8,9];decide)).trans_eq Fan.exact_rank)
    rw [eq,weight,add_zero,Prime.epsilon_zero_type] at h
    exact g.not_ge (above_fan.le.trans_eq h)
  exact h.trans (Band.absorb (lt_add_of_pos_right _ u))

theorem seven_height (a : Acc calls.Step seven.val.val) : a.rank = weight seven_ranked.choose := by
  rw [single_height seven seven_acc a]
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index seven seven_acc = ω ^ (epsilon _)
  rw [← Prime.power,omega0_opow_epsilon]
  exact seven_weight

theorem seven_calls : Acc calls.Step seven.val.val :=
  ((split seven.val.property).mp ⟨_,seven_acc⟩).2

def tiles (d : ℕ) := Pitch.chunks [1,5,6] 2 d

theorem tiles_ranked (d : ℕ) : Scope.Ranked (tiles d) := by
  suffices ∀ Q, Good 0 Q → Stable Q (tiles d) from this _ (good 0) [] (Track.nil 0)
  have w : Core 1 [2,3] := repeat_run 0 0
  intro Q q
  induction d generalizing Q with
  | zero => exact w.2 Q q
  | succ d ih =>
    rw [tiles,Zeta.front]
    exact absorb (t := 2) (w := [2,3]) ⟨w.1,w.2 Q q⟩
      (ih _ (ready_lift (all_steps 0) (Track.forget q.1)))

def row (d : ℕ) := [1,3] ++ block 0 (tiles d)

theorem row_eq (d : ℕ) : row d = [1,3,2,5] ++ Pitch.chunks [4,8,9] 2 d := by
  change [1,3,2,5] ++ up 3 (Pitch.chunks [1,5,6] 2 d) = _
  rw [Even.shift_chunks];rfl

theorem row_next (d : ℕ) : row (d+1) = row d ++ up ((d+1)*2) [4,8,9] := by
  rw [row_eq,row_eq,Pitch.chunks,List.append_assoc]

theorem row_step (d : ℕ) : raw.exec seven.val.val d (row d) := by
  rw [row_eq]
  exact ⟨by decide,seven_exec d⟩

def entry (d : ℕ) : State := ⟨⟨_,.next seven_standard ⟨d,row_step d⟩⟩,
  large (legal seven_standard) seven.property (n := 7) rfl (by decide) (row_step d)⟩

/-- The next shifted copy starts above 5. Lower it to 5, duplicate
the whole suffix rooted at 4, then lower the second digit of that copy. -/
theorem inserted (d : ℕ) : Standard (row d ++ [4,6]) := by
  have h : Standard (row d ++ [4+(d+1)*2]) := by
    apply prefix_standard (entry (d+1)).val.property
    change _ <+: row (d+1)
    rw [row_next]
    exact ⟨[8+(d+1)*2,9+(d+1)*2],by rw [List.append_assoc];rfl⟩
  have start := Fan.lower_to (b := 5) h (by decide) (by omega)
  have desc (k : ℕ) : Batch.Rooted (Pitch.chunks [4,8,9] 2 k) 4 := by
    induction k with
    | zero =>
      refine ⟨by decide,rfl,fun i l b => ?_⟩
      change i < 3 at b
      rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide
    | succ k ih =>
      rw [Pitch.chunks]
      apply Tower.extend ih
      intro i hi
      change i < 3 at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [up] <;> omega
  have twice : Standard (row d ++ Pitch.chunks [4,8,9] 2 d) := by
    refine .next start ⟨1,by simp,?_⟩
    rw [row_eq]
    simpa only [copies,List.append_assoc] using Batch.repeat_eq (desc d) [1,3,2,5] 1
  have sub : [4,8] <+: Pitch.chunks [4,8,9] 2 d := by
    clear h start twice
    induction d with
    | zero => exact ⟨[9],rfl⟩
    | succ d ih => exact ih.trans (List.prefix_append _ _)
  have g : Standard (row d ++ [4] ++ [8]) := by
    rw [List.append_assoc]
    exact prefix_standard twice ((List.prefix_append_right_inj _).mpr sub)
  simpa [List.append_assoc] using Fan.lower_to (b := 6) g (by decide) (by decide)

def marker (d : ℕ) : State :=
  ⟨⟨_,inserted d⟩,by
    change Single (row d ++ [4,6])
    have h : Single (row d ++ [4] ++ [6]) := Spine.single_append
      (Spine.single_append (entry d).property (show 1 < 4 by decide)) (show 1 < 6 by decide)
    rwa [List.append_assoc] at h⟩

def markerRank (d : ℕ) := Zeta.bound (tiles_ranked d).choose

theorem marker_rank (d : ℕ) : ∃ a : Acc program.Step (marker d).val,
    before a = markerRank d := by
  have g : Batch.Factor (block 0 (tiles d ++ [1,3])) (weight (markerRank d)) :=
    (Zeta.advance (tiles_ranked d).choose_spec Nest.native).2 0
  have e : Graft.word (marker d) = [1,3] ++ block 0 (tiles d ++ [1,3]) := by
    change ([1,3] ++ block 0 (tiles d)) ++ [4,6] = _
    rw [Ribbon.join,List.append_assoc];rfl
  rw [markerRank,weight,Nest.absorb (Zeta.above _) (by
    have h := omega0_opow_epsilon (Zeta.bound (tiles_ranked d).choose);rwa [Zeta.fixed] at h)] at g
  simpa only [markerRank,Zeta.fixed] using Band.apply_factor (z := marker d) g
    (Nest.index_le.trans_lt (Zeta.above _)) e

theorem interleaved (d : ℕ) :
    WordLt (entry d).val (marker d).val ∧ WordLt (marker d).val (entry (d+1)).val := by
  constructor
  · change row d < row d ++ [4,6]
    have h : row d ++ [] < row d ++ [4,6] := by
      apply List.Lex.append_left
      exact .nil
    simpa using h
  · change row d ++ [4,6] < row (d+1)
    rw [row_next]
    exact Spine.at_digit (p := row d) (x := [6]) (y := [8+(d+1)*2,9+(d+1)*2])
      (show 4 < 4+(d+1)*2 by omega)

theorem seven_cofinal : before seven_acc = ⨆ d, markerRank d := by
  have edge (d) : program.Step (entry d).val seven.val := ⟨d,row_step d⟩
  apply le_antisymm
  · apply (Offset.rank_le seven_acc _).mpr
    rintro x ⟨d,e⟩
    have b : program.exec seven.val d (entry d).val := row_step d
    obtain rfl := Offset.unique e b
    obtain ⟨a,f⟩ := marker_rank d
    exact (Offset.rank_lt _ a (interleaved d).1).trans_le (f.le.trans (Ordinal.le_iSup markerRank d))
  · apply Ordinal.iSup_le
    intro d
    obtain ⟨a,f⟩ := marker_rank d
    exact f.ge.trans (Offset.rank_lt a seven_acc
      (lt_trans (interleaved d).2 (One.sound (edge (d+1))))).le

theorem seven_fixed : epsilon (before seven_acc) = before seven_acc := by
  rw [seven_cofinal]
  have h : epsilon (⨆ d, markerRank d) = ⨆ d, epsilon (markerRank d) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [markerRank,Zeta.fixed] using h

theorem next_fixed_le : nfp epsilon (Fan.height+1) ≤ seven_calls.rank := by
  rw [seven_height,← seven_weight]
  exact nfp_le_fp normal_epsilon.monotone (by
    rw [← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr above_fan) seven_fixed.le

/-- The same bound applies even when a state admits many labels. -/
theorem crossing_bound {L : Type} {lt : L → L → Prop} (D : calls.Descent lt)
    {a : L} (ha : Acc lt a) {k : ℕ} (big : 3 ≤ k) (g : Standard [1,3,k])
    (h : D.holds [1,3,k] a) : nfp epsilon (Fan.height+1) < ha.rank := by
  have c := D.accessible ha h
  let x : State := ⟨⟨_,g⟩,Spine.single_append (Prime.seed 1).property (show 1 < k by omega)⟩
  have base : Spine.Ready [1,3] := ⟨(One.seed 1).property,three_accessible⟩
  have b := (Spine.ready_iff g).mp (returns g c base)
  have l : Prime.Earlier seven x := by
    change [1,3,2,5,4,8,9,7] < [1,3,k]
    exact List.Lex.cons (List.Lex.cons (List.Lex.rel big))
  have cmp := Prime.index_lt (x := seven) (y := x) seven_acc b l
  rw [← single_height seven seven_acc seven_calls,← single_height x b c] at cmp
  exact (next_fixed_le.trans_lt cmp).trans_le (D.rank_le ha h)

end Googology.Y.One.Stack
