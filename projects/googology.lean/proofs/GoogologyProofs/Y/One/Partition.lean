import GoogologyProofs.Y.One.Block

namespace Googology.Y.One.Triangle

theorem bottom (x : Term) : Block x (raise x) :=
  ⟨le_rfl, strict (sound ((successor_step x x).mpr rfl))⟩

theorem drop_raised (x : Term) : (raise (successor x)).val.dropLast = (raise x).val := by
  change (encode (x.val ++ [1])).dropLast = _
  rw [← drop,List.dropLast_concat]
  rfl

theorem induced_prefix (x : Term) : (raise x).val <+: (raise (successor x)).val :=
  drop_raised x ▸ List.dropLast_prefix _

theorem anchored_block {w x : Term} (h : Block w x) : (raise w).val <+: x.val := by
  have p := (below_iff (x := x) (y := raise (successor w))).mp (le_of_lt h.2)
  rcases barrier (One.legal (raise (successor w)).property) (induced_prefix w) p with l | r
  · rw [le_antisymm ((below_iff (x := x) (y := raise w)).mpr l) h.1]
  · exact r

theorem stays {w x y : Term} (h : Block w x) (ne : x ≠ raise w) (e : program.Step y x) :
    Block w y := by
  have pre := anchored_block h
  have l : (raise w).val.length < x.val.length :=
    lt_of_not_ge fun le => ne (Subtype.ext (pre.eq_of_length_le le).symm)
  have p : (raise w).val <+: x.val.dropLast := by
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    rw [List.getElem?_dropLast,ite_eq_left (by omega)]
    exact List.prefix_iff_getElem?.mp pre _ hi
  exact ⟨(below_iff (x := raise w) (y := y)).mpr
    (reach_prefix (One.legal y.property) (p.trans (unchanged (One.legal x.property) e))),
    lt_trans (sound e) h.2⟩

theorem exits {x y : Term} (e : program.Step y (raise x)) :
    ∃ z, program.Step z x ∧ Block z y := by
  obtain ⟨d,ne,eq⟩ := e
  have live : x.val ≠ [] := by
    intro f
    exact ne (by change encode x.val = [];rw [f];rfl)
  let n := x.val.length-1
  have len : x.val.length = n+1 := by have := List.length_pos_iff.mpr live;omega
  have a := One.legal x.property
  by_cases u : (initial x.val).value n = 1
  · obtain ⟨z,rfl⟩ := predecessor (x := x) ⟨live,u⟩
    refine ⟨z,(successor_step _ _).mpr rfl,?_⟩
    have step : program.Step y (raise (successor z)) := ⟨d,ne,eq⟩
    have p := unchanged (One.legal (raise (successor z)).property) step
    rw [drop_raised] at p
    exact ⟨(below_iff (x := raise z) (y := y)).mpr (reach_prefix (One.legal y.property) p),
      sound step⟩
  · have pos := (anchored a len).pos n le_rfl
    obtain ⟨v,ev⟩ := progress a live d
    let z : Term := ⟨v,.next x.property ⟨d,ev⟩⟩
    change instruction (encode x.val) d = some y.val at eq
    have out : instruction x.val d = some v := ev.2
    rw [commute a len (by omega),out,Option.map_some] at eq
    have same : y = raise z := Subtype.ext (Option.some.inj eq).symm
    exact ⟨z,⟨d,ev⟩,same.symm ▸ bottom z⟩

theorem project_step {w x y : Term} (h : Block w x) (e : program.Step y x) :
    ∃ z, Block z y ∧ (z = w ∨ program.Step z w) := by
  by_cases b : x = raise w
  · subst x
    obtain ⟨z,edge,p⟩ := exits e
    exact ⟨z,p,.inr edge⟩
  · exact ⟨w,stays h b e,.inl rfl⟩

theorem partition (x : Term) : ∃! w, Block w x := by
  suffices ∃ w, Block w x by
    obtain ⟨w,h⟩ := this
    exact ⟨w,h,fun _ g => unique g h⟩
  obtain ⟨n,p⟩ := seed_cofinal x
  have above : program.Steps x (raise (One.seed n)) := by
    rw [paths,raise_seed]
    exact lt_trans p (sound (a := One.seed n) (b := One.seed (n+1)) (seed_step n))
  clear p
  induction above using Relation.TransGen.head_induction_on with
  | single e =>
    obtain ⟨w,_,b⟩ := exits e
    exact ⟨w,b⟩
  | head e _ ih =>
    obtain ⟨w,h⟩ := ih
    obtain ⟨z,b,_⟩ := project_step h e
    exact ⟨z,b⟩

noncomputable def project (x : Term) := (partition x).choose
theorem projects (x : Term) : Block (project x) x := (partition x).choose_spec.1

theorem retract (x : Term) : project (raise x) = x := unique (projects _) (bottom x)

theorem project_lt {x y : Term} : WordLt (project x) y ↔ WordLt x (raise y) := by
  refine ⟨fun l => lt_of_lt_of_le (projects x).2 (monotone (succ_le l)),fun l => ?_⟩
  exact lt_of_not_ge fun h => (not_le_of_gt l) ((monotone h).trans (projects x).1)

theorem below_iff_block {x y : Term} :
    WordLt x (raise y) ↔ ∃ w, WordLt w y ∧ Block w x := by
  refine ⟨fun h => ⟨_,project_lt.mpr h,projects _⟩,?_⟩
  rintro ⟨w,l,h⟩
  exact lt_of_lt_of_le h.2 (monotone (succ_le l))

theorem projection {x y : Term} (e : program.Step y x) :
    (project y = project x ∧ x ≠ raise (project x)) ∨
    (program.Step (project y) (project x) ∧ x = raise (project x)) := by
  by_cases b : x = raise (project x)
  · have step : program.Step y (raise (project x)) := b ▸ e
    obtain ⟨z,h,f⟩ := exits step
    have eq := unique (projects _) f
    exact .inr ⟨eq.symm ▸ h,b⟩
  · exact .inl ⟨unique (projects _) (stays (projects x) b e),b⟩

end Googology.Y.One.Triangle
