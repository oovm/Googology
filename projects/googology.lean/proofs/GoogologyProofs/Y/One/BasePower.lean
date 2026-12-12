import GoogologyProofs.Y.One.Index

noncomputable section
namespace Googology.Y.One.Prime
open Triangle Ordinal

variable {x : State} {n : ℕ}

theorem leaf (a : Acc program.Step x.val) (len : x.val.val.length = 1) :
    before a = ω ^ index x a := by
  have hw := legal x.val.property
  have u : (initial x.val.val).value 0 = 1 := by
    simp [initial,← List.head?_eq_getElem?,hw.2.resolve_left x.property.1]
  have empty (y : Term) (e : program.Step y x.val) : y.val = [] := by
    obtain ⟨d,_,b⟩ := e
    simp only [instruction,len,show 1-1 = (0 : ℕ) from rfl] at b
    rw [ite_eq_left (show x.val.val[0]?.getD 1 = 1 from u)] at b
    rw [← Option.some.inj b]
    exact List.eq_nil_of_length_eq_zero (by simp [len])
  have z : index x a = 0 := by
    apply le_bot_iff.mp
    exact (index_le a _).mpr fun y e => (y.property.1 (empty y.val e)).elim
  rw [z,opow_zero]
  apply le_antisymm
  · apply (Offset.rank_le _ _).mpr
    intro y e
    have h : before (a.inv e) ≤ 0 := by
      apply (Offset.rank_le _ _).mpr
      rintro _ ⟨_,ne,_⟩
      exact (ne (empty y e)).elim
    exact h.trans_lt zero_lt_one
  · have e := drop_step x.val x.property.1
    have l := (show (0 : Ordinal) ≤ before (a.inv e) from bot_le).trans_lt (Offset.rank_lt (a.inv e) a (sound e))
    simpa using Order.succ_le_iff.mpr l

theorem branching (len : x.val.val.length = n+1) (h : 2 < (initial x.val.val).value n)
    {u v : Term} {d} (e : program.exec x.val d u) (f : program.exec x.val (d+1) v) :
    WordLt u v := by
  have p := branches (Nat.le_succ _) e.2 f.2
  have lt : u.val.length < v.val.length := by
    let m := initial x.val.val
    have a : Anchored m n := anchored (legal x.val.property) len
    change 2 < m.value n at h
    obtain ⟨o,eq,l⟩ := resolve_ok d a (by omega)
    obtain ⟨b,eb,_⟩ := resolve_ok (d+1) a (by omega)
    have r := (resolve_agree (Nat.le_succ d) eq eb).1
    have size {y : Term} {k} {q : Output} (s : program.exec x.val k y)
        (g : resolve m n k = some q) : y.val.length = n+k*(n-q.root) := by
      have t : instruction x.val.val k = some y.val := s.2
      simp only [instruction,len,Nat.add_sub_cancel] at t
      change (if m.value n = 1 then _ else (resolve m n k).map _) = _ at t
      rw [ite_eq_right (by omega),g,Option.map_some] at t
      rw [← Option.some.inj t]
      simp [emit]
    rw [size e eq,size f eb,← r,Nat.succ_mul]
    omega
  have b := (below_iff (x := u) (y := v)).mpr (reach_prefix (legal v.property) p)
  exact lt_of_le_of_ne b (fun q => lt.ne (congrArg List.length q))

theorem limit_case (a : Acc program.Step x.val) (len : x.val.val.length = n+1)
    (h : 2 < (initial x.val.val).value n)
    (ih : ∀ y, ∀ e : machine.Step y x, before (a.inv e) = ω ^ index y (a.inv e)) :
    before a = ω ^ index x a := by
  have pick (d) : ∃ y : State, program.exec x.val d y.val := by
    obtain ⟨v,e,_⟩ := total x.val x.property.1 d
    exact ⟨⟨v,large (legal x.val.property) x.property len h e⟩,e⟩
  choose f ex using pick
  have e (d) : machine.Step (f d) x := ⟨d,ex d⟩
  let I := fun d => index (f d) (a.inv (e d))
  have rise (d) : I d < I (d+1) :=
    index_lt _ _ (branching len h (ex d) (ex (d+1)))
  have idx : index x a = ⨆ d, I d := by
    apply le_antisymm
    · apply (index_le a _).mpr
      rintro y ⟨d,u⟩
      have id : y = f d := Subtype.ext (Offset.unique u (ex d))
      subst y
      exact (rise d).trans_le (Ordinal.le_iSup I (d+1))
    · exact Ordinal.iSup_le fun d => (index_lt _ a (sound (e d))).le
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,u⟩
    obtain rfl := Offset.unique u (ex d)
    rw [ih _ (e d)]
    exact (isNormal_opow one_lt_omega0).strictMono (index_lt _ a (sound (e d)))
  · have power : ω ^ (⨆ d, I d) = ⨆ d, ω ^ I d :=
      (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [idx,power]
    apply Ordinal.iSup_le
    intro d
    exact (ih _ (e d)).symm.le.trans (Offset.rank_lt (a.inv (e d)) a (sound (e d))).le

end Googology.Y.One.Prime
