import GoogologyProofs.Y.One.LiftOffset
import GoogologyProofs.Y.One.Units

noncomputable section
namespace Googology.Y.One.Offset
open Triangle Ordinal
variable {x y z : Term}

theorem rank_at (a : Acc program.Step x) (b : Acc program.Step y) (h : WordLt x y) :
    letI := belowOrder b
    before a = typein (Prior y) ⟨x,h⟩ := by
  let _ := belowOrder a
  let _ := belowOrder b
  let e : Prior x ≃r Subrel (Prior y) (fun t => Prior y t ⟨x,h⟩) := {
    toEquiv := {
      toFun := fun t => ⟨⟨t.val,lt_trans t.property h⟩,t.property⟩
      invFun := fun t => ⟨t.val.val,t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }
  change type (Prior x) = _
  rw [← type_subrel]
  exact type_eq.mpr ⟨e⟩

theorem rank_lt (a : Acc program.Step x) (b : Acc program.Step y) (h : WordLt x y) :
    before a < before b := by
  let _ := belowOrder b
  rw [rank_at a b h]
  exact typein_lt_type _ _

theorem rank_le (b : Acc program.Step y) (c : Ordinal.{0}) :
    before b ≤ c ↔ ∀ x, ∀ e : program.Step x y, before (b.inv e) < c := by
  let _ := belowOrder b
  constructor
  · exact fun l _ e => (rank_lt _ b (sound e)).trans_le l
  intro all
  apply le_of_not_gt
  intro lt
  obtain ⟨u,eq⟩ := typein_surj (Prior y) lt
  obtain ⟨v,e,r⟩ := covers u.property
  have l := sound e
  have g : typein (Prior y) u ≤ typein (Prior y) ⟨v,l⟩ := by
    rcases r with eq | small
    · exact (congrArg (typein (Prior y)) (show u = ⟨v,l⟩ from Subtype.ext eq)).le
    · exact ((typein_lt_typein (Prior y)).mpr (show Prior y u ⟨v,l⟩ from small)).le
  rw [eq,← rank_at (b.inv e) b l] at g
  exact (all v e).not_ge g

theorem trace (eq : z.val = x.val ++ y.val) (ne : y.val ≠ []) (d : ℕ) :
    ∃ v w, program.exec y d v ∧ program.exec z d w ∧ w.val = x.val ++ v.val := by
  obtain ⟨v,h,_⟩ := total y ne d
  have g : Sequence.Legal (x.val ++ y.val) := eq ▸ legal z.property
  have f : raw.exec z.val d (x.val ++ v.val) := by
    rw [eq];exact append_exec g (legal y.property) h
  exact ⟨v,⟨_,.next z.property ⟨d,f⟩⟩,h,f,rfl⟩

theorem unique {u v w : Term} {d} (e : program.exec u d v) (f : program.exec u d w) : v = w :=
  Subtype.ext (Option.some.inj (e.2.symm.trans f.2))

theorem append_acc (a : Acc program.Step x) (b : Acc program.Step y)
    (eq : z.val = x.val ++ y.val) : Acc program.Step z := by
  induction b generalizing z with
  | intro y _ ih =>
    by_cases ne : y.val = []
    · rw [ne,List.append_nil] at eq
      rwa [show z = x from Subtype.ext eq]
    constructor
    rintro w ⟨d,e⟩
    obtain ⟨v,t,h,f,s⟩ := trace eq ne d
    rw [unique e f]
    exact ih v ⟨d,h⟩ s

theorem append_rank (a : Acc program.Step x) (b : Acc program.Step y)
    (eq : z.val = x.val ++ y.val) :
    before (append_acc a b eq) = before a + before b := by
  induction b generalizing z with
  | intro y prev ih =>
    have b : Acc program.Step y := .intro y prev
    have c := append_acc a b eq
    by_cases ne : y.val = []
    · have yz : before b = 0 := by
        apply le_bot_iff.mp
        apply (rank_le b _).mpr
        rintro _ ⟨_,live,_⟩
        exact (live ne).elim
      have same : z = x := Subtype.ext (by rw [eq,ne,List.append_nil])
      subst z
      exact (show before a = before a + before b by rw [yz,add_zero])
    apply le_antisymm
    · apply (rank_le c _).mpr
      rintro w ⟨d,e⟩
      obtain ⟨v,t,h,f,s⟩ := trace eq ne d
      obtain rfl := unique e f
      rw [ih v ⟨d,h⟩ s]
      exact (add_lt_add_iff_left _).mpr (rank_lt _ b (sound ⟨d,h⟩))
    · have le : before a ≤ before c := by
        obtain ⟨v,t,h,f,s⟩ := trace eq ne 0
        have l := rank_lt (append_acc a (b.inv ⟨0,h⟩) s) c (sound ⟨0,f⟩)
        rw [ih v ⟨0,h⟩ s] at l
        exact (le_add_right le_rfl).trans l.le
      suffices before b ≤ before c - before a from
        ((add_le_add_iff_left (before a)).mpr this).trans_eq (Ordinal.add_sub_cancel_of_le le)
      apply (rank_le b _).mpr
      rintro v ⟨d,e⟩
      obtain ⟨t,w,h,f,s⟩ := trace eq ne d
      obtain rfl := unique e h
      have l := rank_lt (append_acc a (b.inv ⟨d,e⟩) s) c (sound ⟨d,f⟩)
      rw [ih v ⟨d,e⟩ s] at l
      apply (add_lt_add_iff_left (before a)).mp
      rw [Ordinal.add_sub_cancel_of_le le]
      exact l

end Googology.Y.One.Offset
