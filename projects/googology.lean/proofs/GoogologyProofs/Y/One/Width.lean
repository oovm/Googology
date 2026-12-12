import GoogologyProofs.Y.One.Local

noncomputable section
namespace Googology.Y.One.Triangle
open Ordinal

variable {w : Term}

theorem localOrder (h : (localVM w).Terminates) : IsWellOrder (Fiber w) (Inside w) where
  wf := (local_iff w).mp h
  trichotomous _ _ a b := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt b) (le_of_not_gt a)))

def width (h : (localVM w).Terminates) : Ordinal.{0} :=
  letI := localOrder h
  type (Inside w)

def localRank (h : (localVM w).Terminates) := (localVM w).ordinalRank h

theorem local_exact (h : (localVM w).Terminates) (x : Fiber w) :
    letI := localOrder h
    localRank h x = typein (Inside w) x := by
  let _ := localOrder h
  have s : (localVM w).Sound (Inside w) := fun _ _ e => sound e
  apply ((localVM w).covers_iff_rank h (Inside w) s).mp _ x
  exact ((localVM w).covers_iff_paths (Inside w) h s (fun l r => lt_trans l r)).mpr (local_paths w)

def stages (w : Term) (live : w.val ≠ []) (d : ℕ) : Fiber w :=
  ⟨point w live d,in_block live d⟩

theorem width_eq (live : w.val ≠ []) (h : (localVM w).Terminates) :
    width h = ⨆ d, localRank h (stages w live d) := by
  let _ := localOrder h
  apply le_antisymm
  · apply le_of_not_gt
    intro l
    obtain ⟨x,e⟩ := typein_surj (Inside w) l
    obtain ⟨d,g⟩ := block_cofinal live x.property
    have rr : typein (Inside w) x < typein (Inside w) (stages w live d) :=
      (typein_lt_typein _).mpr g
    rw [e,← local_exact h] at rr
    exact rr.not_ge (Ordinal.le_iSup (fun i => localRank h (stages w live i)) d)
  · apply Ordinal.iSup_le
    intro d
    rw [local_exact]
    exact (typein_lt_type _ _).le

theorem omega_le (live : w.val ≠ []) (h : (localVM w).Terminates) : ω ≤ width h := by
  let _ := localOrder h
  let emb : (fun a b : ℕ => a < b) ↪r Inside w :=
    RelEmbedding.ofMonotone (stages w live) (fun _ _ lt => point_lt live lt)
  rw [← type_nat_lt]
  exact emb.ordinal_type_le

theorem width_limit (live : w.val ≠ []) (h : (localVM w).Terminates) :
    Order.IsSuccLimit (width h) := by
  let _ := localOrder h
  refine Ordinal.isSuccLimit_iff.mpr ⟨(omega0_pos.trans_le (omega_le live h)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a ha
  obtain ⟨x,e⟩ := typein_surj (Inside w) ha
  obtain ⟨d,g⟩ := block_cofinal live x.property
  have lt : typein (Inside w) x < typein (Inside w) (stages w live d) :=
    (typein_lt_typein _).mpr g
  rw [e] at lt
  exact (Order.succ_le_iff.mpr lt).trans_lt (typein_lt_type _ _)

abbrev Below (x : Term) := {v : Term // WordLt v x}
abbrev Prior (x : Term) := Subrel WordLt (fun v => WordLt v x)

theorem belowOrder {x : Term} (a : Acc program.Step x) : IsWellOrder (Below x) (Prior x) where
  wf := by
    constructor
    intro t
    have p : program.Steps t.val x := by rw [paths];exact t.property
    have q : Acc WordLt t.val := by
      have tr : Acc program.Steps (t.val : Term) := (accessible_of_path p a).transGen
      exact (congrArg (fun r => Acc r (t.val : Term)) paths).mp tr
    exact InvImage.accessible (r := WordLt) (a := t) Subtype.val q
  trichotomous _ _ u v := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt v) (le_of_not_gt u)))

def before {x : Term} (a : Acc program.Step x) : Ordinal.{0} :=
  letI := belowOrder a
  type (Prior x)

def join (w : Term) : Sum (Below (raise w)) (Fiber w) → Below (raise (successor w))
  | .inl x => ⟨x.val,lt_trans x.property (bottom w).2⟩
  | .inr y => ⟨y.val,y.property.2⟩

theorem join_order {x y : Sum (Below (raise w)) (Fiber w)} :
    Prior (raise (successor w)) (join w x) (join w y) ↔ Sum.Lex (Prior (raise w)) (Inside w) x y := by
  cases x <;> cases y
  · exact ⟨fun l => .inl l,fun l => by cases l;assumption⟩
  · rename_i a b
    exact ⟨fun _ => .sep _ _,fun _ => lt_of_lt_of_le a.property b.property.1⟩
  · rename_i a b
    exact ⟨fun l => (not_lt_of_ge a.property.1 (lt_trans l b.property)).elim,fun l => by cases l⟩
  · exact ⟨fun l => .inr l,fun l => by cases l;assumption⟩

theorem join_bijective (w) : Function.Bijective (join w) := by
  constructor
  · intro x y e
    have eq := congrArg Subtype.val e
    cases x <;> cases y
    · exact congrArg Sum.inl (Subtype.ext eq)
    · rename_i a b
      change a.val = b.val at eq
      exact ((not_lt_of_ge b.property.1) (eq ▸ a.property : WordLt b.val (raise w))).elim
    · rename_i a b
      change a.val = b.val at eq
      exact ((not_lt_of_ge a.property.1) (eq.symm ▸ b.property : WordLt a.val (raise w))).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  · intro t
    rcases lt_or_ge t.val.val (raise w).val with lt | ge
    · exact ⟨.inl ⟨t.val,lt⟩,rfl⟩
    · exact ⟨.inr ⟨t.val,ge,t.property⟩,rfl⟩

def joinIso (w) : Sum.Lex (Prior (raise w)) (Inside w) ≃r Prior (raise (successor w)) where
  toEquiv := Equiv.ofBijective (join w) (join_bijective w)
  map_rel_iff' := join_order

theorem successor_width (a : Acc program.Step (raise (successor w))) :
    before a = before (accessible_of_path (a := raise w) (by rw [paths];exact (bottom w).2) a) + width (local_of_acc a) := by
  let _ := belowOrder a
  have b : Acc program.Step (raise w) :=
    accessible_of_path (by rw [paths];exact (bottom w).2) a
  let _ := belowOrder b
  let _ := localOrder (local_of_acc a)
  change type (Prior (raise (successor w))) = type (Prior (raise w)) + type (Inside w)
  rw [type_eq.mpr ⟨(joinIso w).symm⟩,type_sum_lex]

end Googology.Y.One.Triangle
