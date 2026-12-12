import GoogologyProofs.Z2.Digits

noncomputable section
namespace Googology.Z2.Digits
open Ordinal

variable {P : Presentation} {a : O}

/-- A finite support is bounded in a proper initial segment at a limit. -/
theorem bounded (l : Order.IsSuccLimit a) (x : Slice P a) :
    ∃ b, b < a ∧ Below P b x.val := by
  obtain ⟨n,e⟩ := x.property.1
  have aux (k : ℕ) : ∃ b, b < a ∧ ∀ i, i < k → b ≤ typein P.earlier i → x.val i = 0 := by
    induction k with
    | zero => exact ⟨0,(Ordinal.isSuccLimit_iff.mp l).1.bot_lt,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨b,h,g⟩ := ih
      by_cases p : typein P.earlier k < a
      · refine ⟨max b (Order.succ (typein P.earlier k)),max_lt h (l.succ_lt p),?_⟩
        intro i hi le
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with v | rfl
        · exact g i v ((le_max_left _ _).trans le)
        · exact ((Order.lt_succ _).not_ge ((le_max_right _ _).trans le)).elim
      · refine ⟨b,h,fun i hi le => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with v | rfl
        · exact g i v le
        · exact x.property.2 _ (le_of_not_gt p)
  obtain ⟨b,h,g⟩ := aux n
  exact ⟨b,h,fun i hi => (lt_or_ge i n).elim (fun u => g _ u hi) (e _)⟩

theorem empty_order (P : Presentation) : IsWellOrder (Slice P 0) (Earlier P 0) := by
  have same (x : Slice P 0) (i) := x.property.2 i bot_le
  exact {
    trichotomous := fun x y _ _ => Subtype.ext (funext fun i => (same x i).trans (same y i).symm)
    wf := ⟨fun x => Acc.intro _ (fun y ⟨i,h,_⟩ => by rw [same,same] at h;omega)⟩ }

theorem step_order {i : ℕ} (e : typein P.earlier i = a)
    (h : IsWellOrder (Slice P a) (Earlier P a)) :
    IsWellOrder (Slice P (Order.succ a)) (Earlier P (Order.succ a)) where
  wf := by
    let _ := h
    exact Subrelation.wf (r := InvImage (Prod.Lex (fun m n : ℕ => m < n) (Earlier P a))
      (splitOrder e)) (fun g => (splitOrder e).map_rel_iff.mpr g) (InvImage.wf _ IsWellOrder.wf)
  trichotomous x y l r := by
    let _ := h
    apply (splitOrder e).injective
    exact (inferInstance : IsWellOrder _ (Prod.Lex (fun m n : ℕ => m < n)
      (Earlier P a))).trichotomous _ _
        (fun g => l ((splitOrder e).map_rel_iff.mp g)) (fun g => r ((splitOrder e).map_rel_iff.mp g))

theorem limit_order (l : Order.IsSuccLimit a)
    (h : ∀ b, b < a → IsWellOrder (Slice P b) (Earlier P b)) :
    IsWellOrder (Slice P a) (Earlier P a) where
  wf := by
    constructor
    intro x
    obtain ⟨b,u,s⟩ := bounded l x
    let t := inclusion P u.le
    suffices ∀ y, Acc (Earlier P a) (t y) from this ⟨x.val,x.property.1,s⟩
    intro y
    induction y using (h b u).wf.induction with
    | h y ih =>
      constructor
      intro z e
      obtain ⟨v,rfl⟩ := t.mem_range_of_rel e
      exact ih v (t.map_rel_iff.mp e)
  trichotomous x y l₁ l₂ := by
    obtain ⟨b,u,s⟩ := bounded l x
    obtain ⟨c,v,t⟩ := bounded l y
    let f := inclusion P (max_lt u v).le
    have hx : Below P (max b c) x.val := fun i e => s i ((le_max_left _ _).trans e)
    have hy : Below P (max b c) y.val := fun i e => t i ((le_max_right _ _).trans e)
    exact congrArg f ((h _ (max_lt u v)).trichotomous
      ⟨x.val,x.property.1,hx⟩ ⟨y.val,y.property.1,hy⟩ l₁ l₂)

theorem measure (P : Presentation) (a : O) (le : a ≤ P.height) :
    ∃ h : IsWellOrder (Slice P a) (Earlier P a), @type _ (Earlier P a) h = ω ^ a := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    let _ := empty_order P
    refine ⟨empty_order P,?_⟩
    rw [opow_zero,type_eq_one_iff_unique]
    let z : Slice P 0 := ⟨fun _ => 0,⟨0,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    exact ⟨⟨⟨z⟩,fun x => Subtype.ext (funext fun i => x.property.2 i bot_le)⟩⟩
  | add_one b ih =>
    have u : b < P.height := (Order.lt_succ b).trans_le le
    obtain ⟨i,e⟩ := typein_surj P.earlier u
    obtain ⟨w,eq⟩ := ih u.le
    let _ := w
    let _ := step_order e w
    refine ⟨step_order e w,?_⟩
    change type (Earlier P (Order.succ b)) = ω ^ (b+1)
    rw [type_eq.mpr ⟨splitOrder e⟩,type_prod_lex,type_nat_lt,eq,opow_add_one]
  | limit b l ih =>
    have w (c) (t : c < b) := (ih c t (t.le.trans le)).choose
    have eq (c) (t : c < b) : @type _ (Earlier P c) (w c t) = ω ^ c :=
      (ih c t (t.le.trans le)).choose_spec
    let _ := limit_order l w
    refine ⟨limit_order l w,le_antisymm ?_ ?_⟩
    · apply le_of_not_gt
      intro g
      obtain ⟨x,k⟩ := typein_surj (Earlier P b) g
      obtain ⟨c,t,s⟩ := bounded l x
      let _ := w c t
      let y : Slice P c := ⟨x.val,x.property.1,s⟩
      have e := typein_apply (inclusion P t.le) y
      have r : typein (Earlier P c) y = ω ^ b := e.symm.trans k
      have u := typein_lt_type (Earlier P c) y
      rw [r,eq c t] at u
      exact (opow_le_opow_right omega0_pos t.le).not_gt u
    · apply (opow_le_of_isSuccLimit omega0_pos.ne' l).mpr
      intro c t
      let _ := w c t
      rw [← eq c t]
      exact (inclusion P t.le).ordinal_type_le

abbrev Vector (P : Presentation) := Slice P P.height
abbrev Before (P : Presentation) := Earlier P P.height

instance ordered (P : Presentation) : IsWellOrder (Vector P) (Before P) :=
  (measure P P.height le_rfl).choose

theorem height (P : Presentation) : type (Before P) = ω ^ P.height :=
  (measure P P.height le_rfl).choose_spec

def machine (P : Presentation) : VM (Vector P) ℕ where
  exec x i y := y.val i < x.val i ∧ ∀ j, P.earlier i j → y.val j = x.val j

theorem paths (P : Presentation) : (machine P).Steps = Before P := by
  funext x y
  apply propext
  exact ⟨(machine P).sound_paths (Before P) (fun _ _ e => e) (fun a b => _root_.trans a b),
    fun e => .single e⟩

theorem terminates (P : Presentation) : (machine P).Terminates :=
  (ordered P).wf

theorem rank (P : Presentation) (x : Vector P) :
    (machine P).ordinalRank (terminates P) x = typein (Before P) x :=
  ((machine P).covers_iff_rank (terminates P) (Before P) (fun _ _ h => h)).mp
    (fun _ _ l => ⟨_,l,.inl rfl⟩) x

end Googology.Z2.Digits
