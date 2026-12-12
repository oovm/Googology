import GoogologyProofs.Z2.Address

namespace Googology.Z2.Scan
variable {A : Type} [Primcodable A] {p q : A → Prop}

theorem conj (h : ComputablePred p) (k : ComputablePred q) :
    ComputablePred (fun x => p x ∧ q x) := by
  obtain ⟨f,c,rfl⟩ := ComputablePred.computable_iff.mp h
  obtain ⟨g,d,rfl⟩ := ComputablePred.computable_iff.mp k
  refine ComputablePred.computable_iff.mpr ⟨_,c.cond d (Computable.const false),?_⟩
  funext x
  cases h : f x <;> simp [h]

theorem disj (h : ComputablePred p) (k : ComputablePred q) :
    ComputablePred (fun x => p x ∨ q x) := by
  obtain ⟨f,c,rfl⟩ := ComputablePred.computable_iff.mp h
  obtain ⟨g,d,rfl⟩ := ComputablePred.computable_iff.mp k
  refine ComputablePred.computable_iff.mpr ⟨_,c.cond (Computable.const true) d,?_⟩
  funext x
  cases h : f x <;> simp [h]

theorem equivalent (h : ComputablePred p) (e : ∀ x, p x ↔ q x) : ComputablePred q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

def scan (f : A × ℕ → Bool) (x : A) (n : ℕ) : Bool :=
  Nat.rec true (fun i acc => bif f (x,i) then acc else false) n

omit [Primcodable A] in
theorem correct (f : A × ℕ → Bool) (x : A) (n : ℕ) :
    scan f x n = true ↔ ∀ i, i < n → f (x,i) = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change (bif f (x,n) then scan f x n else false) = true ↔ _
    rw [Nat.forall_lt_succ_right]
    cases f (x,n) <;> simp [ih]

theorem bounded {r : A × ℕ → Prop} {n : A → ℕ} (b : Computable n) (h : ComputablePred r) :
    ComputablePred (fun x => ∀ i, i < n x → r (x,i)) := by
  obtain ⟨f,c,rfl⟩ := ComputablePred.computable_iff.mp h
  have step : Computable₂ (fun x : A => fun t : ℕ × Bool => bif f (x,t.1) then t.2 else false) :=
    Computable₂.mk ((c.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))).cond
      (Computable.snd.comp Computable.snd) (Computable.const false))
  have run : Computable (fun x => scan f x (n x)) :=
    b.nat_rec (Computable.const true) step
  exact ComputablePred.computable_iff.mpr ⟨_,run,funext fun x => propext (correct f x (n x)).symm⟩

theorem someBound {r : A × ℕ → Prop} {n : A → ℕ} (b : Computable n) (h : ComputablePred r) :
    ComputablePred (fun x => ∃ i, i < n x ∧ r (x,i)) := by
  apply equivalent (bounded b h.not).not
  intro x
  simp only [Classical.not_forall,not_not,exists_prop]

end Googology.Z2.Scan

namespace Googology.Z2.Digits

theorem prim_digit : Primrec₂ digit := by
  have len : Primrec (fun t : ℕ × ℕ => t.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have data : Primrec (fun t : ℕ × ℕ => t.1.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have r := Primrec.nat_mod.comp (Primrec.fst.comp data)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp data)))
  apply Primrec₂.mk
  exact ((Primrec.nat_lt.comp Primrec.snd len).decide.cond r (Primrec.const 0)).of_eq
    (fun t => by simp [digit,Nat.beta])


open Scan

def bound (t : ℕ × ℕ) := t.1.unpair.1 + t.2.unpair.1

theorem beyond (x y i : ℕ) (h : ¬ i < bound (x,y)) : digit x i = digit y i := by
  change ¬ i < x.unpair.1 + y.unpair.1 at h
  simp [digit,show ¬i < x.unpair.1 by omega,show ¬i < y.unpair.1 by omega]

theorem finite_test (P : Presentation) (x y : ℕ) :
    Address P x y ↔
      (∃ i, i < bound (x,y) ∧ digit x i < digit y i ∧
        ∀ j, j < bound (x,y) → (¬P.earlier i j ∨ digit x j = digit y j)) ∨
      ((∀ i, i < bound (x,y) → digit x i = digit y i) ∧ x < y) := by
  constructor
  · rintro (⟨i,h,e⟩ | ⟨e,h⟩)
    · exact .inl ⟨i,of_not_not (fun g => h.ne (beyond x y i g)),h,
        fun j _ => or_iff_not_imp_left.mpr (fun l => e j (of_not_not l))⟩
    · exact .inr ⟨fun i _ => congrFun (congrArg Subtype.val e) i,h⟩
  · rintro (⟨i,_,h,e⟩ | ⟨e,h⟩)
    · exact .inl ⟨i,h,fun j g => if l : j < bound (x,y) then (e j l).resolve_left
        (not_not.mpr g) else beyond x y j l⟩
    · exact .inr ⟨Subtype.ext (funext fun i => if l : i < bound (x,y) then e i l
        else beyond x y i l),h⟩

theorem recursive (P : Presentation) : ComputablePred (fun t : ℕ × ℕ => Address P t.1 t.2) := by
  have b : Primrec bound := Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have dx := prim_digit.comp (Primrec.fst.comp (Primrec.fst (β := ℕ) (α := ℕ × ℕ))) Primrec.snd
  have dy := prim_digit.comp (Primrec.snd.comp (Primrec.fst (β := ℕ) (α := ℕ × ℕ))) Primrec.snd
  have same := (Primrec.eq.comp dx dy).computablePred
  have less := (Primrec.nat_lt.comp dx dy).computablePred
  let proj := fun t : ((ℕ × ℕ) × ℕ) × ℕ => (t.1.1,t.2)
  have u : Primrec proj := (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have agree := (Primrec.eq.comp (dx.comp u) (dy.comp u)).computablePred
  have earlier : ComputablePred (fun t : ((ℕ × ℕ) × ℕ) × ℕ => P.earlier t.1.2 t.2) := by
    obtain ⟨f,c,e⟩ := ComputablePred.computable_iff.mp P.recursive
    exact ComputablePred.computable_iff.mpr
      ⟨_,c.comp ((Computable.snd.comp Computable.fst).pair Computable.snd),
        funext fun t => congrFun e (t.1.2,t.2)⟩
  have high := Scan.bounded (b.to_comp.comp Computable.fst) (disj earlier.not agree)
  exact equivalent (disj (someBound b.to_comp (conj less high))
    (conj (Scan.bounded b.to_comp same) (PrimrecPred.computablePred Primrec.nat_lt)))
    (fun t => (finite_test P t.1 t.2).symm)

end Googology.Z2.Digits
