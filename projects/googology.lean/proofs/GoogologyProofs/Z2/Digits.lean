import GoogologyProofs.Z2.Multiply

noncomputable section
namespace Googology.Z2.Digits
open Ordinal

abbrev O := Ordinal.{0}
def FiniteDigits (f : ℕ → ℕ) : Prop := ∃ n, ∀ i, n ≤ i → f i = 0
def Below (P : Presentation) (a : O) (f : ℕ → ℕ) :=
  ∀ i, a ≤ typein P.earlier i → f i = 0
abbrev Slice (P : Presentation) (a : O) := {f // FiniteDigits f ∧ Below P a f}

def Less (P : Presentation) (f g : ℕ → ℕ) :=
  ∃ i, f i < g i ∧ ∀ j, P.earlier i j → f j = g j
abbrev Earlier (P : Presentation) (a : O) := Subrel (Less P) (fun f => FiniteDigits f ∧ Below P a f)

variable {P : Presentation} {a b : O}

theorem finite_write {f : ℕ → ℕ} (h : FiniteDigits f) (i d : ℕ) :
    FiniteDigits (Function.update f i d) := by
  obtain ⟨n,e⟩ := h
  refine ⟨max n (i+1),fun j l => ?_⟩
  rw [Function.update_of_ne (by omega : j ≠ i),e j (by omega)]

theorem bounded_left {f g : ℕ → ℕ} (h : Below P a g) (l : Less P f g) : Below P a f := by
  obtain ⟨i,u,e⟩ := l
  have low : typein P.earlier i < a := lt_of_not_ge (fun ge => by rw [h i ge] at u;omega)
  intro j hi
  rw [e j ((typein_lt_typein _).mp (low.trans_le hi)),h j hi]

def inclusion (P : Presentation) (h : a ≤ b) : InitialSeg (Earlier P a) (Earlier P b) where
  toFun x := ⟨x.val,x.property.1,fun i hi => x.property.2 i (h.trans hi)⟩
  inj' _ _ e := Subtype.ext (congrArg (fun y : Slice P b => y.val) e)
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' := by
    intro x y l
    exact ⟨⟨y.val,y.property.1,bounded_left x.property.2 l⟩,rfl⟩

theorem above_eq {i : ℕ} (e : typein P.earlier i = a)
    (x : Slice P (Order.succ a)) {j} (l : P.earlier i j) : x.val j = 0 :=
  x.property.2 j (Order.succ_le_iff.mpr (e.symm.trans_lt ((typein_lt_typein _).mpr l)))

def strip {i : ℕ} (e : typein P.earlier i = a) (x : Slice P (Order.succ a)) :
    Slice P a := by
  refine ⟨Function.update x.val i 0,finite_write x.property.1 _ _,fun j h => ?_⟩
  by_cases q : j = i
  · simp [q]
  rw [Function.update_of_ne q]
  exact above_eq e x ((typein_lt_typein _).mp (lt_of_le_of_ne (e.trans_le h)
    (fun b => q (typein_injective _ b).symm)))

def put {i : ℕ} (e : typein P.earlier i = a) (d : ℕ) (x : Slice P a) :
    Slice P (Order.succ a) := by
  refine ⟨Function.update x.val i d,finite_write x.property.1 _ _,fun j h => ?_⟩
  have l := Order.succ_le_iff.mp h
  have ne : j ≠ i := by intro q;subst j;exact l.ne e.symm
  rw [Function.update_of_ne ne,x.property.2 _ l.le]

def split {i : ℕ} (e : typein P.earlier i = a) :
    Slice P (Order.succ a) ≃ ℕ × Slice P a where
  toFun x := (x.val i,strip e x)
  invFun x := put e x.1 x.2
  left_inv x := by
    apply Subtype.ext
    simp [put,strip]
  right_inv x := by
    rcases x with ⟨d,y⟩
    apply Prod.ext
    · simp [put]
    apply Subtype.ext
    change Function.update (Function.update y.val i d) i 0 = y.val
    rw [Function.update_idem]
    exact (y.property.2 i e.ge) ▸ Function.update_eq_self i y.val

theorem split_lt {i : ℕ} (e : typein P.earlier i = a) {x y : Slice P (Order.succ a)} :
    Earlier P (Order.succ a) x y ↔ x.val i < y.val i ∨
      (x.val i = y.val i ∧ Earlier P a (strip e x) (strip e y)) := by
  constructor
  · rintro ⟨j,l,h⟩
    rcases P.linear i j with b | rfl | b
    · rw [above_eq e x b,above_eq e y b] at l;omega
    · exact .inl l
    have ne : j ≠ i := by intro q;subst j;exact P.wf.irrefl.irrefl _ b
    refine .inr ⟨h i b,j,?_,?_⟩
    · simpa [strip,ne] using l
    intro k u
    by_cases q : k = i
    · simp [strip,q]
    · simpa [strip,q] using h k u
  · rintro (l | ⟨same,j,l,h⟩)
    · exact ⟨i,l,fun k g => (above_eq e x g).trans (above_eq e y g).symm⟩
    have ne : j ≠ i := by intro q;subst j;simp [strip] at l
    refine ⟨j,by simpa [strip,ne] using l,fun k g => ?_⟩
    by_cases q : k = i
    · rwa [q]
    · simpa [strip,q] using h k g

def splitOrder {i : ℕ} (e : typein P.earlier i = a) :
    Earlier P (Order.succ a) ≃r Prod.Lex (fun m n : ℕ => m < n) (Earlier P a) where
  toEquiv := split e
  map_rel_iff' := by
    intro x y
    rw [split_lt e]
    change Prod.Lex _ _ (x.val i,strip e x) (y.val i,strip e y) ↔ _
    generalize x.val i = d
    generalize y.val i = f
    constructor
    · intro h
      cases h with
      | left _ _ g => exact .inl g
      | right _ g => exact .inr ⟨rfl,g⟩
    · rintro (h | ⟨rfl,h⟩)
      · exact .left _ _ h
      · exact .right _ h

end Googology.Z2.Digits
