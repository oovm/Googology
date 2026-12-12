module
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Veblen

public section

/-! Madore's least omitted countable ordinal. Only values of ψ strictly
below the current parameter may enter a closure stage. -/
noncomputable section
namespace Googology.Madore
open Ordinal Set
open scoped Ordinal

abbrev O := Ordinal.{0}

def stage (a : O) (f : O → O) : Nat → Set O
  | 0 => {0, 1, ω, ω₁}
  | n + 1 =>
    let s := stage a f n
    s ∪ image2 (· + ·) s s ∪ image2 (· * ·) s s ∪ image2 (· ^ ·) s s ∪
      f '' (s ∩ Iio a)

def hull (a : O) (f : O → O) : Set O := ⋃ n, stage a f n

theorem countable (a : O) (f : O → O) : (hull a f).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    exact (((ih.union (ih.image2 ih _)).union (ih.image2 ih _)).union
      (ih.image2 ih _)).union ((ih.mono inter_subset_left).image f)

private theorem omitted {s : Set O} (hs : s.Countable) : (Iio ω₁ \ s).Nonempty := by
  let T := {x : O // x ∈ s ∩ Iio ω₁}
  let _ : Countable T := (hs.mono inter_subset_left).to_subtype
  let g : T → O := fun x => Order.succ x.val
  have lim : Order.IsSuccLimit (ω₁ : O) := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)
  have small : (⨆ x, g x) < ω₁ := iSup_lt_omega_one (fun x => lim.succ_lt x.property.2)
  refine ⟨_, small, fun inside => ?_⟩
  let t : T := ⟨_, inside, small⟩
  exact (not_lt_of_ge (Ordinal.le_iSup g t)) (Order.lt_succ t.val)

def op (a : O) (rec : ∀ b : O, b < a → O) : O :=
  sInf (Iio ω₁ \ hull a (fun b => if h : b < a then rec b h else 0))

def psi : O → O := wellFounded_lt.fix op

def closure (a : O) := hull a psi

private theorem restrict_hull (a : O) :
    hull a (fun b => if b < a then psi b else 0) = closure a := by
  unfold closure hull
  apply congrArg iUnion
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stage, ih]
    have agree : Set.EqOn (fun b => if b < a then psi b else 0) psi (stage a psi n ∩ Iio a) :=
      fun _ hb => ite_eq_left hb.2
    rw [agree.image_eq]

theorem psi_eq (a : O) : psi a = sInf (Iio ω₁ \ closure a) := by
  conv => lhs; unfold psi; rw [WellFounded.fix_eq]
  change sInf (Iio ω₁ \ hull a (fun b => if b < a then psi b else 0)) = _
  rw [restrict_hull]

theorem spec (a : O) : psi a < ω₁ ∧ psi a ∉ closure a := by
  rw [psi_eq]
  exact csInf_mem (omitted (countable a psi))

theorem closure_mono {a b : O} (h : a ≤ b) : closure a ⊆ closure b := by
  apply iUnion_mono
  intro n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    exact union_subset_union (union_subset_union (union_subset_union
      (union_subset_union ih (image2_subset ih ih)) (image2_subset ih ih))
      (image2_subset ih ih)) (image_mono (inter_subset_inter ih (Iio_subset_Iio h)))

theorem monotone : Monotone psi := by
  intro a b h
  rw [psi_eq a]
  exact csInf_le' ⟨(spec b).1, fun ha => (spec b).2 (closure_mono h ha)⟩

/-- Strictness uses the smaller argument's membership in its own hull. -/
theorem strict {a b : O} (ha : a ∈ closure a) (h : a < b) : psi a < psi b := by
  have inside := closure_mono h.le ha
  obtain ⟨n, hn⟩ := mem_iUnion.mp inside
  have mem : psi a ∈ closure b :=
    mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, ⟨hn, h⟩, rfl⟩⟩
  exact lt_of_le_of_ne (monotone h.le) (fun eq => (spec b).2 (eq ▸ mem))

/-- The finite notation language; Ω powers and coefficients are expressible
by products and powers. The guards on collapses use the actual hull. -/
inductive Term where
  | zero | one | omega | big
  | add (x y : Term)
  | mul (x y : Term)
  | pow (x y : Term)
  | collapse (x : Term)

def denote : Term → O
  | .zero => 0
  | .one => 1
  | .omega => ω
  | .big => ω₁
  | .add x y => denote x + denote y
  | .mul x y => denote x * denote y
  | .pow x y => denote x ^ denote y
  | .collapse x => psi (denote x)

def Admissible : Term → Prop
  | .zero | .one | .omega | .big => True
  | .add x y | .mul x y | .pow x y => Admissible x ∧ Admissible y
  | .collapse x => Admissible x ∧ denote x ∈ closure (denote x)

abbrev Symbol := {x // Admissible x}

/-- Semantic comparison, not a decision procedure for syntactic normality. -/
def Smaller (x y : Symbol) := denote x.val < denote y.val

theorem wellFounded : WellFounded Smaller :=
  InvImage.wf (fun x : Symbol => denote x.val) wellFounded_lt

theorem collapse_lt {x y : Term} (hx : Admissible (.collapse x))
    (h : denote x < denote y) : denote (.collapse x) < denote (.collapse y) :=
  strict hx.2 h

end Googology.Madore
