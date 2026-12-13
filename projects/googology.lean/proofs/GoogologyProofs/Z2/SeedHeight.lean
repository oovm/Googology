import GoogologyProofs.Z2.SeedPresentation
import GoogologyProofs.Z2.OneRow

noncomputable section
namespace Googology.Z2.Seeded
open Ordinal Digits

variable (Q : Presentation) (first : ∀ y, ¬Q.earlier y 0)

theorem square_order (i j : ℕ) : (presentation Q first).earlier (Nat.pair 0 i) (Nat.pair 0 j) ↔ Q.earlier i j := by
  rw [equation]
  simp [Step,Base]

theorem above : Q.height < (presentation Q first).height := by
  let z := Nat.pair 1 0
  let A := {x // (presentation Q first).earlier x z}
  have initial (i) : (presentation Q first).earlier (Nat.pair 0 i) z := by
    rw [equation]
    exact Or.inl ⟨by simp [Base],Or.inl (by simp [Base,z])⟩
  let f := fun i => (⟨_,initial i⟩ : A)
  let e : Q.earlier ↪r Subrel (presentation Q first).earlier (fun x => (presentation Q first).earlier x z) :=
    RelEmbedding.ofMonotone f (fun i j h => (square_order Q first i j).mpr h)
  have l := e.ordinal_type_le
  rw [type_subrel] at l
  exact l.trans_lt (typein_lt_type _ _)

theorem from_digits {x y : ℕ} (h : Less (presentation Q first) (digit x) (digit y)) : (presentation Q first).earlier x y := by
  rw [equation]
  have u : ¬Base y := by
    obtain ⟨i,l,_⟩ := h
    intro b
    rw [base_digit b i] at l
    exact Nat.not_lt_zero _ l
  by_cases a : Base x
  · exact .inl ⟨a,.inl u⟩
  · exact .inr ⟨a,u,.inl h⟩

theorem fixed : ω ^ (presentation Q first).height = (presentation Q first).height := by
  let f := Function.surjInv (onto (presentation Q first))
  have mono : ∀ a b, Before (presentation Q first) a b → (presentation Q first).earlier (f a) (f b) := by
    intro a b h
    apply from_digits
    change Before (presentation Q first) (decode (presentation Q first) (f a)) (decode (presentation Q first) (f b))
    rwa [Function.surjInv_eq (onto (presentation Q first)) a,Function.surjInv_eq (onto (presentation Q first)) b]
  let e : Before (presentation Q first) ↪r (presentation Q first).earlier := RelEmbedding.ofMonotone f mono
  exact le_antisymm ((Digits.height (presentation Q first)).symm.trans_le e.ordinal_type_le)
    ((isNormal_opow one_lt_omega0).strictMono.le_apply)

def ties := Natural.presentation.product Q

instance (x : ℕ) : Decidable (Base x) := inferInstanceAs (Decidable (x.unpair.1 = 0))

def key (x : ℕ) := Nat.pair (if x.unpair.1 = 0 then 0 else x+1) x.unpair.2

theorem key_order (x y) : (ties Q).earlier (key x) (key y) ↔
    (if Base x then 0 else x+1) < (if Base y then 0 else y+1) ∨
    ((if Base x then 0 else x+1) = (if Base y then 0 else y+1) ∧
       Q.earlier x.unpair.2 y.unpair.2) :=
  Product.relation Natural.presentation.arith Q.arith _ _ _ _

theorem decompose {x y} (h : (presentation Q first).earlier x y) :
    Less (presentation Q first) (digit x) (digit y) ∨ (digit x = digit y ∧ (ties Q).earlier (key x) (key y)) := by
  rw [equation] at h
  rcases h with ⟨a,b⟩|⟨a,b,h|⟨e,l⟩⟩
  · by_cases u : digit y = fun _ => 0
    · right
      refine ⟨(funext (base_digit a)).trans u.symm,?_⟩
      rw [key_order,ite_eq_left a]
      by_cases c : Base y
      · rw [ite_eq_left c]
        exact .inr ⟨rfl,b.resolve_left (not_not.mpr c)⟩
      · rw [ite_eq_right c];exact .inl (Nat.succ_pos _)
    · left
      have t : ∃ i, True ∧ 0 < digit y i := by
        obtain ⟨i,e⟩ := Function.ne_iff.mp u
        exact ⟨i,trivial,Nat.pos_of_ne_zero e⟩
      obtain ⟨i,_,l,m⟩ := Radix.max_pos (Radix.Axis.ofPresentation (presentation Q first)) y _ t
      refine ⟨i,(base_digit a i).trans_lt l,fun j g => ?_⟩
      rw [base_digit a]
      exact (Nat.eq_zero_of_not_pos (fun k => m j trivial k g)).symm
  · exact .inl h
  · right
    refine ⟨e,?_⟩
    rw [key_order,ite_eq_right a,ite_eq_right b]
    exact .inl (Nat.succ_lt_succ l)

theorem restrict_rank {x : ℕ} {b : O} (l : b ≤ (presentation Q first).height)
    (h : Below (presentation Q first) b (digit x)) :
    typein (presentation Q first).earlier x ≤ (ties Q).height * ω ^ b := by
  let P := presentation Q first
  obtain ⟨w,e⟩ := measure P b l
  let _ := w
  let A := {y // P.earlier y x}
  let L := Subrel P.earlier (fun y => P.earlier y x)
  let B := Digits.Earlier P b
  let D := Prod.Lex B (ties Q).earlier
  have keep (y : A) : Below P b (digit y.val) := by
    rcases decompose Q first y.property with t | ⟨u,_⟩
    · exact bounded_left h t
    · rwa [u]
  let f := fun y : A => (⟨digit y.val,(decode P y.val).property.1,keep y⟩ : Slice P b)
  have mono : ∀ y z : A, L y z → D (f y,key y.val) (f z,key z.val) := by
    intro y z g
    rcases decompose Q first (x := y.val) (y := z.val) g with t | ⟨u,v⟩
    · exact .left _ _ t
    · have eq : f y = f z := Subtype.ext u
      rw [eq]
      exact .right _ v
  let emb : L ↪r D := RelEmbedding.ofMonotone (fun y => (f y,key y.val)) mono
  have bound := emb.ordinal_type_le
  unfold L D B at bound
  rw [type_subrel,type_prod_lex,e] at bound
  exact bound

/-- A finite support lies below a common bound strictly below the candidate
epsilon number. The secondary key costs only height(Q) times omega. -/
theorem least {a : O} (h : Q.height < epsilon a) :
    (presentation Q first).height ≤ epsilon a := by
  by_contra! low
  let P := presentation Q first
  have lim : Order.IsSuccLimit (epsilon a) := by
    simpa only [omega0_opow_epsilon] using
      isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos a).ne'
  have mult := isPrincipal_mul_omega0_opow_opow (epsilon a)
  simp only [omega0_opow_epsilon] at mult
  have t : (ties Q).height < epsilon a := by
    rw [ties,Presentation.product_height,Natural.height]
    exact mult h (omega0_lt_epsilon _)
  have small (x : ℕ) : typein P.earlier x < epsilon a := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      have u : Below P (epsilon a) (digit x) :=
        fun i e => Hereditary.outside (n := x) le_rfl (fun l => (ih i l).not_ge e)
      let v : Slice P (epsilon a) := ⟨digit x,(decode P x).property.1,u⟩
      obtain ⟨b,l,k⟩ := Digits.bounded lim v
      exact (restrict_rank Q first (x := x) (l.le.trans low.le) k).trans_lt
        (mult t (isPrincipal_opow_epsilon _ (omega0_lt_epsilon _) l))
  obtain ⟨x,e⟩ := typein_surj P.earlier low
  exact (small x).ne e

end Googology.Z2.Seeded
