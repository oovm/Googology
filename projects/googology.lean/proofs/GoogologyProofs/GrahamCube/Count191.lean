module
public import GoogologyProofs.GrahamCube.Cells
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count all ordered triples of rows. The affine lower support at multiplicity
four avoids sorting the triples or averaging their multiplicities. -/
@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid.Tail
open Fintype

private theorem support (n : Nat) : 18*n ≤ n.descFactorial 3 + 48 := by
  by_cases h : n < 6
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.mul_one]
  have a := Nat.mul_le_mul (by omega : 4 ≤ n-2) (by omega : 5 ≤ n-1)
  have b := Nat.mul_le_mul_right n a
  rw [Nat.mul_assoc (n-2)] at b
  omega

variable {R C P D : Type} [Fintype R] [Fintype C] [Fintype P] [Fintype D] [DecidableEq P]
abbrev Trips (f : R → P) := Σ p : P, Fin 3 ↪ {x : R // f x = p}

private theorem count (rc : card R = 2^42) (pc : card P = 2^40) (f : R → P) : 6*2^42 ≤ card (Trips f) := by
  classical
  let m := fun p => card {x : R // f x = p}
  have sum : ∑ p, m p = 2^42 := by
    rw [← card_sigma, card_congr (Equiv.sigmaFiberEquiv f)]
    exact rc
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => support (m p))
  rw [← Finset.mul_sum, sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [pc] at h
  simp only [Trips,card_sigma,card_embedding_eq,card_fin]
  change 6*2^42 ≤ ∑ p, (m p).descFactorial 3
  omega

private abbrev All (f : C → R → P) := Σ j, Trips (f j)
private abbrev Mark (R P D : Type) := (Fin 3 → R) × P × D × D × D

private def tag {f : C → R → P} (h : C → R → R → D) (a : All f) : Mark R P D :=
  let r := fun i => (a.2.2 i).val
  (r, a.2.1, h a.1 (r 0) (r 1), h a.1 (r 0) (r 2), h a.1 (r 1) (r 2))

private theorem repeatTag (rc : card R = 2^42) (pc : card P = 2^40)
    (cc : card C = 2^149) (dc : card D = 2^9) (f : C → R → P) (h : C → R → R → D) :
    ∃ a b : All f, a.1 ≠ b.1 ∧ tag h a = tag h b := by
  classical
  have lo : 2^149 * (6*2^42) ≤ card (All f) := by
    rw [card_sigma]
    have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => count rc pc (f j))
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,cc] using t
  obtain ⟨⟨j,p,a⟩,⟨k,q,b⟩,ne,e⟩ := exists_ne_map_eq_of_card_lt (tag (f := f) h) (lt_of_lt_of_le (by
    simp only [Mark,card_prod,card_fin,card_fun,rc,pc,dc]
    decide +kernel) lo)
  refine ⟨_,_,?_,e⟩
  intro eq
  change j = k at eq
  subst k
  have pq : p = q := congrArg (fun x => x.2.1) e
  subst q
  have ab : a = b := by
    ext i : 1
    exact Subtype.ext (congrFun (congrArg Prod.fst e) i)
  subst b
  exact ne rfl

theorem match191 (rc : card R = 2^42) (pc : card P = 2^40)
    (cc : card C = 2^149) (dc : card D = 2^9) (f : C → R → P) (h : C → R → R → D) (v : C → C → R → Bool) :
    ∃ j k x y, j ≠ k ∧ x ≠ y ∧ f j x = f j y ∧ f k x = f k y ∧ f j x = f k x ∧
      h j x y = h k x y ∧ v j k x = v j k y := by
  obtain ⟨⟨j,p,a⟩,⟨k,q,b⟩,ne,e⟩ := repeatTag rc pc cc dc f h
  let r := fun i => (a i).val
  have ab : r = fun i => (b i).val := congrArg Prod.fst e
  have pq : p = q := congrArg (fun x => x.2.1) e
  have hj : ∀ i, f j (r i) = p := fun i => (a i).2
  have hk : ∀ i, f k (r i) = p := fun i => by rw [ab, pq]; exact (b i).2
  have ri : Function.Injective r := fun _ _ h => a.injective (Subtype.ext h)
  have eq := congrArg (fun m : Mark R P D => m.2.2) e
  change (h j (r 0) (r 1), h j (r 0) (r 2), h j (r 1) (r 2)) =
    (h k (b 0).val (b 1).val,h k (b 0).val (b 2).val,h k (b 1).val (b 2).val) at eq
  have ebr (i) : (b i).val = r i := (congrFun ab i).symm
  rw [ebr,ebr,ebr] at eq
  simp only [Prod.mk.injEq] at eq
  by_cases d : v j k (r 0) = v j k (r 1)
  · exact ⟨j,k,r 0,r 1,ne,ri.ne (by decide),by rw [hj,hj],by rw [hk,hk],by rw [hj,hk],eq.1,d⟩
  by_cases g : v j k (r 0) = v j k (r 2)
  · exact ⟨j,k,r 0,r 2,ne,ri.ne (by decide),by rw [hj,hj],by rw [hk,hk],by rw [hj,hk],eq.2.1,g⟩
  refine ⟨j,k,r 1,r 2,ne,ri.ne (by decide),by rw [hj,hj],by rw [hk,hk],by rw [hj,hk],eq.2.2,?_⟩
  revert d g
  cases v j k (r 0) <;> cases v j k (r 1) <;> cases v j k (r 2) <;> decide

end GoogologyProofs.GrahamCube.Grid.Tail
