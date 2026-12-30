module
public import GoogologyProofs.GrahamCube.Count191

/-! A weighted, conditional improvement. All arithmetic uses ordered triples;
no assumption about the number of five-dimensional extensions is a theorem. -/
@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid.Weights
open Fintype

/-- Supporting lines for ordered triple counts at q = 2, 3, 4, 6, 12. -/
def Valid (w a : Nat) : Prop :=
  (w = 330 ∧ a = 3960) ∨ (w = 110 ∧ a = 5280) ∨ (w = 55 ∧ a = 6600) ∨
  (w = 22 ∧ a = 9240) ∨ (w = 5 ∧ a = 17160)

theorem support {w a : Nat} (h : Valid w a) (m : Nat) : 1980*m ≤ a + w*m.descFactorial 3 := by
  by_cases sm : m < 22
  · have e : ∀ i : Fin 22, 1980*i.val ≤ a + w*i.val.descFactorial 3 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    exact e ⟨m,sm⟩
  have big : 5 ≤ w := by unfold Valid at h; omega
  have v : 396*m ≤ m.descFactorial 3 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.mul_one]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 396 ≤ 20*21)
      (Nat.mul_le_mul (by omega) (by omega)))
  have := Nat.mul_le_mul big v
  omega

variable {R C P : Type} [Fintype R] [Fintype C] [Fintype P] [DecidableEq P]

def freq (f : C → R → P) (p : P) (j : C) := card {x : R // f j x = p}

theorem contradiction (rc : card R = 2^25) (cc : card C = 2^84) (pc : card P = 2^40)
    (f : C → R → P) (w a r : P → Nat)
    (profiles : ∀ p, (∑ j, freq f p j) ≤ 1 ∧ a p = 0 ∨ Valid (w p) (a p))
    (base : ∑ p, a p ≤ 49790505600) (capacity : ∑ p, w p * (r p)^3 ≤ 7977044589888)
    (bound : ∀ p, (∑ j, (freq f p j).descFactorial 3) ≤ (card R)^3 * (r p)^3) : False := by
  have line (p : P) : 1980 * (∑ j, freq f p j) ≤
      1980 + card C * a p + (card R)^3 * (w p * (r p)^3) := by
    rcases profiles p with ⟨one,_⟩|ok
    · omega
    have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => support ok (freq f p j))
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      ← Finset.mul_sum] at t
    have b := Nat.mul_le_mul_left (w p) (bound p)
    rw [Nat.mul_left_comm] at b
    omega
  have row (j : C) : ∑ p, freq f p j = card R := by
    unfold freq
    rw [← card_sigma,card_congr (Equiv.sigmaFiberEquiv (f j))]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun p _ => line p)
  rw [← Finset.mul_sum,Finset.sum_comm] at t
  simp only [row, Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.mul_sum,rc,cc,pc] at t
  omega

variable {D : Type}

/-- Required finite profile information for a given array. The admissible
records for a table are shared by every column in which that table occurs. -/
def Estimates (f : C → R → P) (h : C → R → R → D) : Prop :=
  ∃ (w a : P → Nat) (allowed : P → Finset D),
    (∀ p, (∑ j, freq f p j) ≤ 1 ∧ a p = 0 ∨ Valid (w p) (a p)) ∧
    (∑ p, a p ≤ 49790505600) ∧ (∑ p, w p * (allowed p).card^3 ≤ 7977044589888) ∧
    ∀ p j x y, x ≠ y → f j x = p → f j y = p → h j x y ∈ allowed p

private abbrev Tri (f : C → R → P) (p : P) := Σ j, Fin 3 ↪ {x : R // f j x = p}

theorem match109 (rc : card R = 2^25) (cc : card C = 2^84) (pc : card P = 2^40)
    (f : C → R → P) (h : C → R → R → D) (v : C → C → R → Bool) (est : Estimates f h) :
    ∃ j k x y, j ≠ k ∧ x ≠ y ∧ f j x = f j y ∧ f k x = f k y ∧ f j x = f k x ∧
      h j x y = h k x y ∧ v j k x = v j k y := by
  classical
  obtain ⟨w,a,L,profiles,base,capacity,allowed⟩ := est
  by_contra avoid
  apply contradiction rc cc pc f w a (fun p => (L p).card) profiles base capacity
  intro p
  let pair (t : Tri f p) (i j : Fin 3) (ne : i ≠ j) : ↥(L p) :=
    ⟨h t.1 (t.2 i).val (t.2 j).val,allowed _ _ _ _
      (fun e => ne (t.2.injective (Subtype.ext e))) (t.2 i).2 (t.2 j).2⟩
  let tag (t : Tri f p) : (Fin 3 → R) × ↥(L p) × ↥(L p) × ↥(L p) :=
    (fun i => (t.2 i).val,pair t 0 1 (by decide),pair t 0 2 (by decide),pair t 1 2 (by decide))
  have inj : Function.Injective tag := by
    rintro ⟨j,u⟩ ⟨k,b⟩ e
    let r := fun i => (u i).val
    have ab : r = fun i => (b i).val := congrArg Prod.fst e
    by_cases ne : j = k
    · subst k
      have ub : u = b := by
        ext i : 1
        exact Subtype.ext (congrFun ab i)
      subst b; rfl
    exfalso
    apply avoid
    have hj : ∀ i, f j (r i) = p := fun i => (u i).2
    have hk : ∀ i, f k (r i) = p := fun i => by rw [ab]; exact (b i).2
    have ri : Function.Injective r := fun _ _ g => u.injective (Subtype.ext g)
    have eq := congrArg (fun m => (m.2.1.val,m.2.2.1.val,m.2.2.2.val)) e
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
  have t := Fintype.card_le_of_injective tag inj
  simpa only [Tri,freq,card_sigma,card_embedding_eq,card_fun,card_fin,card_prod,
    Fintype.card_coe,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using t

end GoogologyProofs.GrahamCube.Grid.Weights
