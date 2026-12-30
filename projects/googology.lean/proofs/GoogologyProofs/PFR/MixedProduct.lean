module
public import GoogologyProofs.PFR.CutSelection
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Googology.PFR

/-! ## Exact first difference for products of independently stopped branches -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def swapAt (r b : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) := if i ∈ s then b i else r i

def mixedProduct (v : Finset ℕ) (r b : ℕ → ℕ) (s : Finset ℕ) := ∏ i ∈ v, swapAt r b s i

def ValidCuts (q : ℕ) (v : Finset ℕ) (r b : ℕ → ℕ) : Prop :=
  ∀ i ∈ v, q < r i ∧ PathCut (r i) (b i) ∧ cutOrder q (r i) (b i) = i ∧ 0 < i

theorem cutCongruent {q r b i k : ℕ} (hq : q.Prime) (hc : PathCut r b)
    (he : cutOrder q r b = i) : b ≡ r [MOD q^k] ↔ k ≤ i := by
  have hl := (cutRange hc).2.2
  rw [Nat.modEq_iff_dvd' hl.le,hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hl).ne',← he]
  rfl

theorem cutUnit {q r b : ℕ} (hq : q.Prime) (hr : q < r) (hc : PathCut r b)
    (he : 0 < cutOrder q r b) : ¬ q ∣ r ∧ ¬ q ∣ b := by
  have h1 : ¬ q ∣ r := fun h => hr.ne (((cutRange hc).1.dvd_iff_eq hq.ne_one).mp h).symm
  have h2 : b ≡ r [MOD q^1] := (cutCongruent hq hc rfl).mpr he
  rw [pow_one] at h2
  exact ⟨h1,fun h => h1 (Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))⟩

theorem mixedUnit {q : ℕ} {v : Finset ℕ} {r b : ℕ → ℕ} (hq : q.Prime)
    (hc : ValidCuts q v r b) (s : Finset ℕ) : ¬ q ∣ mixedProduct v r b s := by
  induction v using Finset.induction_on with
  | empty => simpa only [mixedProduct,Finset.prod_empty] using hq.not_dvd_one
  | @insert i v hi ih =>
    obtain ⟨hr,hcut,he,hpos⟩ := hc i (Finset.mem_insert_self _ _)
    have hh := cutUnit hq hr hcut (by omega)
    have htail := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
    unfold mixedProduct at htail ⊢
    rw [Finset.prod_insert hi]
    intro h
    have h1 := (hq.dvd_mul.mp h).resolve_right htail
    unfold swapAt at h1;split at h1
    · exact hh.2 h1
    · exact hh.1 h1

theorem mixedAgree {q k : ℕ} {v s t : Finset ℕ} {r b : ℕ → ℕ} (hq : q.Prime)
    (hc : ValidCuts q v r b) (hh : ∀ i ∈ v, i ∈ symmDiff s t → k ≤ i) :
    mixedProduct v r b s ≡ mixedProduct v r b t [MOD q^k] := by
  induction v using Finset.induction_on with
  | empty => rw [mixedProduct,mixedProduct,Finset.prod_empty,Finset.prod_empty]
  | @insert i v hi ih =>
    have hmem : i ∈ insert i v := Finset.mem_insert_self _ _
    have ht := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hh j (Finset.mem_insert_of_mem hj))
    obtain ⟨_,hcut,he,_⟩ := hc i hmem
    have h1 := (cutCongruent (k:=k) hq hcut he).mpr
    unfold mixedProduct at ht ⊢
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    refine Nat.ModEq.mul ?_ ht
    unfold swapAt
    split <;> split
    · exact Nat.ModEq.refl _
    · exact h1 (hh i hmem (Finset.mem_symmDiff.mpr (.inl ⟨by assumption,by assumption⟩)))
    · exact (h1 (hh i hmem (Finset.mem_symmDiff.mpr (.inr ⟨by assumption,by assumption⟩)))).symm
    · exact Nat.ModEq.refl _

end Googology.PFR
