module
public import GoogologyProofs.PFR.ClosureSeparation

@[expose] public section

namespace Googology.PFR

/-! ## Every actual output is composite; the remaining counter is nontrivial -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem linearComposite {p e : ℕ} (hp : p.Prime) (hl : 2 < p) (he : p-1 = 2^e) (c : ℕ) :
    ¬ (finish p c).Prime := by
  have h : 0 < e := by by_contra! h;rw [show e = 0 by omega,pow_zero] at he;omega
  rw [fermatAction hp he]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem primeActionComposite {p : ℕ} (hp : p.Prime) (hl : 2 < p) (c : ℕ) :
    ¬ (finish p c).Prime := by
  by_cases ht : Tall 1 (p-1)
  · obtain ⟨q,e,k,z,hq,hlo,_,he,hk,_,hy⟩ := descendLast hp ht c
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hy,hv,Function.iterate_succ_apply']
    exact linearComposite hq hlo he _
  · obtain ⟨e,he⟩ := binaryOnly _ (Nat.sub_pos_of_lt hp.one_lt) ht
    exact linearComposite hp hl he _

theorem orbitLargeSplit (sep : VariableSeparation) {i : ℕ} (hi : i ≤ 63) :
    ∃ f p : ℕ, 0 < f ∧ p.Prime ∧ after 52969 i = f*p ∧ Supported p (after 52969 i) ∧
      sixCap (sixCap edgeFloor) < p := by
  have hB := edgeFloorSpec.1
  have hv := (capOrder edgeFloor).1.trans (capOrder edgeFloor).2
  have hw := (capOrder (sixCap edgeFloor)).1.trans (capOrder (sixCap edgeFloor)).2
  have hh := hB.trans (hv.trans hw)
  have := orbitFloor.1
  rw [edgeFloorSpec.2.2,sixTower] at hh ⊢
  obtain ⟨q,hq,hd,hg⟩ := orbitPrime sep (i:=i) hh (by omega)
  have := Nat.le_of_dvd (afterPos i) hd
  obtain ⟨f,p,hf,hp,he,hm⟩ := largestSplit (n:=after 52969 i) (by omega)
  exact ⟨f,p,hf,hp,he,hm,hg.trans_le (hm q hq hd)⟩

theorem orbitComposite (sep : VariableSeparation) {i : ℕ} (hi : i ≤ 63) :
    1 < after 52969 i ∧ ¬ (after 52969 i).Prime := by
  obtain ⟨p,hp,hd,_,_⟩ := allRoundsPrime sep hi
  refine ⟨hp.one_lt.trans_le (Nat.le_of_dvd (afterPos i) hd),?_⟩
  cases i with
  | zero =>
    change ¬ (finish 52969 0).Prime
    obtain ⟨z,_,he⟩ := lastEleven
    rw [he];exact primeActionComposite Nat.prime_eleven (by decide) _
  | succ i =>
    obtain ⟨f,q,hf,hq,he,hm,hu⟩ := orbitLargeSplit sep (i:=i) (by omega)
    have hv := (capOrder edgeFloor).1.trans (capOrder edgeFloor).2
    have hw := (capOrder (sixCap edgeFloor)).1.trans (capOrder (sixCap edgeFloor)).2
    have := edgeFloorSpec.1
    rw [afterNext,topAct hf hq he hm]
    exact primeActionComposite hq (by omega) _

theorem finalComposite (sep : VariableSeparation) : 1 < F 52969 ∧ ¬ (F 52969).Prime :=
  orbitComposite sep (i:=63) le_rfl

theorem remainingCounter {f : ℕ} (hf : 1 < f) : 1 < finish f 1 := by
  have h := logBound f 1
  by_contra! h1
  have h2 := h.trans (Nat.pow_le_pow_right (by decide) h1)
  rw [pow_one] at h2;omega

end Googology.PFR
