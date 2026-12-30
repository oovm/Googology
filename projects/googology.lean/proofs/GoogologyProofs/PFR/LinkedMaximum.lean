module
public import GoogologyProofs.PFR.SparseSeparation

@[expose] public section

namespace Googology.PFR

/-! ## A large prime of height at least two, many Fermat primes, or a linked maximum -/

set_option maxRecDepth 4096

def LinkedMaximum (B n y : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Supported p n ∧ sixCap B < p ∧ FermatLink B p y

theorem nonlinearMany (gap : SparseSeparation) {B p c : ℕ} (hb : 257 ≤ B)
    (hp : p.Prime) (hu : sixCap B < p) (ht : Tall 1 (p-1)) (hl : LowAbove B (finish p c)) :
    ManyFermat B (finish p c) := by
  rw [prime hp] at hl ⊢
  exact generatedMany gap hb (by omega) (Nat.le_add_left _ _) (Nat.sub_pos_of_lt hp.one_lt) ht hl

theorem nextAlternatives (sep : VariableSeparation) (gap : SparseSeparation)
    {B n c : ℕ} (hb : 257 ≤ B) (hn : 0 < n) (hu : ¬ Supported (sixCap B) n) :
    RaisedPrime B (finish n c) ∨ ManyFermat B (finish n c) ∨ LinkedMaximum B n (finish n c) := by
  have h1 : 1 < n := by
    by_contra! h
    apply hu;intro r hr hd;have := Nat.le_of_dvd hn hd;have := hr.one_lt;omega
  obtain ⟨a,p,ha,hp,he,hmax⟩ := largestSplit h1
  have hh : sixCap B < p := by by_contra! h;exact hu (supportUp hmax h)
  have hd : p ∣ n := by rw [he];exact dvd_mul_left _ _
  rw [topAct ha hp he hmax]
  by_cases hr : RaisedPrime B (finish p (finish a c))
  · exact Or.inl hr
  right
  have hl := lowWithoutRaised hr
  by_cases ht : Tall 1 (p-1)
  · exact Or.inl (nonlinearMany gap hb hp hh ht hl)
  · exact Or.inr ⟨p,hp,hd,hmax,hh,linearLink sep hb hp hh ht hl⟩

theorem linkedResidue {a p : ℕ} (hp : p.Prime) (he : p = FermatAt (2^a)) (c : ℕ) :
    ∃ w : ℕ, finish p (finish p c) = FermatAt a*w ∧ w ≡ 1 [MOD FermatAt a] := by
  have he' : p-1 = 2^(2^(2^a)) := by rw [he,FermatAt,Nat.add_sub_cancel]
  have h1 : (2^(2^a))^2 ≡ 1 [MOD FermatAt a] := by
    have hv := Nat.two_pow_pos (2^a)
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^(2^a))^2 by exact Nat.pow_pos hv)).mpr
    unfold FermatAt
    exact ⟨2^(2^a)-1,by rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul,Nat.mul_one,pow_two];omega⟩
  have hd := pow_dvd_pow 2 (show a+1 ≤ 2^a from Nat.lt_two_pow_self)
  obtain ⟨r,hr⟩ := hd
  have h2 : 2^(2^(2^a)) ≡ 1 [MOD FermatAt a] := by
    rw [hr,pow_mul,pow_succ, pow_mul]
    simpa only [one_pow] using h1.pow r
  have heq : finish p c ≡ 0 [MOD FermatAt a] := Nat.modEq_zero_iff_dvd.mpr (by
    rw [fermatAction hp he'];exact dvd_mul_right _ _)
  refine ⟨finish p c+2^(2^(2^a)),fermatAction hp he' _,?_⟩
  simpa only [Nat.zero_add] using heq.add h2

theorem linkedRepeat {B n y : ℕ} (hn : 0 < n) (h : LinkedMaximum B n y) {c : ℕ} (hy : y = finish n c) :
    ∃ a : ℕ, B < 2^a ∧ (FermatAt a).Prime ∧ (FermatAt (2^a)).Prime ∧
      FermatAt (2^a) ∣ n ∧ FermatAt a ∣ y ∧
      (FermatAt (2^a)^2 ∣ n → ∃ w : ℕ, y = FermatAt a*w ∧ w ≡ 1 [MOD FermatAt a]) := by
  obtain ⟨p,hp,hd,hm,_,a,ha,he,hf,hv⟩ := h
  subst p
  let p := FermatAt (2^a)
  refine ⟨a,ha,hf,hp,hd,hv,?_⟩
  intro hd2
  obtain ⟨k,hk⟩ := hd2
  have hk0 : 0 < k := by by_contra! h0;rw [show k = 0 by omega,Nat.mul_zero] at hk;omega
  have heq : n = k*p*p := by rw [hk,pow_two];unfold p;ring
  have hm' : Supported p (k*p) := fun r hr hrd => hm _ hr (by rw [heq];exact dvd_mul_of_dvd_left hrd _)
  rw [hy,topAct (Nat.mul_pos hk0 hp.pos) hp heq hm,topAct hk0 hp rfl hm']
  exact linkedResidue hp rfl _

end Googology.PFR
