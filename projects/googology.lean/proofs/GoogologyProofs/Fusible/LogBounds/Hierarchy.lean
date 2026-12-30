module

public import GoogologyProofs.Fusible.LogBounds.Arrows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fast-growing functions on ordinal notations. Successor means n iterations
at n. Limit steps use the fundamental sequence fs, not ordinal comparison alone. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

open Ordinal
open scoped Ordinal
local notation "Tr" => Googology.Fusible.Dyadic.Tree
open Order
local notation "ρ" => Googology.Fusible.Dyadic.rank
variable {x y z w v : Tr} {s t i : ℕ}

def rep (x : Tr) (v : Tr) : ℕ → Tr
  | 0 => v
  | n+1 => pair x (rep x v n)

theorem rrep (x v : Tr) (n : ℕ) : ρ (rep x v n) = ρ v + ω ^ ρ x * (n:Ordinal.{0}) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rank,ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

def fs : Tr → ℕ → Tr
  | leaf, _ => leaf
  | pair leaf v, _ => v
  | pair (pair leaf a) v, n => rep a v n
  | pair (pair (pair a b) c) v, n => pair (fs (pair (pair a b) c) n) v

theorem fall (w : Tr) (h : w ≠ leaf) (n : ℕ) : ρ (fs w n) < ρ w := by
  induction w with
  | leaf => contradiction
  | pair x v ih _ =>
    cases x with
    | leaf => rw [fs,rank]; exact lt_add_of_pos_right _ (opow_pos _ (by simp))
    | pair y a =>
      cases y with
      | leaf =>
        rw [fs,rrep,rank,rank,show ρ leaf = 0 from rfl,opow_zero,opow_add_one]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos _ (by simp))) _
      | pair b c =>
        rw [fs,rank,rank]
        exact add_lt_add_right ((opow_lt_opow_iff_right one_lt_omega0).mpr (ih (by simp))) _

def sz : Tr → ℕ
  | leaf => 0
  | pair x y => sz x + sz y + 1

abbrev O := Ordinal.{0}

theorem smallterm {b : O} (lo : b < ρ (pair x y)) (hi : ρ (pair x y) < b + ω ^ ρ z) : ρ x < ρ z := by
  by_contra! h
  have e := (lt_add_iff ((opow_pos (ρ z) omega0_pos).ne' : (ω : O)^ρ z ≠ 0)).mp hi
  obtain ⟨d,hd,he⟩ := e
  by_cases hh : b ≤ ρ y
  · exact hi.not_ge (add_le_add hh (opow_le_opow_right (by simp) h))
  have dd := hd.trans_le (opow_le_opow_right (by simp) h)
  have h2 : ρ y + ω ^ ρ x ≤ b + d := he
  have h3 : b < ρ y + ω ^ ρ x := lo
  have e' : b + ω ^ ρ x ≤ ρ y + ω ^ ρ x := by
    obtain ⟨u,hu,he'⟩ := (lt_add_iff ((opow_pos (ρ x) omega0_pos).ne' : (ω : O)^ρ x ≠ 0)).mp h3
    exact (add_le_add_left he' _).trans_eq (by rw [add_assoc,add_omega0_opow hu])
  exact (add_lt_add_right dd b).not_ge (e'.trans h2)

theorem scount {b : O} (h : ρ w < b + ω ^ ρ z)
    (ok : ∀ a, sz a < sz w → ρ a < ρ z → ρ a ≤ ρ v) :
    ρ w ≤ b + ω ^ ρ v * (sz w : O) := by
  induction w with
  | leaf => exact zero_le
  | pair a c _ ih =>
    by_cases lo : ρ (pair a c) ≤ b
    · exact lo.trans le_self_add
    have m := ok a (by simp [sz]) (smallterm (lt_of_not_ge lo) h)
    have pp := ih (lt_of_le_of_lt (show ρ c ≤ ρ (pair a c) from le_self_add) h)
      (fun d l => ok d (by rw [sz]; omega))
    apply (add_le_add pp (opow_le_opow_right (by simp) m)).trans
    rw [add_assoc,← mul_add_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by rw [← Nat.cast_succ]; exact_mod_cast (by simp [sz] : sz c+1 ≤ sz (pair a c))) (zero_le)) _

theorem reach (x y : Tr) {w : Tr} {s : ℕ} (l : sz w < s) (h : ρ w < ρ (pair (pair x y) v)) :
    ρ w < ρ (fs (pair (pair x y) v) s) := by
  induction x generalizing y v w with
  | leaf =>
    rw [fs,rrep]
    have aux (a : Tr) (_ : sz a < sz w) (h' : ρ a < ρ (pair leaf y)) : ρ a ≤ ρ y := by
      rw [rank,show ρ leaf = 0 from rfl,opow_zero,←succ_eq_add_one] at h'
      exact lt_succ_iff.mp h'
    exact (scount (b:=ρ v) (z:=pair leaf y) h aux).trans_lt (add_lt_add_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr l) (opow_pos _ omega0_pos)) _)
  | pair a b ih _ =>
    rw [fs,rank]
    let d := fs (pair (pair a b) y) s
    have sm (u : Tr) (us : sz u < sz w) (hh : ρ u < ρ (pair (pair a b) y)) : ρ u < ρ d :=
      ih b (us.trans l) hh
    by_cases ll : ρ w ≤ ρ v
    · exact ll.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    suffices key : ∀ u : Tr, sz u ≤ sz w → ρ u < ρ v + ω ^ ρ (pair (pair a b) y) → ρ u < ρ v + ω ^ ρ d from key w le_rfl h
    intro u
    induction u with
    | leaf => intro _ _; exact lt_of_le_of_lt zero_le (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    | pair z t _ it =>
      intro size hi
      by_cases low : ρ (pair z t) ≤ ρ v
      · exact low.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
      have m := sm z (by rw [sz] at size; omega) (smallterm (lt_of_not_ge low) hi)
      have tlt := it (by rw [sz] at size; omega) ((show ρ t ≤ ρ (pair z t) from le_self_add).trans_lt hi)
      have zlt := (opow_lt_opow_iff_right one_lt_omega0).mpr m
      obtain ⟨c,hc,hc'⟩ := (lt_add_iff (opow_pos _ omega0_pos).ne').mp tlt
      exact (add_le_add_left hc' (ω ^ ρ z)).trans_lt (by rw [add_assoc]; exact add_lt_add_right (isPrincipal_add_omega0_opow _ hc zlt) _)

def H (w : Tr) (s : ℕ) : ℕ := match w with
  | leaf => s+1
  | pair leaf v => (H v)^[s] s
  | pair (pair a b) v => H (fs (pair (pair a b) v) s) s
termination_by ρ w
decreasing_by
  · exact fall (pair leaf v) (by simp) 0
  · exact fall _ (by simp) _

theorem itgrow {u : ℕ → ℕ} {a : ℕ} (h : ∀ b ≥ a, b+1 ≤ u b) (n : ℕ) : a+n ≤ u^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h _ (show a ≤ u^[i] a by omega); omega

theorem hbig (w : Tr) (s : ℕ) (h : 1 ≤ s) : s+1 ≤ H w s := by
  induction w using (InvImage.wf rank (wellFounded_lt (α := O))).induction generalizing s with
  | h w ih =>
    cases w with
    | leaf => rw [H]
    | pair a b =>
      cases a with
      | leaf =>
        rw [H]
        have p : ρ b < ρ (pair leaf b) := fall _ (by simp) 0
        exact (Nat.add_le_add_left h _).trans (itgrow (fun t ht => ih b p t (h.trans ht)) s)
      | pair x y => rw [H]; exact ih _ (fall _ (by simp) _) s h

theorem peel (b a : Tr) (l : sz a < s) (r : ρ a < ρ b) :
    ∃ y, ρ a ≤ ρ y ∧ H b s = (H y)^[s] s := by
  induction b using (InvImage.wf rank (wellFounded_lt (α := O))).induction with
  | h b ih =>
    cases b with
    | leaf => exact (not_lt_of_ge (show ρ leaf ≤ ρ a from zero_le) r).elim
    | pair x y =>
      cases x with
      | pair u v => rw [H]; exact ih _ (fall _ (by simp) _) (reach _ _ l r)
      | leaf =>
        rw [rank,show ρ leaf = 0 from rfl,opow_zero,←succ_eq_add_one] at r
        exact ⟨y,lt_succ_iff.mp r,by rw [H]⟩

theorem ib (y : Tr) (hs : 1 ≤ s) (i : ℕ) : s+i ≤ (H y)^[i] s := itgrow (fun t ht => hbig y t (hs.trans ht)) i

theorem ip (y : Tr) (hs : 1 ≤ s) (h : i ≤ t) : (H y)^[i] s ≤ (H y)^[t] s := by
  induction h with
  | refl => exact le_rfl
  | @step m h ih => rw [Function.iterate_succ_apply']; exact ih.trans (Nat.le_of_succ_le (hbig _ _ (by have := ib y hs m; omega)))

theorem sd (x : Tr) : sz x ≤ depth x := by
  induction x with
  | leaf => exact Nat.zero_le _
  | pair a v ha hv => rw [sz,split_depth]; have := depth_shift_ge v (depth a); omega

theorem less (u v : Tr) : ρ u < ρ (pair u v) ∧ ρ v < ρ (pair u v) := by
  have r : ρ u < ω ^ ρ u := by
    induction u with
    | leaf => simp [rank]
    | pair a b ia ib =>
      have bl : ρ b < ρ (pair a b) := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      have al : ρ a < ρ (pair a b) := ia.trans_le le_add_self
      exact isPrincipal_add_omega0_opow _ (ib.trans (opow_lt_opow_iff_right one_lt_omega0 |>.mpr bl)) ((opow_lt_opow_iff_right one_lt_omega0).mpr al)
  exact ⟨r.trans_le le_add_self,lt_add_of_pos_right _ (opow_pos _ omega0_pos)⟩

theorem double {a : Tr} (ha : 1 ≤ ρ a) (hs : 1 ≤ s) : 2*s ≤ H a s := by
  obtain ⟨b,_,e⟩ := peel a leaf hs (lt_of_lt_of_le (show ρ leaf < 1 from zero_lt_one) ha)
  rw [e,two_mul]; exact ib b hs s

theorem exponent {a : Tr} (ha : 1+1 ≤ ρ a) (hs : 2 ≤ s) : 2^s ≤ H a s := by
  have r : ρ (tree 1) = 1 := by simp [tree,rank]
  obtain ⟨b,l,e⟩ := peel a (tree 1) (show 1 < s by omega) (by rw [r]; exact add_one_le_iff.mp ha)
  rw [r] at l
  suffices aux : ∀ i : ℕ, 2^i ≤ (H b)^[i] s by rw [e]; apply aux
  intro i
  induction i with
  | zero => simpa using (show 1 ≤ s by omega)
  | succ i prev =>
    rw [Function.iterate_succ_apply',pow_succ']
    have g := ib b (by omega : 1 ≤ s) i
    exact (Nat.mul_le_mul_left 2 prev).trans (double l (by omega))

theorem chainO (i : ℕ) : ρ (chain i) = (i:O) := by
  induction i with
  | zero => simp [chain,rank]
  | succ i ih => rw [chain,rank,ih,show ρ leaf = 0 from rfl,opow_zero,Nat.cast_succ]

abbrev oa := pair (tree 1) leaf

abbrev ov := pair oa leaf

abbrev A := H oa

abbrev V := H ov

theorem ra : ρ oa = ω := by simp [tree,rank]

theorem rv : ρ ov = ω^ω := by simp [tree,rank]

def W (i : ℕ) := pair (chain i) leaf

def B (i : ℕ) := pair (W i) leaf

theorem rW (i : ℕ) : ρ (W i) = ω^(i:O) := by simp [W,rank,chainO]

theorem rB (i : ℕ) : ρ (B i) = ω^(ω^(i:O):O) := by simp [B,rank,rW]

theorem repC (j : ℕ) : rep leaf leaf j = chain j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rep,chain,ih]

theorem Veq (n : ℕ) : V n = H (W n) n := by
  unfold V ov oa W; rw [show tree 1 = pair leaf leaf from rfl,H,fs,fs,repC]

theorem hnxt (k n : ℕ) : H (chain (k+1)) n = (H (chain k))^[n] n := by rw [chain,H]

theorem hOne (n : ℕ) : H (chain 1) n = 2*n := by
  have a (j : ℕ) : (H (chain 0))^[j] n = n+j := by
    induction j with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,chain,H,Nat.add_assoc]
  rw [hnxt,a,two_mul]

theorem finIdx (s : ℕ) (h : 1 ≤ s) : Monotone (fun k : ℕ => H (chain k) s) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [hnxt]
  exact ip _ h h

theorem finArg (k : ℕ) : StrictMono (H (chain k)) := by
  induction k with
  | zero => intro a b h; rw [chain,H,H]; omega
  | succ k ih =>
    intro a b h
    rw [hnxt,hnxt]
    exact ((ih.iterate a) h).trans_le (ip _ (by omega) h.le)

theorem Aeq (n : ℕ) : A n = H (chain n) n := by
  unfold A oa; rw [show tree 1 = pair leaf leaf from rfl,H,fs,repC]

end Googology.Fusible.LogBounds
