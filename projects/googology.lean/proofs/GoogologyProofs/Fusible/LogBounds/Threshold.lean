module

public import GoogologyProofs.Fusible.LogBounds.Lower
public import GoogologyProofs.Fusible.LogBounds.Upper
public import GoogologyProofs.Fusible.LogBounds.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Adjacent arrow counts for the third integer value. The argument of V is
compared via jump bounds; no global monotonicity in the ordinal is assumed. -/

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

abbrev succV := H (pair leaf ov)

abbrev succA := H (pair leaf oa)

theorem v2eq : V 2 = succA (succA 2) := by
  rw [Veq]
  change H (pair (pair leaf (chain 1)) leaf) 2 = _
  rw [H,fs]
  change H (pair (pair leaf leaf) oa) 2 = _
  rw [H,fs]
  change H (pair leaf (pair leaf oa)) 2 = _
  rw [H]; rfl

theorem seqA (s : ℕ) : succA s = A^[s] s := by rw [succA,H]

theorem seqV (s : ℕ) : succV s = V^[s] s := by rw [succV,H]

theorem a2 : A 2 = 8 := by
  rw [Aeq,hnxt]
  change H (chain 1) (H (chain 1) 2) = 8
  rw [hOne,hOne]

theorem diagArg : StrictMono A := by
  intro a b h
  rw [Aeq,Aeq]
  exact (finArg a h).trans_le (finIdx b (by omega) h.le)

theorem pushA {n : ℕ} (hn : 4 ≤ n) : H (chain 4) n ≤ A n := by
  rw [Aeq]; exact finIdx n (by omega) hn

theorem towerH (s : ℕ) (h : 2 ≤ s) : tower s 1 ≤ H (chain 3) s := by
  have l : 1+1 ≤ ρ (chain 2) := by rw [chainO]; norm_cast
  rw [hnxt]
  suffices ∀ j : ℕ, tower j 1 ≤ (H (chain 2))^[j] s from this s
  intro j
  induction j with
  | zero => exact (by omega : 1 ≤ s)
  | succ j ih =>
    rw [tower,Function.iterate_succ_apply']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ih).trans (exponent l (by have := ib (chain 2) (by omega : 1 ≤ s) j; omega))

theorem wide : tower 7 1 + 8 ≤ succA 2 := by
  rw [seqA]
  change _ ≤ A (A 2)
  rw [a2,Aeq]
  have a := (towerH 8 (by decide)).trans (finIdx 8 (by decide) (by decide : 3 ≤ 8))
  have big : 16 ≤ tower 7 1 := by
    have r (n : ℕ) : tower n 1 < tower (n+1) 1 := Nat.lt_two_pow_self
    exact (show 16 = tower 3 1 by decide).le.trans ((strictMono_nat_of_lt_succ r).monotone (show 3 ≤ 7 by decide))
  have p (m : ℕ) (hm : 16 ≤ m) : m+8 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ j l ih => rw [pow_succ]; omega
  have q (k : ℕ) (h : 16 ≤ tower k 1) : tower k 1+8 ≤ tower (k+1) 1 := by rw [tower]; exact p _ h
  exact (q 7 big).trans a

theorem cover {n : ℕ} (hn : 4 ≤ n) (seed : n+2 ≤ succA 2) :
   H (chain 4) (H (chain (n+2)) ((H (chain 4))^[4] n)) ≤ V 2 := by
  let f := H (chain 4)
  let k := succA 2
  have hk : n+2 ≤ k := seed
  have fA (i : ℕ) : f^[i] n ≤ A^[i] k := by
    induction i with
    | zero => exact show n ≤ k by omega
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (pushA (show 4 ≤ f^[j] n by have := ib (chain 4) (by omega : 1 ≤ n) j; change n+j ≤ f^[j] n at this; omega)).trans (diagArg.monotone ih)
  have ak (j : ℕ) : k+j ≤ A^[j] k := ib oa (by omega) j
  have l : H (chain (n+2)) (f^[4] n) ≤ A^[5] k := by
    rw [Function.iterate_succ_apply' A 4 k,Aeq]
    exact ((finArg (n+2)).monotone (fA 4)).trans (finIdx _ (by have := ak 4; omega) (by have := ak 4; omega : n+2 ≤ A^[4] k))
  rw [v2eq,seqA]
  have m : f (A^[5] k) ≤ A^[6] k := by
    rw [Function.iterate_succ_apply' A 5 k]
    exact pushA (by have := ak 5; omega)
  exact ((finArg 4).monotone l).trans (m.trans (ip oa (by omega : 1 ≤ k) (by omega : 6 ≤ k)))

theorem d5Cap : depth (tree 5)+1 ≤ tower 7 1 := by
  rw [exponent_step (n:=3) exponent_three]; exact Nat.succ_le_of_lt M_ceiling

theorem upFlat : depth (tree 7)+16 < succV 2 := by
  rw [seqV]
  change _ < V (V 2)
  have l : 4 ≤ depth (tree 5)+1 := by rw [exponent_step (n:=3) exponent_three]; omega
  exact upperInt ((Nat.le_succ _).trans d5Cap) (cover (l.trans d5Cap) ((Nat.add_le_add_left (show 2 ≤ 8 by decide) _).trans wide))

theorem loPeriod {s : ℕ} (l : 2 ≤ s) (h : s ≤ tower 9 1) : V s < depth (tree 7) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have big : tower 9 1 < depth (tree 5)+1+jump (tree 4) (depth (tree 5)) := by
    rw [exponent_step (n:=3) exponent_three]; exact N_height
  have z := (lowV (show 1 ≤ j by omega)).trans (jump_mono _ ((Nat.le_succ j).trans (h.trans big.le)))
  rw [exponent_step (n:=5) rfl,exponent_step (n:=4) rfl]
  exact z.trans_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _))

theorem ar3l (k : ℕ) {n : ℕ} (p : 1 ≤ n) : 3*n ≤ ar k n := ar_levels (Nat.zero_le _) p

theorem arLo (k : ℕ) {n : ℕ} (p : 1 ≤ n) : ar k n ≤ H (chain (k+1)) (2*n) := by
  induction k generalizing n with
  | zero => rw [ar,hOne]; omega
  | succ k ih =>
    rw [hnxt]
    have h (j : ℕ) : ar (k+1) j ≤ (H (chain (k+1)))^[2*j] (2*n) := by
      induction j with
      | zero => rw [ar,mul_zero,Function.iterate_zero_apply,Function.iterate_zero_apply]; omega
      | succ j prev =>
        rw [ar_succ,mul_add,mul_one,Function.iterate_succ_apply',Function.iterate_succ_apply']
        have hj : 1 ≤ ar (k+1) j := by
          cases j with
          | zero => rw [ar]; exact le_rfl
          | succ j => exact ar_pos _ _ (by omega)
        refine (ih hj).trans ((finArg _).monotone ?_)
        have hl : 2*ar (k+1) j ≤ H (chain (k+1)) (ar (k+1) j) := by
          rw [← hOne]; exact finIdx _ hj (by omega : 1 ≤ k+1)
        exact hl.trans ((finArg _).monotone prev)
    exact h n

theorem arHi (k : ℕ) {n : ℕ} (p : 1 ≤ n) : H (chain (k+1)) n ≤ ar k (3*n) := by
  induction k generalizing n with
  | zero => rw [hOne,ar]; omega
  | succ k ih =>
    rw [hnxt]
    have h (j : ℕ) : (H (chain (k+1)))^[j] n ≤ ar (k+1) (n+2*j) := by
      induction j with
      | zero => rw [mul_zero,add_zero,Function.iterate_zero_apply]; have := ar_big (k+1) n p; omega
      | succ j prev =>
        rw [Function.iterate_succ_apply',mul_add,mul_one,← Nat.add_assoc,ar_succ,ar_succ]
        have pos : 1 ≤ (H (chain (k+1)))^[j] n := by have := ib (chain (k+1)) p j; omega
        exact (ih pos).trans ((ar_inc _).monotone ((ar3l _ pos).trans ((ar_inc _).monotone prev)))
    exact (h n).trans_eq (by rw [show n+2*n=3*n by omega])

theorem arG (k : ℕ) : 2*k+9 ≤ ar k 3 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [ar_succ k 2,ar_succ k 1,ar_one]
    have := ar_big k _ (ar_pos k 3 (by decide)); omega

theorem capAr {y : ℕ} (p : 4 ≤ y) :
    H (chain 4) (H (chain (y+2)) ((H (chain 4))^[4] y)) ≤ ar (y+1) (ar 4 (y+10)) := by
  have cmp {u : ℕ} (hu : 1 ≤ u) {k : ℕ} (hk : 3 ≤ k) : H (chain 4) u ≤ ar k (ar k u) := by
    exact (arHi 3 hu).trans ((ar_levels hk (by omega : 1 ≤ 3*u)).trans ((ar_inc k).monotone (ar3l k hu)))
  have a (j : ℕ) : (H (chain 4))^[j] y ≤ ar 4 (y+2*j) := by
    induction j with
    | zero => rw [Function.iterate_zero_apply,mul_zero,add_zero]; have := ar_big 4 y (by omega); omega
    | succ i ih =>
      rw [Function.iterate_succ_apply',mul_add,mul_one,←Nat.add_assoc,ar_succ 3,ar_succ 3]
      have q := ib (chain 4) (by omega : 1 ≤ y) i
      exact (cmp (by omega) le_rfl).trans (((ar_inc _).monotone.comp (ar_inc _).monotone) ih)
  let z := (H (chain 4))^[4] y
  have zp : 1 ≤ z := by unfold z; have := ib (chain 4) (by omega : 1 ≤ y) 4; omega
  have b : 3*z + 2 ≤ ar 4 (y+10) := by
    rw [ar_succ 3 (y+9),ar_succ 3 (y+8)]
    have c : z ≤ ar 4 (y+8) := a 4
    have d := (Nat.mul_le_mul_left 3 c).trans (ar3l 3 (zp.trans c))
    exact (Nat.add_le_add_right d 2).trans (ar_big 3 _ (by omega))
  apply le_trans _ ((ar_inc (y+1)).monotone b)
  rw [ar_succ y (3*z+1),ar_succ y (3*z)]
  have c := arHi (y+1) zp
  exact (cmp (u:=H (chain (y+2)) z) (by have := hbig (chain (y+2)) z zp; omega) (by omega : 3 ≤ y)).trans (((ar_inc _).monotone.comp (ar_inc _).monotone) c)

theorem capThree {y : ℕ} (p : 4 ≤ y) : ar (y+1) (ar 4 (y+10)) ≤ ar (y+2) 3 := by
  rw [ar_succ (y+1) 2,ar_succ (y+1) 1,ar_one]
  apply (ar_inc _).monotone
  rw [ar_succ y 2,ar_succ y 1,ar_one]
  exact (ar_levels p (by omega : 1 ≤ y+10)).trans ((ar_inc _).monotone (by have := arG y; omega))

variable (g : ℝ → ℝ) (r : LogRule (1/2) 2 1 g)

include r in
theorem flatBand : (V (tower 9 1):ℝ) < g 3 ∧ g 3 < (succV 2:ℝ) := by
  rw [atThree g r]
  have z : 2 ≤ tower 9 1 := by
    have b (n : ℕ) : tower n 1 < tower (n+1) 1 := Nat.lt_two_pow_self
    exact (strictMono_nat_of_lt_succ b).monotone (by decide : 1 ≤ 9)
  exact ⟨Nat.cast_lt.mpr ((loPeriod z le_rfl).trans (Nat.lt_succ_self _)),Nat.cast_lt.mpr ((Nat.le_add_right _ 15).trans_lt upFlat)⟩

include r in
theorem adjacent {x y : ℕ} (hx : 4 ≤ x) (lo : (x:ℝ) ≤ g 2) (up : g 2 ≤ (y:ℝ)) :
    (V (ar x 3):ℝ) < g 3 ∧ g 3 < (V (ar (y+1) 3):ℝ) := by
  have e2 := atTwo g r
  rw [e2] at lo up
  have t := Nat.cast_le.mp up
  have b := Nat.cast_le.mp lo
  have z : 2*3 ≤ 2^(2^(x-1)) := by
    exact (by decide : 2*3 ≤ 2^(2^(3:ℕ))).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ x-1)))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have p : 4 ≤ j := by rw [exponent_step (n:=3) exponent_three] at t; omega
  have lt := loInt (by omega : 2 ≤ x) b (by decide : 1 ≤ 2*3) z (by have := arG x; omega : 2 ≤ ar x 3) ((arLo x (by decide : 1 ≤ 3)).trans (by omega))
  have gt := upperInt (Nat.le_of_succ_le_succ t) ((capAr p).trans (capThree p))
  rw [atThree g r]
  exact ⟨Nat.cast_lt.mpr (lt.trans (Nat.lt_succ_self _)),Nat.cast_lt.mpr ((Nat.le_add_right _ 15).trans_lt gt)⟩

include r in
theorem threshold (k : ℕ) :
    ((V (ar k 3):ℝ) < g 3 ↔ (k:ℝ) ≤ g 2) ∧ (g 3 < (V (ar k 3):ℝ) ↔ g 2 < (k:ℝ)) := by
  have e2 := atTwo g r
  let d := depth (tree 5)
  have h : 4 ≤ d := by unfold d; rw [exponent_step (n:=3) exponent_three]; omega
  simp only [e2,atThree g r,Nat.cast_lt,Nat.cast_le]
  rcases le_or_gt k (d+1) with a|a
  · have z : 2*3 ≤ 2^(2^(d+1-1)) := by
      exact (by decide : 2*3 ≤ 2^(2^(3:ℕ))).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ d+1-1)))
    have lt := loInt (by omega : 2 ≤ d+1) le_rfl (by decide : 1 ≤ 2*3) z (by have := arG k; omega : 2 ≤ ar k 3) ((ar_levels a (by decide : 1 ≤ 3)).trans ((arLo (d+1) (by decide : 1 ≤ 3)).trans (by omega)))
    exact ⟨iff_of_true (lt.trans (Nat.lt_succ_self _)) a,iff_of_false (not_lt_of_ge (lt.le.trans (Nat.le_succ _))) (not_lt_of_ge a)⟩
  · have gt := upperInt (show depth (tree 5) ≤ d from le_rfl) ((capAr h).trans ((capThree h).trans (ar_levels (by omega : d+2 ≤ k) (by decide))))
    have big := (show depth (tree 7)+1 ≤ depth (tree 7)+16 by omega).trans_lt gt
    exact ⟨iff_of_false (not_lt_of_ge big.le) (not_le_of_gt a),iff_of_true big a⟩

/-- In the fixed (3,3) scale this decides every arrow count. -/
theorem f_threshold (k : ℕ) :
    ((V (ar k 3):ℝ) < f 3 ↔ (k:ℝ) ≤ f 2) ∧ (f 3 < (V (ar k 3):ℝ) ↔ f 2 < (k:ℝ)) :=
  threshold f f_rule k

theorem f_adjacent {n : ℕ} (hn : (n:ℝ) = f 2) :
    (V (ar n 3):ℝ) < f 3 ∧ f 3 < (V (ar (n+1) 3):ℝ) := by
  refine ⟨(f_threshold n).1.mpr hn.le,(f_threshold (n+1)).2.mpr ?_⟩
  rw [←hn]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

theorem plain : (V (ar (tower 2 L) 3):ℝ) < f 3 ∧ f 3 < (V (ar (tower 2 R) 3):ℝ) :=
  ⟨(f_threshold _).1.mpr two.1.le, (f_threshold _).2.mpr two.2⟩

/-- Keep the same number of arrows on both sides and vary the right argument. -/
theorem fixedArrows {n : ℕ} (hn : (n:ℝ) = f 2) :
    (V (ar n (2^(2^(n-2)))):ℝ) < f 3 ∧ f 3 < (V (ar n (ar 4 (n+9))):ℝ) := by
  rw [atTwo f f_rule, Nat.cast_inj] at hn
  let d := depth (tree 5)
  have h : 4 ≤ d := by unfold d; rw [exponent_step (n:=3) exponent_three]; omega
  change n = d + 1 at hn
  subst n
  let t : ℕ := 2^(2^(d+1-2))
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have sz : 2*t ≤ 2^(2^(d+1-1)) := by
    unfold t
    rw [← pow_succ', show d+1-1 = (d+1-2)+1 by omega]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have big : 2 ≤ ar (d+1) t := by have := ar_big (d+1) t ht; omega
  have lo := loInt (by omega : 2 ≤ d+1) le_rfl (by omega : 1 ≤ 2*t) sz big
    ((arLo (d+1) ht).trans (by omega))
  have hi := upperInt (show depth (tree 5) ≤ d from le_rfl) (capAr h)
  rw [atThree f f_rule]
  exact ⟨Nat.cast_lt.mpr (lo.trans (Nat.lt_succ_self _)),
    Nat.cast_lt.mpr ((Nat.le_add_right _ 15).trans_lt hi)⟩

end Googology.Fusible.LogBounds
