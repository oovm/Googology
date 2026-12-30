module

public import GoogologyProofs.Fusible.LogBounds.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic sum in the exponent. The upper estimate charges every child;
the lower estimate keeps only the last large child of the third profile. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

theorem wc {x : Tree} (n : ℕ) (hx : x ≠ leaf) (q : Tree) : weight (pair x q) ≤ weight (shift (pair x q) n) := by
  induction n with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih.trans (Nat.le_mul_of_pos_right _ (depth_pos (shift_ne (by simp) _)))).trans
      ((weight_growth _).2 _ _ rfl hx j)

theorem stepw {x : Tree} (_hx : x ≠ leaf) (v : Tree) :
    jump (shift (left (pair x v)) (depth (right x))) (depth (pair x v)) ≤ weight (right (pair x v)) := by
  have h := jump_mono (left (pair x v)) (depth_gap x v)
  rw [jump_shift] at h
  rw [weight_next]; omega

theorem fac (b j : ℕ) : (2^b)^j * 4 ≤ factor (2^b+2+j) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ (2:ℕ)^b+1+1 by exact Nat.add_le_add_right (Nat.zero_le _) 2)).trans (factor_exp (2^b+1))
  | succ j ih =>
    rw [←Nat.add_assoc,factor,pow_succ',mul_assoc]
    have h := Nat.mul_le_mul (show 2^b ≤ 2^b+2+j+1 by omega) ih
    omega
/-- Logarithmic cost of descending a chain, in units of the second logarithm. -/
def amp (b : ℕ) : ℕ → ℕ → ℕ
  | 0, e => e
  | j+1, e => e + amp b j (e + b*(j+1))

theorem amp_form (b j e : ℕ) : 6 * amp b j e = 6*(j+1)*e + b*j*(j+1)*(2*j+1) := by
  induction j generalizing e with
  | zero => rw [amp]; ring
  | succ j ih => rw [amp,mul_add,ih]; ring

/-- The last half of the shifts multiplies the weight at every step. -/
theorem lowerC (b j e : ℕ) (q : Tree) :
    weight (pair (chain (2^b+2+j)) q) * 2^(2^amp b j e) ≤
    weight (shift (pair (chain (2^b+2+j)) q) (2^e+2^e)) := by
  induction j generalizing e q with
  | zero =>
    let x := chain (2^b+2+0)
    have hx : x ≠ leaf := by simp [x,chain]
    have h (n : ℕ) : weight (pair x q) * 2^n ≤ weight (shift (pair x q) n) := by
      induction n with
      | zero => simp
      | succ i ih =>
        have d : 2 ≤ depth (pair x q) := by rw [split_depth]; have := depth_pos hx; omega
        rw [pow_succ,← mul_assoc]
        exact (Nat.mul_le_mul ih (d.trans (depth_shift_ge _ _))).trans ((weight_growth _).2 _ _ rfl hx i)
    rw [amp,shift_add]
    apply (h (2^e)).trans
    obtain ⟨v,eq⟩ := shift_pair x q (2^e)
    change shift (pair x q) _ = _ at eq
    change _ ≤ weight (shift (shift (pair x q) _) _)
    rw [eq,chain_shift]
    exact wc _ hx _
  | succ j ih =>
    let d := 2^b+2+j
    let x := chain (d+1)
    have hx : x ≠ leaf := by simp [x,chain]
    have hd : chain d ≠ leaf := by
      have u : 1 ≤ d := by exact (by decide : 1 ≤ 2).trans ((Nat.le_add_left 2 (2^b)).trans (Nat.le_add_right _ j))
      cases dd : d with
      | zero => omega
      | succ k => simp [chain]
    let m := 2^e
    let a := e+b*(j+1)
    let t := pair x q
    have step (i : ℕ) (hi : m ≤ i) :
        weight (shift t i) * 2^(2^amp b j a) ≤ weight (shift t (i+1)) := by
      have dep : 2^a+2^a+1 ≤ depth (shift t i) := by
        have u := displacement x q i
        change depth (shift t i) + i = depth t + jump (chain (d+1)) i at u
        rw [chain_jump] at u
        have h : 2^(b*(j+1))*4 ≤ factor (d+1) := by rw [pow_mul]; exact fac b (j+1)
        have w := Nat.mul_le_mul_left i h
        have w' : 2^a ≤ i * 2^(b*(j+1)) := by rw [show a = e+b*(j+1) from rfl,pow_add]; exact Nat.mul_le_mul_right _ hi
        have f := Nat.le_mul_of_pos_right i (Nat.two_pow_pos (b*(j+1)))
        rw [←mul_assoc] at w
        have := Nat.two_pow_pos a
        omega
      obtain ⟨v,eq⟩ := shift_pair x q i
      change shift t i = _ at eq
      rw [chain_shift] at eq
      rw [shift_succ,eq]
      rw [eq] at dep
      apply le_trans _ (stepw hx v)
      obtain ⟨z,hz⟩ := shift_pair (chain d) (right v) (depth (right x))
      rw [chain_shift] at hz
      have l : left (pair x v) = pair (chain d) (right v) := rfl
      have w : weight (pair x v) ≤ weight (pair (chain d) z) := by
        have c := wc (depth (right x)) hd (right v)
        rw [hz,←l,weight_left hx] at c; exact c
      rw [l,hz]
      refine (Nat.mul_le_mul_right _ w).trans ((ih a z).trans ?_)
      have plus := (weight_growth (pair (chain d) z)).1 (2^a+2^a) 1
      rw [one_mul] at plus
      have large := jump_mono (pair (chain d) z) dep
      have hl := weight_le_charge (chain d) z (2^a+2^a)
      unfold charge at hl
      apply le_trans _ large; rw [add_comm (weight _)] at hl; exact hl.trans plus
    have many (n : ℕ) : weight t * (2^(2^amp b j a))^n ≤ weight (shift t (m+n)) := by
      induction n with
      | zero => rw [pow_zero,mul_one,Nat.add_zero]; exact wc m hx q
      | succ n h =>
        rw [pow_succ,←mul_assoc,←Nat.add_assoc]
        exact (Nat.mul_le_mul_right _ h).trans (step _ (by omega))
    rw [amp,pow_add 2 e, Nat.mul_comm (2^e) (2^(amp b j _)),pow_mul]
    exact many m

theorem take_charge (n : ℕ) (x v : Tree) :
    weight (shift (pair x v) n) ≤ jump (pair x v) (n+1) := by
  have hl := weight_le_charge x v n
  unfold charge at hl
  have p := (weight_growth (pair x v)).1 n 1
  rw [one_mul,add_comm (jump _ n)] at p
  exact hl.trans p

theorem floorGen (b j : ℕ) (h : 2^b+2+j = 1541023937+1) : 2^(2^amp b j 0) < depth (tree 5) := by
  let i : ℕ := 1541023936
  obtain ⟨v,hv⟩ := three_child i
  have big := depth_shift_ge (tree 3) (i+1)
  rw [exponent_two] at big
  have a := lowerC b j 0 v
  rw [h] at a
  have c := (Nat.le_mul_of_pos_left _ (weight_pos _)).trans a
  have r := c.trans (take_charge _ _ _)
  have t := r.trans (jump_mono _ (show 2^0+2^0+1 ≤ depth (shift (tree 3) (i+1)) by exact (by decide : 2^0+2^0+1 ≤ 10).trans big))
  rw [exponent_step (n:=3) exponent_three]
  change _ < 1541023937 + 1 + jump (tree 3) (i+1)
  rw [jump_step (tree_ne 2),hv]
  exact lt_of_le_of_lt t (lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_add_of_pos_left (by decide)))

theorem pad {d b : ℕ} (h : d+3 ≤ 2^b) : 1+factor (d+1) ≤ 2^(b*(d+1)) := by
  have hh := factor_bound (show d+2 ≤ 2^b by omega)
  have f := Nat.mul_le_mul (show d+1+1+1 ≤ 2^b by omega) hh
  have p : 1 ≤ factor d := by cases d <;> rw [factor]; omega
  rw [Nat.succ_mul,Nat.succ_mul] at f
  rw [pow_mul,pow_succ',factor]; omega

/-- Uniform upper budget for a chain with an arbitrary tail. -/
theorem upperC (b j e : ℕ) (q : Tree) (n : ℕ) (hb : j+2 ≤ 2^b)
    (dep : depth (pair (chain j) q) ≤ 2^e) (size : n ≤ 2^e) :
    charge (pair (chain j) q) n ≤ weight (pair (chain j) q) * 2^(2^amp b j (e+1)) := by
  induction j generalizing e q n with
  | zero =>
    rw [amp]
    exact (charge_leaf q n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (size.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))))
  | succ j ih =>
    let a := e+b*(j+1)
    have kids (i : ℕ) (hi : i ≤ n) : depth (shift (pair (chain (j+1)) q) i) ≤ 2 ^ a := by
      refine (chain_shift_bound _ _ _).trans ?_
      calc
        _ ≤ 2^e + 2^e * factor (j+1) := Nat.add_le_add dep (Nat.mul_le_mul_right _ (hi.trans size))
        _ = 2^e * (1 + factor (j+1)) := by ring
        _ ≤ _ := by unfold a; rw [pow_add]; exact Nat.mul_le_mul_left _ (pad hb)
    let v := 2^amp b j (a+1)
    have le : charge (pair (chain (j+1)) q) n ≤ weight (pair (chain (j+1)) q) * 2^(n*(v+1)) := by
      apply charge_bound (by simp [chain])
      intro i hi
      have sm := (depth_left_lt (shift_ne (by simp : pair (chain (j+1)) q ≠ leaf) i)).le.trans (kids i hi.le)
      obtain ⟨u,h⟩ := chain_child j q i
      rw [h] at sm ⊢
      exact ih a u _ (by omega) sm (kids _ hi)
    apply le.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    rw [amp,show e+1+b*(j+1) = a+1 by unfold a; omega,pow_add 2 (e+1),Nat.mul_comm (2^(e+1))]
    exact absorb_step (by decide) size (Nat.two_pow_pos _)

theorem ampMono (b j k e : ℕ) (h : j ≤ k) : amp b j e ≤ amp b k e := by
  have p := Nat.mul_le_mul_right (6:ℕ) h
  have q := Nat.mul_le_mul_right (e:ℕ) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ h))
  have w := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left b h) (Nat.succ_le_succ h)) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))
  have c := Nat.add_le_add q w
  rw [←amp_form,←amp_form] at c
  omega

theorem total {n a b t : ℕ} (small : n+5 ≤ 2^b) (w : weight (tree 3) ≤ n)
    (c : charge (tree 3) n ≤ weight (tree 3)*2^(n*(2^a+1)))
    (hu : a+b+3 ≤ t) : n+1+jump (tree 3) n + 4 < 2^(2^t) := by
  have r := absorb_step (by decide : 2 ≤ 2) (show n ≤ 2^b by omega) (Nat.two_pow_pos a)
  rw [←pow_add] at r
  let k := 2^(a+(b+1))
  have pp : n+5 ≤ k := small.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : k < 2^k := Nat.lt_two_pow_self
  have h := c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) r))
  change charge _ _ ≤ _ * 2^k at h
  have v := h.trans (Nat.mul_le_mul_right _ (show weight (tree 3) ≤ 2^k by omega))
  rw [←pow_add] at v
  have u : k+k+1 ≤ 2^t := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+(b+1)+2 ≤ t)
    rw [pow_add 2 (a+(b+1)) 2] at z
    change k*4 ≤ 2^t at z; omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) u)
  rw [pow_succ]; unfold charge at v
  have l := Nat.lt_two_pow_self (n:=k+k)
  omega

theorem upperSharp {n b t : ℕ} (small : n+5 ≤ 2^b) (hb : 10 ≤ 2^b) (w : weight (tree 3) ≤ n)
    (hu : 6*(n+1+1)*(b*2^b+1)+b*(n+1)*(n+1+1)*(2*(n+1)+1) + 6*(b+3) ≤ 6*t) :
    n + 1 + jump (tree 3) n + 4 < tower 2 t := by
  let e := b*2^b
  have hh : amp b (n+1) (e+1)+b+3 ≤ t := by
    have h := amp_form b (n+1) (b*2^b+1)
    unfold e; omega
  apply total small w _ hh
  apply charge_bound (tree_ne 1)
  intro i hi
  have sm := (depth_left_lt (shift_ne (tree_ne 2) i)).le.trans (three_budget hb (by omega))
  have inp := three_budget hb (by omega : i+1+5 ≤ 2^b)
  rw [←pow_mul] at sm inp
  obtain ⟨q,eq⟩ := three_child i
  change charge (left (shift (tree 3) i)) (depth (shift (tree 3) (i+1))) ≤ weight (left (shift (tree 3) i)) * _
  rw [eq] at sm ⊢
  apply (upperC b (i+2) e q _ (by omega) sm inp).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (ampMono _ _ _ _ (by omega))))

def L := 28547255357195169207377332000

def R := 37815391048965773622309586144

theorem uExact : depth (tree 5)+4 < tower 2 R := by
  rw [exponent_step (n:=3) exponent_three]
  exact upperSharp (n:=1541023937) (b:=31) (t:=R) (by decide +kernel) (by decide +kernel) weight_three (by decide +kernel)

theorem lhs (b j x : ℕ) (g : 2^b+2+j = 1541023937+1)
    (h : 6*x ≤ 6*(j+1)*0 + b*j*(j+1)*(2*j+1)) : tower 2 x < depth (tree 5) := by
  have e := amp_form b j 0
  have hh : x ≤ amp b j 0 := by omega
  have f := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  exact f.trans_lt (floorGen b j g)

theorem lExact : tower 2 L < depth (tree 5) := lhs 25 1507469504 L (by decide +kernel) (by decide +kernel)

theorem two : (tower 2 L : ℝ) < f 2 ∧ f 2 < (tower 2 R : ℝ) := by
  rw [atTwo f f_rule]
  exact ⟨Nat.cast_lt.mpr (lExact.trans (Nat.lt_succ_self _)),
    Nat.cast_lt.mpr ((Nat.le_add_right _ 3).trans_lt uExact)⟩

theorem twoTowers : (tower 3 94 : ℝ) < f 2 ∧ f 2 < (tower 3 95 : ℝ) := by
  have eq (n : ℕ) : tower 3 n = tower 2 (2^n) := rfl
  rw [eq,eq]
  exact ⟨(Nat.cast_lt.mpr (tower_mono 2 (by decide +kernel : 2^94 < L))).trans two.1,
    two.2.trans (Nat.cast_lt.mpr (tower_mono 2 (by decide +kernel : R < 2^95)))⟩

end Googology.Fusible.LogBounds
