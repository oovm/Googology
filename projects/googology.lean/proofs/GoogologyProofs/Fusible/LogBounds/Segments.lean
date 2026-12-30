module

public import GoogologyProofs.Fusible.LogBounds.Hierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weight-relative upper estimates over ordinal segments. Fine controls one
head and an arbitrary tail. Below quantifies over smaller ranks and inputs. -/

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

def Fine (a : Tr) (s T : ℕ) := ∀ (v : Tr) (n : ℕ), n ≤ s → 8*depth (pair a v) ≤ s →
  ∃ k : ℕ, (k+1)*s ≤ T ∧ charge (pair a v) n ≤ weight (pair a v) * 2^k

def Below (B : O) (s T : ℕ) := ∀ a : Tr, ρ a < B → ∀ r, 16 ≤ r → r ≤ s → Fine a r T

theorem Below.down {B : O} {T : ℕ} (b : Below B t T) (h : s ≤ t) : Below B s T :=
  fun a ha r hr m => b a ha r hr (m.trans h)

def One (D : O) (o : Tr) := ∀ (a y : Tr) (s T : ℕ), ρ a < D → ρ o ≤ ρ y → 16 ≤ s → H y s ≤ T →
    Below (ρ a) (H y s) T → ∀ r, 16 ≤ r → r ≤ s → Fine a r T

def plus (u : Tr) : Tr → Tr
  | leaf => u
  | pair a v => pair a (plus u v)

theorem pl (u v : Tr) : ρ (plus u v) = ρ u + ρ v ∧ sz (plus u v) = sz u + sz v := by
  induction v with
  | leaf => simp [plus,rank,sz]
  | pair a v _ ih => rw [plus,rank,rank,ih.1,sz,sz,ih.2,add_assoc]; exact ⟨rfl,by omega⟩

theorem pick {B : O} (l : B < ρ w) (h : ρ w < B + ω^ρ z) :
    ∃ a : Tr, sz a < sz w ∧ ρ a < ρ z ∧ ρ w ≤ B + ω^ρ a * (sz w:O) := by
  induction w with
  | leaf => exact (not_lt_of_ge (zero_le (a:=B)) l).elim
  | pair x v _ ih =>
    have p := smallterm l h
    have f : ∃ a : Tr, sz a < sz (pair x v) ∧ ρ a < ρ z ∧ ρ x ≤ ρ a ∧ ρ v ≤ B + ω^ρ a * (sz v:O) := by
      by_cases b : ρ v ≤ B
      · exact ⟨x,by rw [sz]; omega,p,le_rfl,b.trans le_self_add⟩
      obtain ⟨a,t,g,k⟩ := ih (lt_of_not_ge b) ((less x v).2.trans h)
      rcases le_total (ρ x) (ρ a) with e | e
      · exact ⟨a,by rw [sz]; omega,g,e,k⟩
      exact ⟨x,by rw [sz]; omega,p,le_rfl,k.trans (add_le_add_right (mul_le_mul_of_nonneg_right (opow_le_opow_right (by simp) e) zero_le) _)⟩
    obtain ⟨a,t,g,e,k⟩ := f
    refine ⟨a,t,g,?_⟩
    apply (add_le_add k (opow_le_opow_right (by simp) e)).trans
    rw [add_assoc,←mul_add_one,←Nat.cast_succ]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by rw [sz]; omega)) zero_le) _

theorem segments {D : O} {o : Tr} (run : One D o) (os : sz o ≤ 7) (z : Tr)
    (B : O) {y : Tr} {s T : ℕ} (sy : ρ o + ρ z ≤ ρ y) (hs : 16 ≤ s)
    (u : H y s ≤ T) (tail : Below B (H y s) T) :
    Below (min D (B + ω^ρ z)) s T := by
  induction z using (InvImage.wf rank (wellFounded_lt (α := O))).induction generalizing B y s with
  | h z ih =>
    intro w hw r hr rs
    obtain ⟨d,h⟩ := lt_min_iff.mp hw
    rcases lt_trichotomy (ρ w) B with lt|eq|gt
    · exact tail w lt r hr (rs.trans (Nat.le_of_succ_le (hbig _ _ (by omega))))
    · rw [←eq] at tail
      exact run w y s T d (le_self_add.trans sy) hs u tail r hr rs
    intro v n hn hd
    obtain ⟨a,szs,az,aw⟩ := pick gt h
    have szw := sd (pair w v)
    rw [sz] at szw
    obtain ⟨p,py,e⟩ := peel y (plus o a) (s:=s) (by rw [(pl o a).2]; omega)
       (by rw [(pl o a).1]; exact (add_lt_add_right az _).trans_le sy)
    rw [(pl o a).1] at py
    rw [e] at tail u
    let F (j : ℕ) := (H p)^[j] s
    have grow (j : ℕ) : s+j ≤ F j := ib p (by omega) j
    have blocks (j i : ℕ) (ji : i+j=s) : Below (min D (B + ω^ρ a * (j:O))) (F i) T := by
      induction j generalizing i with
      | zero =>
        rw [Nat.add_zero] at ji; subst i
        simp only [Nat.cast_zero,mul_zero,add_zero]
        exact fun b hb => tail b (lt_min_iff.mp hb).2
      | succ j ij =>
        have b := ij (i+1) (by omega)
        have c : H p (F i) = F (i+1) := (Function.iterate_succ_apply' _ _ _).symm
        rw [←c] at b
        have k := ih a az (min D (B + ω^ρ a * (j:O))) py (by have := grow i; omega : 16 ≤ F i)
          (by rw [c]; exact (ip p (by omega : 1 ≤ s) (by omega : i+1 ≤ s)).trans u) b
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        rcases le_total (B + ω^ρ a * (j:O)) D with q|q
        · rw [min_eq_right q] at k; exact k
        rw [min_eq_left q] at k
        rw [min_eq_left (le_self_add : D ≤ D + ω^ρ a)] at k
        exact fun b hb => k b (lt_min_iff.mp hb).1
    have use := blocks s 0 (by omega)
    have big := add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega : sz w < s)) (opow_pos (ρ a) omega0_pos)) B
    exact use w (lt_min_iff.mpr ⟨d,aw.trans_lt big⟩) r hr rs v n hn hd

def Speed (D : O) (o : Tr) := ∀ (a y : Tr) (s : ℕ), ρ a < D → ρ o ≤ ρ y → 16 ≤ s → depth a ≤ s →
   12*(s+1)^2 + 8*jump a s ≤ H y s

theorem doOne {D : O} {o : Tr} (step : Speed D o) : One D o := by
  intro a y s T ha hy hs hu tail r hr rs v n hn hd
  have ds : depth a ≤ s := by rw [split_depth] at hd; omega
  have big := step a y s ha hy hs ds
  let t := H y s
  change _ ≤ t at big
  have kt : 2*(s+1)*s ≤ t := by nlinarith
  have st : s ≤ t := by nlinarith
  have cap (i : ℕ) (hi : i ≤ n) : 8*depth (shift (pair a v) i) ≤ t := by
    have h := displacement a v i
    have u := jump_mono a (hi.trans (hn.trans rs))
    nlinarith
  by_cases h : a = leaf
  · subst a
    exact ⟨n, (show (n+1)*r ≤ t by nlinarith).trans hu,charge_leaf _ _⟩
  let k := T / t
  have pos : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by rw [one_mul]; exact hu)
  refine ⟨n*(k+1),?_,?_⟩
  · apply le_trans _ (Nat.div_mul_le_self T t)
    calc
      _ ≤ (s*(k+k)+k)*s := Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul (hn.trans rs) (by omega)) pos) rs
      _ ≤ k*t := by nlinarith [Nat.mul_le_mul_left k kt]
  apply charge_bound h
  intro i hi
  obtain ⟨u,e⟩ := shift_pair a v i
  have form : left (shift (pair a v) i) = pair (left (shift a i)) (right u) := by
    rw [e]; cases b : shift a i with
    | leaf => exact (shift_ne h i b).elim
    | pair => rfl
  have c := cap i hi.le
  have d := cap (i+1) hi
  have m := depth_left_lt (shift_ne (by simp : pair a v ≠ leaf) i)
  have l := ((moves _).2 (shift_ne h i)).trans_eq (shift_rank a i)
  rw [form] at m ⊢
  obtain ⟨j,jh,je⟩ := tail _ l t (by omega) le_rfl (right u) (depth (shift (pair a v) (i+1))) (by omega) (by omega)
  have jk := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr jh
  exact je.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le jk)))

theorem dbl {p : Tr} (hp : ρ (chain 2) < ρ p) (s : ℕ) (h : 16 ≤ s) : 2^(2^s) ≤ H p s := by
  obtain ⟨b,l,e⟩ := peel p (chain 2) (by change 2 < s; omega) hp
  have q : 1+1 ≤ ρ b := by simpa [chain,rank] using l
  have j := hbig b s (by omega)
  rw [e]
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2) (exponent q (by omega : 2 ≤ s))).trans (exponent q (by omega))).trans (ip b (by omega : 1 ≤ s) (show 2 ≤ s by omega))

theorem poly {s : ℕ} (h : 16 ≤ s) : 16*(s+1)^2 ≤ 2^s := by
  induction s,h using Nat.le_induction with
  | base => decide
  | succ s h ih => rw [pow_succ 2 s]; nlinarith

theorem midcap {s k n : ℕ} (h : 16 ≤ s) (a : k ≤ s*(s+1)) (u : n ≤ 2^k) :
    12*(s+1)^2+8*n ≤ 2^(2^s) := by
  have b := poly h
  have c : s ≤ 2^s := Nat.lt_two_pow_self.le
  have x := poly (show 16 ≤ 2^s by omega)
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+4 ≤ 2^s by nlinarith)
  rw [pow_add] at z
  nlinarith [Nat.mul_self_le_mul_self c]

theorem tailCharge {D : O} {T r : ℕ} (b : Below D r T) (hs : 16 ≤ r) (h : r ≤ T) (a : Tr)
    (l : ρ a < ω^D) (d : 8*depth a ≤ r) : charge a r ≤ 2^(T*(sz a+1)) := by
  induction a with
  | leaf => rw [sz,zero_add,mul_one,charge,weight,jump]; have := Nat.lt_two_pow_self (n:=T); omega
  | pair x v _ ih =>
    have hd : 8*depth v ≤ r := by have := depth_shift_ge v (depth x); rw [split_depth] at d; omega
    have c := ih ((less x v).2.trans l) hd
    have f : ρ x < D := (opow_lt_opow_iff_right one_lt_omega0).mp ((show ω^ρ x ≤ ρ (pair x v) from le_add_self).trans_lt l)
    have w : weight (pair x v) ≤ charge v r := by
      rw [weight_pair,charge]; have := weight_pos v; have := jump_mono v (show depth (pair x v) ≤ r by omega); omega
    obtain ⟨k,g,q⟩ := b x f r hs le_rfl v r le_rfl d
    have kt : k ≤ T := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans g)
    apply q.trans
    apply (Nat.mul_le_mul (w.trans c) (Nat.pow_le_pow_right (by decide : 0 < 2) kt)).trans
    rw [←pow_add,←Nat.mul_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by rw [sz]; omega))

theorem cut {D : O} {o : Tr} (step : Speed D o) (os : sz o ≤ 7) (z : Tr)
    (hh : D ≤ ω^ρ z) {y : Tr} {s : ℕ} (sy : ρ o + ρ z ≤ ρ y) (hs : 16 ≤ s) :
    Below D s (H y s) := by
  have b := segments (doOne step) os z 0 sy hs le_rfl (fun a ha => (not_lt_of_ge zero_le ha).elim)
  rwa [zero_add,min_eq_left hh] at b

theorem ascend {D : O} {o : Tr} (step : Speed D o) (os : sz o ≤ 7) (z : Tr)
    (hh : D ≤ ω^ρ z) (p : Tr) (a0 : ρ o + ρ z ≤ ρ p) (a1 : ρ (chain 2) < ρ p) (sp : sz p ≤ 10) :
    Speed (ω^D) (pair leaf p) := by
  intro a y s l hy hs d
  have yp : ρ p < ρ y := (less _ _).2.trans_le hy
  obtain ⟨u,h,e⟩ := peel y p (s:=s) (by omega) yp
  have h2 := a1.trans_le h
  let r := H u s
  let t := H u r
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^(2^s) ≤ r := dbl h2 s hs
    have := Nat.lt_two_pow_self (n:=2^s)
    nlinarith
  have rt : r ≤ t := Nat.le_of_succ_le (hbig u r (by omega))
  have b : Below D r t := cut step os z hh (a0.trans h) (by omega)
  have c := tailCharge b (by omega) rt a l (by omega)
  have ju : jump a s ≤ 2^(t*(sz a+1)) := (jump_mono a (by omega : s ≤ r)).trans ((Nat.le_add_left _ (weight a)).trans c)
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have ll := dbl h2 t (by omega)
  rw [e]
  apply le_trans _ (ip u (by omega : 1 ≤ s) (show 3 ≤ s by omega))
  apply le_trans _ (aux.trans ll)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

theorem chainOnly (a : Tr) (h : ρ a < ω) : ∃ k, a = chain k := by
  induction a with
  | leaf => exact ⟨0,rfl⟩
  | pair x v _ ih =>
    obtain ⟨k,rfl⟩ := ih ((less x v).2.trans h)
    cases x with
    | leaf => exact ⟨k+1,rfl⟩
    | pair u w =>
      have p := (less u w).2
      have r : ω ≤ ω^ρ (pair u w) := left_le_opow _ (zero_le.trans_lt p)
      exact (h.not_ge (r.trans le_add_self)).elim

theorem finiteWork (u : Tr) (e : 1+1 ≤ ρ u) {r : ℕ} (hr : 16 ≤ r) : Below ω r ((H u)^[4] r) := by
  intro a h s hs sr v n hn hd
  obtain ⟨k,rfl⟩ := chainOnly a h
  have le : k ≤ r := by rw [split_depth,chain_depth] at hd; omega
  let b := r+2
  let j := 1+b*r
  have hb : 2 ≤ b := by unfold b; omega
  have c := charge_chain (K:=j) hb k v n 1 (by unfold b; omega) (Nat.add_le_add_left (Nat.mul_le_mul_left b le) _) (by rw [pow_one]; unfold b; omega) (by rw [pow_one]; unfold b; omega)
  refine ⟨_,?_,c⟩
  let t := H u r
  let x := H u t
  let z := H u x
  have ht : 2^r ≤ t := exponent e (by omega)
  have g := poly hr
  have rt : 16 ≤ t := by nlinarith
  have tx : 2^t ≤ x := exponent e (by omega)
  have f := poly rt
  have rx : 16 ≤ x := by nlinarith
  have xz : 2^x ≤ z := exponent e (by omega)
  have q := poly rx
  have rz : 16 ≤ z := by nlinarith
  have be : b ≤ 2^r := by unfold b; nlinarith
  have cc : r*(j+1)*(k+1) ≤ x := by
    have p : r*(k+1) ≤ t := by nlinarith
    have m : j+1 ≤ t := by unfold j b; nlinarith
    rw [mul_right_comm]
    exact (Nat.mul_le_mul p m).trans (by nlinarith)
  have zz : (b^(j+1))^(k+1) ≤ z := by
    apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left be (j+1)) (k+1))
    rw [←pow_mul,←pow_mul,←mul_assoc]
    exact (Nat.pow_le_pow_right (by decide) cc).trans xz
  have sz : s ≤ z := sr.trans ((Nat.lt_two_pow_self.le.trans ht).trans ((Nat.lt_two_pow_self.le.trans tx).trans (Nat.lt_two_pow_self.le.trans xz)))
  apply le_trans _ (exponent e (by omega : 2 ≤ z))
  exact (Nat.mul_le_mul (Nat.succ_le_succ zz) sz).trans (by have := poly rz; nlinarith)

theorem medSpeed : Speed (ω^ω) (chain 3) := by
  intro a y s l hy hs d
  have lt : ρ (chain 2) < ρ y := (show ρ (chain 2) < ρ (chain 3) by rw [chainO,chainO]; norm_cast).trans_le hy
  obtain ⟨u,h,e⟩ := peel y (chain 2) (s:=s) (by change 2 < s; omega) lt
  have h2 : 1+1 ≤ ρ u := by simpa [chain,rank] using h
  let r := H u s
  let t := (H u)^[4] r
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^s ≤ r := exponent h2 (by omega : 2 ≤ s)
    nlinarith
  have rt : r ≤ t := (Nat.le_add_right r 4).trans (ib u (by omega) _)
  have b : Below ω r t := finiteWork u h2 (by omega)
  have c := tailCharge b (by omega) rt a l (by omega)
  have ju : jump a s ≤ 2^(t*(sz a+1)) := (jump_mono a (by omega : s ≤ r)).trans ((Nat.le_add_left _ (weight a)).trans c)
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have p := exponent h2 (by omega : 2 ≤ t)
  have pp := hbig u t (by omega)
  have ll := (Nat.pow_le_pow_right (by decide : 0 < 2) p).trans (exponent h2 (by omega))
  rw [e]
  apply le_trans _ (ip u (by omega : 1 ≤ s) (show 7 ≤ s by omega))
  apply le_trans _ (aux.trans ll)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

theorem quick (a u : Tr) (s : ℕ) (l : ρ a < ω^ω) (h2 : 1+1 ≤ ρ u) (hs : 16 ≤ s) (d : depth a ≤ s) :
    12*(s+1)^2 + 8*jump a s ≤ (H u)^[7] s := by
  let r := H u s
  let t := (H u)^[4] r
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^s ≤ r := exponent h2 (by omega : 2 ≤ s)
    nlinarith
  have rt : r ≤ t := (Nat.le_add_right r 4).trans (ib u (by omega) _)
  have b : Below ω r t := finiteWork u h2 (by omega)
  have c := tailCharge b (by omega) rt a l (by omega)
  have ju : jump a s ≤ 2^(t*(sz a+1)) := (jump_mono a (by omega : s ≤ r)).trans ((Nat.le_add_left _ (weight a)).trans c)
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have p := exponent h2 (by omega : 2 ≤ t)
  have pp := hbig u t (by omega)
  have ll := (Nat.pow_le_pow_right (by decide : 0 < 2) p).trans (exponent h2 (by omega))
  apply le_trans _ (aux.trans ll)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

theorem quickOne {a y : Tr} {s T : ℕ} (ha : ρ a < ω^ω) (hy : 1+1 ≤ ρ y) (hs : 16 ≤ s)
    (hu : (H y)^[7] s ≤ T) (tail : Below (ρ a) ((H y)^[7] s) T) :
    ∀ r, 16 ≤ r → r ≤ s → Fine a r T := by
  intro r hr rs v n hn hd
  have ds : depth a ≤ s := by rw [split_depth] at hd; omega
  have big := quick a y s ha hy hs ds
  let t := (H y)^[7] s
  change _ ≤ t at big
  have kt : 2*(s+1)*s ≤ t := by nlinarith
  have st : s ≤ t := by nlinarith
  have cap (i : ℕ) (hi : i ≤ n) : 8*depth (shift (pair a v) i) ≤ t := by
    have h := displacement a v i
    have u := jump_mono a (hi.trans (hn.trans rs))
    nlinarith
  by_cases h : a = leaf
  · subst a
    exact ⟨n, (show (n+1)*r ≤ t by nlinarith).trans hu,charge_leaf _ _⟩
  let k := T / t
  have pos : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by rw [one_mul]; exact hu)
  refine ⟨n*(k+1),?_,?_⟩
  · apply le_trans _ (Nat.div_mul_le_self T t)
    calc
      _ ≤ (s*(k+k)+k)*s := Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul (hn.trans rs) (by omega)) pos) rs
      _ ≤ k*t := by nlinarith [Nat.mul_le_mul_left k kt]
  apply charge_bound h
  intro i hi
  obtain ⟨u,e⟩ := shift_pair a v i
  have form : left (shift (pair a v) i) = pair (left (shift a i)) (right u) := by
    rw [e]; cases b : shift a i with
    | leaf => exact (shift_ne h i b).elim
    | pair => rfl
  have c := cap i hi.le
  have d := cap (i+1) hi
  have m := depth_left_lt (shift_ne (by simp : pair a v ≠ leaf) i)
  have l := ((moves _).2 (shift_ne h i)).trans_eq (shift_rank a i)
  rw [form] at m ⊢
  obtain ⟨j,jh,je⟩ := tail _ l t (by omega) le_rfl (right u) (depth (shift (pair a v) (i+1))) (by omega) (by omega)
  have jk := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr jh
  exact je.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le jk)))

theorem highSpeed : Speed (ω^(ω^ω:O)) (pair leaf oa) := by
  have m : ρ (chain 3) < ω := by rw [chainO]; exact natCast_lt_omega0 _
  exact ascend medSpeed (by decide) oa (by rw [ra]) oa
    (by rw [ra,add_omega0 m]) (by rw [ra,chainO]; exact natCast_lt_omega0 _) (by decide)

theorem upB {i j : ℕ} (h : i < j) : ρ (B i) < ρ (B j) := by
  rw [rB,rB,opow_lt_opow_iff_right one_lt_omega0,opow_lt_opow_iff_right one_lt_omega0]; exact_mod_cast h

theorem nextO {a : Tr} (h : a ≠ leaf) (v : Tr) (j : ℕ) :
    ρ (left (shift (pair a v) (j+1))) = ρ (left (shift (pair a v) j)) + ω ^ ρ (left (shift a (j+1))) := by
  obtain ⟨u,e⟩ := shift_pair a v j
  have ne := shift_ne h (j+1)
  rw [shift_succ,e,right_pair,shift_succ] at *
  cases eq : right (shift a j) with
  | leaf => contradiction
  | pair x y => rw [left,rank,(moves _).1]

theorem startO {a : Tr} (h : a ≠ leaf) (v : Tr) :
    ρ (left (pair a v)) = ρ v + ω ^ ρ (left a) := by
  cases a with
  | leaf => contradiction
  | pair => rw [left,rank,(moves _).1]

theorem o3 (j : ℕ) : ρ (left (shift (tree 3) j)) = ρ (W (j+2)) := by
  rw [rW]
  change ρ (left (shift (pair (tree 2) (tree 2)) j)) = _
  induction j with
  | zero =>
    rw [shift_zero,startO (tree_ne 1),show left (tree 2) = chain 2 from left_two 0, chainO]
    have a : ρ (tree 2) = ω := by simp [tree,rank]
    rw [a,add_omega0_opow (by simpa using ((opow_lt_opow_iff_right (a:=(ω:O)) one_lt_omega0).mpr (show (1:O) < ↑(0+2:ℕ) by norm_cast)))]
  | succ j ih =>
    rw [nextO (tree_ne 1),ih,left_two,chainO,add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast (by omega : j+2 < j+1+2)))]

theorem o4 (j : ℕ) : ρ (left (shift (tree 4) j)) = ρ (B (j+2)) := by
  change ρ (left (shift (pair (tree 3) (tree 3)) j)) = _
  induction j with
  | zero =>
    rw [shift_zero,startO (tree_ne 2),show ρ (left (tree 3)) = ρ (W (0+2)) from o3 0,rW,rB]
    have a : ρ (tree 3) = ρ (B 1) := by
      have z : ρ (tree 2) = ω := by simp [tree,rank]
      change ρ (pair (tree 2) (tree 2)) = _
      rw [rank,z,rB,Nat.cast_one,opow_one,add_omega0_opow (by simpa using ((opow_lt_opow_iff_right (a:=(ω:O)) one_lt_omega0).mpr one_lt_omega0))]
    rw [a,add_omega0_opow (by rw [←rB]; exact upB (by decide))]
  | succ j ih =>
    rw [nextO (tree_ne 2),ih,o3,rW,rB (j+1+2),add_omega0_opow (by rw [←rB]; exact upB (by omega : j+2 < j+1+2))]

theorem stepW {i j : ℕ} (h : i < j) : ρ (W i) < ρ (W j) := by
  rw [rW,rW,opow_lt_opow_iff_right one_lt_omega0]; exact_mod_cast h

theorem sC (j : ℕ) : sz (chain j) = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [chain,sz,ih]

theorem collect {D : O} {o : Tr} (step : Speed D o) (os : sz o ≤ 7) (z : Tr)
    (hh : ω^ρ z ≤ D) {y : Tr} {s : ℕ} (sy : ρ o + ρ z ≤ ρ y) (hs : 16 ≤ s) :
    Below (ω^ρ z) s (H y s) := by
  have b := segments (doOne step) os z 0 sy hs le_rfl (fun a ha => (not_lt_of_ge zero_le ha).elim)
  rwa [zero_add,min_eq_right hh] at b

theorem rwT (k : ℕ) : ρ (tree (k+1)) = ω^ρ (tree k) := by
  change ρ (pair (tree k) (tree k)) = _
  rw [rank]
  have lt : ρ (tree k) < ω ^ ρ (tree k) := by simpa [rank] using (less (tree k) leaf).1
  exact add_omega0_opow lt

theorem r3t : ρ (tree 3) = ω^ω := by rw [rwT 2,rwT 1]; simp [tree,rank]

theorem r4t : ρ (tree 4) = ω^(ω^ω:O) := by rw [rwT 3,r3t]

def cost (z y : Tr) (s : ℕ) := if z = leaf then (H y)^[7] s else H y s

theorem fastSeg (z : Tr) (B : O) {y : Tr} {s T : ℕ} (sy : ρ (chain 2) + ρ z ≤ ρ y) (hs : 16 ≤ s)
    (u : cost z y s ≤ T) (tail : Below B (cost z y s) T) :
    Below (min (ω^ω) (B + ω^ρ z)) s T := by
  induction z using (InvImage.wf rank (wellFounded_lt (α := O))).induction generalizing B y s with
  | h z ih =>
    intro w hw r hr rs
    obtain ⟨d,h⟩ := lt_min_iff.mp hw
    by_cases ne : z = leaf
    · subst z
      rw [cost,ite_eq_left rfl] at u tail
      rw [show ρ leaf = 0 from rfl,opow_zero,←succ_eq_add_one,lt_succ_iff] at h
      have hy : 1+1 ≤ ρ y := by simpa [chain,rank] using sy
      exact quickOne d hy hs u (fun b hb => tail b (hb.trans_le h)) r hr rs
    rw [cost,ite_eq_right ne] at u tail
    rcases lt_trichotomy (ρ w) B with lt|eq|gt
    · exact tail w lt r hr (rs.trans (Nat.le_of_succ_le (hbig _ _ (by omega))))
    · rw [←eq] at tail
      have pos : 1 ≤ ρ z := by
        cases z with
        | leaf => contradiction
        | pair a v => exact (le_add_self : (1:O) ≤ ρ v+1).trans (add_one_le_iff.mpr (less a v).2)
      have g : ρ (chain 3) ≤ ρ y := by
        apply le_trans _ sy
        apply le_trans _ (add_le_add_right pos _)
        rw [chainO,chainO]; norm_cast
      exact doOne medSpeed w y s T d g hs u tail r hr rs
    intro v n hn hd
    obtain ⟨a,szs,az,aw⟩ := pick gt h
    have szw := sd (pair w v)
    rw [sz] at szw
    obtain ⟨p,py,e⟩ := peel y (plus (chain 2) a) (s:=s) (by rw [(pl _ a).2]; change 2 + sz a < s; omega)
       (by rw [(pl _ a).1]; exact (add_lt_add_right az _).trans_le sy)
    rw [(pl _ a).1] at py
    rw [e] at tail u
    let F (j : ℕ) := (H p)^[j] s
    have grow (j : ℕ) : s+j ≤ F j := ib p (by omega) j
    let D : O := ω^ω
    have blocks (j i : ℕ) (ji : i+7*j≤s) : Below (min D (B + ω^ρ a * (j:O))) (F i) T := by
      induction j generalizing i with
      | zero =>
        simp only [Nat.cast_zero,mul_zero,add_zero]
        exact fun b hb => tail.down (ip p (by omega : 1 ≤ s) (show i ≤ s by omega)) b (lt_min_iff.mp hb).2
      | succ j ij =>
        have b := ij (i+7) (by omega)
        have c : cost a p (F i) ≤ F (i+7) := by
          rw [Nat.add_comm i 7,show F (7+i) = (H p)^[7] (F i) from Function.iterate_add_apply _ _ _ _]
          unfold cost; split
          · exact le_rfl
          · exact ip p (by have := grow i; omega : 1 ≤ F i) (by decide : 1 ≤ 7)
        have k := ih a az (min D (B + ω^ρ a * (j:O))) py (by have := grow i; omega : 16 ≤ F i)
          (c.trans ((ip p (by omega : 1 ≤ s) (by omega : i+7 ≤ s)).trans u)) (b.down c)
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        rcases le_total (B + ω^ρ a * (j:O)) D with q|q
        · rw [min_eq_right q] at k; exact k
        rw [min_eq_left q] at k
        rw [min_eq_left (le_self_add : D ≤ D + ω^ρ a)] at k
        exact fun b hb => k b (lt_min_iff.mp hb).1
    have use := blocks (sz w+1) 0 (by omega)
    have big := add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega : sz w < sz w+1)) (opow_pos (ρ a) omega0_pos)) B
    exact use w (lt_min_iff.mpr ⟨d,aw.trans_lt big⟩) r hr rs v n hn hd

theorem rapid {z y : Tr} (nz : z ≠ leaf) (hh : ω^ρ z ≤ ω^ω) (sy : ρ (chain 2) + ρ z ≤ ρ y) (s : ℕ) (hs : 16 ≤ s) : Below (ω^ρ z) s (H y s) := by
  have b := fastSeg z 0 sy hs le_rfl (fun a ha => (not_lt_of_ge zero_le ha).elim)
  rwa [zero_add,min_eq_right hh,cost,ite_eq_right nz] at b

theorem edge {D : O} {y : Tr} (l : D < ω^ω) (h : ρ (chain 3) ≤ ρ y)
    (inB : ∀ r, 16 ≤ r → Below D r (H y r)) (r : ℕ) (hr : 16 ≤ r) :
    Below (D+1) r (H y (H y r)) := by
  intro a ha u hu ur
  have er := hbig y r (by omega)
  have ax : ρ a ≤ D := by rwa [←succ_eq_add_one,lt_succ_iff] at ha
  have b := inB (H y r) (by omega)
  exact doOne medSpeed a y r _ (ax.trans_lt l) h hr (Nat.le_of_succ_le (hbig _ _ (by omega)))
    (fun z hz => b z (hz.trans_le ax)) u hu ur

theorem finishB {k : ℕ} (steps : 7 ≤ k) {a y : Tr} {n d : ℕ} {D : O} (ne : a ≠ leaf)
    (hn : n ≤ s) (hs : 16 ≤ s) (hd : depth (pair a a) ≤ s) (wt : weight (pair a a) ≤ s)
    (cp : ρ (chain 2) < ρ y) (hh : ρ a < ω^D)
    (upper : ∀ r, 16 ≤ r → Below D r (H y (H y r)))
    (sub : ∀ i < n, ρ (left (shift a i)) < D)
    (eq : d = n+1+jump (pair a a) n) : d+16 < (H y)^[k] s := by
  let r := H y s
  let t := H y (H y r)
  let u := H y t
  let w := H y (H y u)
  have e2 : 1 ≤ ρ y := (show 1 ≤ ρ (chain 2) by rw [chainO]; norm_cast).trans cp.le
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^(2^s) ≤ r := dbl cp s hs
    have := Nat.lt_two_pow_self (n:=2^s)
    nlinarith
  have rt : 2*r ≤ t := (double e2 (by omega : 1 ≤ r)).trans (Nat.le_of_succ_le (hbig _ _ (by have := hbig y r (by omega); omega)))
  have tu : 2*t ≤ u := double e2 (by omega)
  have uw : 2*u ≤ w := (double e2 (by omega : 1 ≤ u)).trans (Nat.le_of_succ_le (hbig _ _ (by have := hbig y u (by omega); omega)))
  have da : depth a ≤ s := by rw [split_depth] at hd; omega
  have tc := tailCharge (upper r (by omega)) (by omega) (by omega) a hh (by omega)
  have ju : jump a s ≤ 2^(t*(sz a+1)) := (jump_mono a (by omega : s ≤ r)).trans ((Nat.le_add_left _ (weight a)).trans tc)
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have big : 12*(t+1)^2+8*jump a s ≤ u := aux.trans (dbl cp t (by omega))
  have cap (i : ℕ) (hi : i ≤ n) : 8*depth (shift (pair a a) i) ≤ u := by
    have h := displacement a a i
    have c := jump_mono a (hi.trans hn)
    nlinarith
  have b : charge (pair a a) n ≤ weight (pair a a) * 2^(n*(w+1)) := by
    apply charge_bound ne
    intro i hi
    obtain ⟨q,e⟩ := shift_pair a a i
    have form : left (shift (pair a a) i) = pair (left (shift a i)) (right q) := by
      rw [e]; cases c : shift a i with
      | leaf => exact (shift_ne ne i c).elim
      | pair => rfl
    have c := cap i hi.le
    have j := cap (i+1) hi
    have m := depth_left_lt (shift_ne (by simp : pair a a ≠ leaf) i)
    rw [form] at m ⊢
    obtain ⟨k,g,l⟩ := upper u (by omega) _ (sub i hi) u (by omega) le_rfl (right q) (depth (shift (pair a a) (i+1))) (by omega) (by omega)
    exact l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans g))))
  have sw : weight (pair a a) ≤ 2^w := (by omega : weight (pair a a) ≤ w).trans Nat.lt_two_pow_self.le
  have jj := b.trans (Nat.mul_le_mul_right _ sw)
  rw [←pow_add,charge] at jj
  have cc := midcap (s:=w) (by omega) (show w+n*(w+1) ≤ w*(w+1) by nlinarith) ((Nat.le_add_left _ _).trans jj)
  apply lt_of_lt_of_le _ (ip y (by omega : 1 ≤ s) steps)
  apply lt_of_lt_of_le _ (dbl cp w (by omega))
  nlinarith

theorem unpack (x v : Tr) (s : ℕ) (hs : 1 ≤ s) : ∃ y, ρ v ≤ ρ y ∧ H (pair x v) s = (H y)^[s] s := by
  induction x using (InvImage.wf rank (wellFounded_lt (α := O))).induction generalizing v with
  | h x ih =>
    cases x with
    | leaf => exact ⟨v,le_rfl,by rw [H]⟩
    | pair a b =>
      rw [H]
      cases a with
      | leaf =>
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [fs,rep]
        obtain ⟨y,h,e⟩ := ih b (less leaf b).2 (rep b v k)
        exact ⟨y,(by rw [rrep]; exact le_self_add : ρ v ≤ ρ (rep b v k)).trans h,e⟩
      | pair c d => rw [fs]; exact ih _ (fall _ (by simp) _) _

theorem extra (m : ℕ) (hm : 1 ≤ m) :
  ∃ y, ρ (W (m+1))+1 ≤ ρ y ∧ V (m+2) = (H y)^[m+2] (m+2) := by
  rw [Veq,show W (m+2) = pair (chain (m+2)) leaf from rfl,show chain (m+2) = pair leaf (chain (m+1)) from rfl,H,fs,rep]
  obtain ⟨y,l,e⟩ := unpack (chain (m+1)) (rep (chain (m+1)) leaf (m+1)) (m+2) (by omega)
  refine ⟨y,le_trans ?_ l,e⟩
  rw [rep,rank,rW,chainO]
  have b : ω^((m+1:ℕ):O) ≤ ρ (rep (chain (m+1)) leaf m) := by
    rw [rrep,rank,zero_add,chainO]; exact le_mul_of_one_le_right zero_le (by exact_mod_cast hm)
  exact add_le_add b (by simpa using add_one_le_iff.mpr (opow_pos ((m+1:ℕ):O) omega0_pos))

def Z (n : ℕ) := pair leaf (W (n+1))

theorem rz (n : ℕ) : ρ (Z n) = ρ (W (n+1))+1 := by rw [Z,rank,show ρ leaf = 0 from rfl,opow_zero]

theorem wtD (k : ℕ) : weight (tree (k+1)) ≤ depth (tree (k+2)) := by
  change weight (tree (k+1)) ≤ depth (tree (k+1+1))
  rw [exponent_step (n:=k) rfl]
  change weight (pair (tree k) (tree k)) ≤ depth (pair (tree k) (tree k))+1+jump (tree k) (depth (pair (tree k) (tree k)))
  rw [weight_pair]; omega

theorem edgeC {D : O} {y z : Tr} (l : D < ω^ω) (h : ρ (chain 3) ≤ ρ z)
    (inB : ∀ r, 16 ≤ r → Below D r (H y r)) (r : ℕ) (hr : 16 ≤ r) :
    Below (D+1) r (H y (H z r)) := by
  intro a ha u hu ur
  have er := hbig z r (by omega)
  have ax : ρ a ≤ D := by rwa [←succ_eq_add_one,lt_succ_iff] at ha
  have b := inB (H z r) (by omega)
  exact doOne medSpeed a z r _ (ax.trans_lt l) h hr (Nat.le_of_succ_le (hbig y (H z r) (by omega)))
    (fun z hz => b z (hz.trans_le ax)) u hu ur

theorem finishC {a y z : Tr} {n d : ℕ} {D D0 : O} (ne : a ≠ leaf)
    (hn : n ≤ s) (hs : 16 ≤ s) (hd : depth (pair a a) ≤ s) (wt : weight (pair a a) ≤ s)
    (cp : ρ (chain 2) < ρ z)  (hh : ρ a < ω^D0)
    (start : ∀ r, 16 ≤ r → Below D0 r (H z r))
    (upper : ∀ r, 16 ≤ r → Below D r (H y (H z r)))
    (sub : ∀ i < n, ρ (left (shift a i)) < D)
    (eq : d = n+1+jump (pair a a) n) : d+16 < H z (H y ((H z)^[4] s)) := by
  let r := H z s
  let t := H z r
  let u := H z t
  let w := H y (H z u)
  have e2 : 1 ≤ ρ z := (show 1 ≤ ρ (chain 2) by rw [chainO]; norm_cast).trans cp.le
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^(2^s) ≤ r := dbl cp s hs
    have := Nat.lt_two_pow_self (n:=2^s)
    nlinarith
  have rt : 2*r ≤ t := double e2 (by omega)
  have tu : 2*t ≤ u := double e2 (by omega)
  have uw : 2*u ≤ w := (double e2 (by omega : 1 ≤ u)).trans (Nat.le_of_succ_le (hbig _ _ (by have := hbig z u (by omega); omega)))
  have da : depth a ≤ s := by rw [split_depth] at hd; omega
  have tc := tailCharge (start r (by omega)) (by omega) (by omega) a hh (by omega)
  have ju : jump a s ≤ 2^(t*(sz a+1)) := (jump_mono a (by omega : s ≤ r)).trans ((Nat.le_add_left _ (weight a)).trans tc)
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have big : 12*(t+1)^2+8*jump a s ≤ u := aux.trans (dbl cp t (by omega))
  have cap (i : ℕ) (hi : i ≤ n) : 8*depth (shift (pair a a) i) ≤ u := by
    have h := displacement a a i
    have c := jump_mono a (hi.trans hn)
    nlinarith
  have b : charge (pair a a) n ≤ weight (pair a a) * 2^(n*(w+1)) := by
    apply charge_bound ne
    intro i hi
    obtain ⟨q,e⟩ := shift_pair a a i
    have form : left (shift (pair a a) i) = pair (left (shift a i)) (right q) := by
      rw [e]; cases c : shift a i with
      | leaf => exact (shift_ne ne i c).elim
      | pair => rfl
    have c := cap i hi.le
    have j := cap (i+1) hi
    have m := depth_left_lt (shift_ne (by simp : pair a a ≠ leaf) i)
    rw [form] at m ⊢
    obtain ⟨k,g,l⟩ := upper u (by omega) _ (sub i hi) u (by omega) le_rfl (right q) (depth (shift (pair a a) (i+1))) (by omega) (by omega)
    exact l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans g))))
  have sw : weight (pair a a) ≤ 2^w := (by omega : weight (pair a a) ≤ w).trans Nat.lt_two_pow_self.le
  have jj := b.trans (Nat.mul_le_mul_right _ sw)
  rw [←pow_add,charge] at jj
  have cc := midcap (s:=w) (by omega) (show w+n*(w+1) ≤ w*(w+1) by nlinarith) ((Nat.le_add_left _ _).trans jj)
  apply lt_of_lt_of_le _ (dbl cp w (by omega))
  nlinarith

end Googology.Fusible.LogBounds
