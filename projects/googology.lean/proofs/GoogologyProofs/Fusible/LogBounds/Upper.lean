module

public import GoogologyProofs.Fusible.LogBounds.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Batch finite successors before passing to higher ordinal segments.
The iteration counts for the first three blocks are 17, 2 and 1. -/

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

theorem single {a : Tr} {s t T : ℕ} (hs : 16 ≤ s) (hu : t ≤ T) (big : 12*(s+1)^2+8*jump a s ≤ t)
    (sub : ∀ i : ℕ, ∀ r, 16 ≤ r → r ≤ t → Fine (left (shift a i)) r T) :
    ∀ r, 16 ≤ r → r ≤ s → Fine a r T := by
  intro r hr rs v n hn hd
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
  obtain ⟨j,jh,je⟩ := sub i t (by omega) le_rfl (right u) (depth (shift (pair a v) (i+1))) (by omega) (by omega)
  have jk := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr jh
  exact je.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le jk)))

theorem batch {a : Tr} {B : O} {s T : ℕ} (ha : ρ a < ω^ω) (hb : ρ a < B + ω) (hs : 16 ≤ s)
    (wt : weight a ≤ s) (lim : (H (chain 2))^[7] (s^(4^sz a)) ≤ T)
    (tail : Below B ((H (chain 2))^[7] (s^(4^sz a))) T) :
    ∀ r, 16 ≤ r → r ≤ s → Fine a r T := by
  induction a using (measure sz).wf.induction generalizing s with
  | h a ih =>
    have p : s ≤ s^(4^sz a) := Nat.le_self_pow (by positivity) _
    have l := ib (chain 2) (by omega : 1 ≤ s^(4^sz a)) 7
    rcases le_or_gt (ρ a) B with e|e
    · exact fun r hr rs => quickOne ha (by rw [chainO]; norm_cast : 1+1 ≤ ρ (chain 2)) (by omega) lim (fun b h => tail b (h.trans_le e)) r hr (rs.trans p)
    cases a with
    | leaf => exact (not_lt_of_ge (show B ≥ ρ leaf from zero_le) e).elim
    | pair x v =>
      have hx : ρ x < ρ (tree 1) := smallterm e (by simpa [tree,rank] using hb)
      have eq : x = leaf := by
        simp [tree,rank] at hx
        cases x with
        | leaf => rfl
        | pair u w => have := (less u w).2; exact ((zero_le.trans_lt this).ne hx.symm).elim
      subst x
      have jumpL : jump (pair leaf v) s = s * weight (pair leaf v) := by
        have h (j : ℕ) : jump (pair leaf v) j = j * weight (pair leaf v) := by
          induction j with
          | zero => rw [jump_zero,zero_mul]
          | succ i prev =>
            have f (k : ℕ) : shift (pair leaf v) k = pair leaf v := by exact show right^[k] (pair leaf v) = pair leaf v from Function.iterate_fixed (show right (pair leaf v) = pair leaf v from rfl) k
            rw [jump_step (by simp),prev,f,f,left,Nat.succ_mul,weight_pair,show depth leaf = 0 by rw [depth],jump_zero,Nat.sub_zero]; omega
        exact h s
      have b : 12*(s+1)^2 + 8*jump (pair leaf v) s ≤ s^4 := by
        rw [jumpL]; nlinarith [Nat.mul_le_mul_left s wt,Nat.mul_self_le_mul_self (show 8*s ≤ s^2 by nlinarith)]
      have eqp : s^(4^sz (pair leaf v)) = (s^4)^(4^sz v) := by rw [sz,sz,zero_add,pow_succ',pow_mul]
      rw [eqp] at lim tail p l
      have g : s ≤ s^4 := Nat.le_self_pow (by decide) _
      have gg : s^4 ≤ (s^4)^(4^sz v) := Nat.le_self_pow (by positivity) _
      refine single hs (by omega) b ?_
      intro i
      have f : shift (pair leaf v) i = pair leaf v := by exact show right^[i] (pair leaf v) = pair leaf v from Function.iterate_fixed (show right (pair leaf v) = pair leaf v from rfl) i
      rw [f,left]
      have w : weight v ≤ s^4 := by
        have q := (weight_growth v).1 0 (depth (pair leaf v))
        rw [zero_add,jump_zero,zero_add] at q
        rw [weight_pair,show depth leaf = 0 by rw [depth],jump_zero,Nat.sub_zero] at wt
        have := Nat.le_mul_of_pos_left (weight v) (depth_pos (by simp : pair leaf v ≠ leaf)); omega
      exact ih v (by change sz v < sz (pair leaf v); simp [sz]) ((less leaf v).2.trans ha) ((less leaf v).2.trans hb) (by omega) w lim tail

theorem seedWt (a u : Tr) (s : ℕ) (l : ρ a < ω^ω) (h2 : 1+1 ≤ ρ u) (hs : 16 ≤ s) (d : depth a ≤ s) :
    12*(s+1)^2 + 8*weight a ≤ (H u)^[7] s := by
  let r := H u s
  let t := (H u)^[4] r
  have sr : 8*s ≤ r := by
    have g := poly hs
    have f : 2^s ≤ r := exponent h2 (by omega : 2 ≤ s)
    nlinarith
  have rt : r ≤ t := (Nat.le_add_right r 4).trans (ib u (by omega) _)
  have b : Below ω r t := finiteWork u h2 (by omega)
  have c := tailCharge b (by omega) rt a l (by omega)
  have ju : weight a ≤ 2^(t*(sz a+1)) := (Nat.le_add_right _ (jump a r)).trans c
  have aux := midcap (s:=t) (by omega) (Nat.mul_le_mul_left t (show sz a+1 ≤ t+1 by have := sd a; omega)) ju
  have p := exponent h2 (by omega : 2 ≤ t)
  have pp := hbig u t (by omega)
  have ll := (Nat.pow_le_pow_right (by decide : 0 < 2) p).trans (exponent h2 (by omega))
  apply le_trans _ (aux.trans ll)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

theorem exp2 {s : ℕ} (h : 2 ≤ s) : 2^s ≤ H (chain 2) s := exponent (by rw [chainO]; norm_cast) h

theorem padBatch {s j : ℕ} (hs : 16 ≤ s) (hj : j ≤ s) : s^(4^j) ≤ (H (chain 2))^[3] s := by
  let f := H (chain 2)
  have a : 2^s ≤ f s := exp2 (by omega)
  have b := poly hs
  have p : 16 ≤ f s := by nlinarith
  have c : 2^(f s) ≤ f (f s) := exp2 (by omega)
  have d := poly p
  have q : 2 ≤ f (f s) := by nlinarith
  have m : s + 2*j ≤ f s := by nlinarith
  have t : s*4^j ≤ f (f s) := by
    apply le_trans (Nat.mul_le_mul_right (4^j) (Nat.lt_two_pow_self (n:=s)).le)
    rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) m).trans c
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le (4^j))
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) t).trans (exp2 q)

theorem omegaBatch {B : O} {s T : ℕ} (hs : 16 ≤ s) (u : (H (chain 2))^[17] s ≤ T)
    (tail : Below B ((H (chain 2))^[17] s) T) : Below (min (ω^ω) (B + ω)) s T := by
  intro a ha r hr rs v n hn hd
  obtain ⟨l,b⟩ := lt_min_iff.mp ha
  have d : depth a ≤ s := by rw [split_depth] at hd; omega
  let f := H (chain 2)
  let t := f^[7] s
  have st : s+7 ≤ t := ib _ (by omega) 7
  have w : weight a ≤ t := by
    have a1 := seedWt a (chain 2) s l (by rw [chainO]; norm_cast) hs d
    change 12*(s+1)^2+8*weight a ≤ t at a1; omega
  have p := padBatch (by omega : 16 ≤ t) (show sz a ≤ t by have := sd a; omega)
  have pp : f^[7] (t^(4^sz a)) ≤ f^[17] s := ((finArg 2).monotone.iterate 7) p
  exact batch l b (by omega) w (pp.trans u) (tail.down pp) r hr (by omega) v n hn hd

def Block (k c : ℕ) := ∀ (B : O) (s T : ℕ), 16 ≤ s → (H (chain (k+1)))^[c] s ≤ T →
    Below B ((H (chain (k+1)))^[c] s) T → Below (min (ω^ω) (B + ω^ρ (chain k))) s T

theorem rise {k c d : ℕ} (old : Block k c)
    (fit : ∀ s j : ℕ, 16 ≤ s → 8*j ≤ s → (H (chain (k+1)))^[c*j] s ≤ (H (chain (k+2)))^[d] s) : Block (k+1) d := by
  intro B s T hs u tail w hw r hr rs v n hn hd
  obtain ⟨l,h⟩ := lt_min_iff.mp hw
  have aw : ρ w ≤ B + ω^ρ (chain k) * (sz w:O) := by
    apply scount h
    intro a _ e
    rw [chain,rank,show ρ leaf = 0 from rfl,opow_zero,←succ_eq_add_one] at e
    exact lt_succ_iff.mp e
  let F (j : ℕ) := (H (chain (k+1)))^[j] s
  have grow (j : ℕ) : s+j ≤ F j := ib _ (by omega) _
  let D : O := ω^ω
  have blocks (j i : ℕ) (ii : i+c*j ≤ c*(sz w+1)) : Below (min D (B + ω^ρ (chain k) * (j:O))) (F i) T := by
    have top : F (i+c*j) ≤ (H (chain (k+2)))^[d] s := by
      have sw := sd (pair w v)
      rw [sz] at sw
      exact (ip _ (by omega : 1 ≤ s) ii).trans (fit s (sz w+1) hs (by omega))
    induction j generalizing i with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero] at top ⊢
      exact fun b hb => tail.down top b (lt_min_iff.mp hb).2
    | succ j ij =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm] at top ii
      have z := ij (i+c) ii top
      have e : (H (chain (k+1)))^[c] (F i) = F (i+c) := by
        unfold F; rw [Nat.add_comm i c,Function.iterate_add_apply]
      have m := old (min D (B + ω^ρ (chain k) * (j:O))) (F i) T (by have := grow i; omega)
        (e.le.trans ((ip _ (by omega : 1 ≤ s) (Nat.le_add_right (i+c) (c*j))).trans (top.trans u))) (z.down e.le)
      rw [Nat.cast_succ,mul_add_one,← add_assoc]
      rcases le_total (B + ω^ρ (chain k) * (j:O)) D with q|q
      · rw [min_eq_right q] at m; exact m
      rw [min_eq_left q] at m
      rw [min_eq_left (le_self_add : D ≤ D + ω^ρ (chain k))] at m
      exact fun b hb => m b (lt_min_iff.mp hb).1
  have sw := sd (pair w v)
  rw [sz] at sw
  have use := blocks (sz w+1) 0 (by omega)
  have big := add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega : sz w < sz w+1)) (opow_pos (ρ (chain k)) omega0_pos)) B
  exact use w (lt_min_iff.mpr ⟨l,aw.trans_lt big⟩) r hr rs v n hn hd

theorem bTwo (one : Block 1 17) : Block 2 2 := by
  refine rise one ?_
  intro s j hs hj
  let t := H (chain 3) s
  have e : 3*s ≤ t := by
    have h : 2^s ≤ t := exponent (by rw [chainO]; norm_cast) (by omega)
    have := poly hs; nlinarith
  have eq : (H (chain 3))^[2] s = (H (chain 2))^[t+s] s := by
    change H (chain 3) t = _
    rw [hnxt 2,Function.iterate_add_apply]
    exact congrArg ((H (chain 2))^[t]) (hnxt 2 s)
  rw [eq]; exact ip _ (by omega) (by omega)

theorem bAny {k c : ℕ} (old : Block k c) (small : c ≤ 8) : Block (k+1) 1 := by
  refine rise old ?_
  intro s j hs hj
  rw [Function.iterate_one,hnxt (k+1)]
  exact ip _ (by omega) ((Nat.mul_le_mul_right j small).trans hj)

theorem bMany (one : Block 1 17) (k : ℕ) (h : 3 ≤ k) : Block k 1 := by
  induction k,h using Nat.le_induction with
  | base => exact bAny (bTwo one) (by decide)
  | succ i _ ih => exact bAny ih (by decide)

theorem sharp {k : ℕ} (hk : 3 ≤ k) (s : ℕ) (hs : 16 ≤ s) : Below (ω^ρ (chain k)) s (H (chain (k+1)) s) := by
  have one : Block 1 17 := by
    intro B r T hr u t
    rw [chainO,Nat.cast_one,opow_one]
    exact omegaBatch hr u t
  have h := bMany one k hk 0 s (H (chain (k+1)) s) hs (by rw [Function.iterate_one]) (fun a ha => (not_lt_of_ge zero_le ha).elim)
  have p : ω^ρ (chain k) ≤ ω^ω := opow_le_opow_right (by simp) (by rw [chainO]; exact (natCast_lt_omega0 _).le)
  rwa [zero_add,min_eq_right p] at h

theorem upperInt {s v : ℕ} (m : depth (tree 5) ≤ s) (en : H (chain 4) (H (chain (s+2)) ((H (chain 4))^[4] s)) ≤ v) : depth (tree 7)+16 < V v := by
  let d := depth (tree 5)
  change d ≤ s at m
  have l : 1541023937 ≤ d := by unfold d; rw [exponent_step (n:=3) exponent_three]; omega
  rw [exponent_step (n:=5) rfl,exponent_step (n:=4) (d:=d) rfl]
  have low : d+1+jump (tree 4) d +16 < H (chain 4) (H (chain (s+2)) ((H (chain 4))^[4] s)) := by
    let y := chain (s+2)
    have lim : ω^ρ (chain (s+1)) < ω^ω := (opow_lt_opow_iff_right one_lt_omega0).mpr (by rw [chainO]; exact natCast_lt_omega0 _)
    have z : ρ (tree 3) < ω^(ω^ρ (chain 2) : O) := by
      rw [r3t,opow_lt_opow_iff_right one_lt_omega0,chainO]; simpa using ((opow_lt_opow_iff_right (a:=(ω:O)) one_lt_omega0).mpr (show (1:O) < ↑(2:ℕ) by norm_cast))
    have cp : ρ (chain 2) < ρ (chain 4) := by rw [chainO,chainO]; norm_cast
    have sg : ρ (chain 2)+ρ (chain 2) ≤ ρ (chain 4) := by rw [chainO,chainO]; norm_cast
    have h0 : ω^ρ (chain 2) ≤ ω^ω := opow_le_opow_right (by simp) (by rw [chainO]; exact (natCast_lt_omega0 _).le)
    refine finishC (n:=d) (y:=y) (tree_ne 2) (by omega) (by omega) (by change depth (tree 4) ≤ s; rw [exponent_three]; omega) ((wtD 3).trans (by change d ≤ s; omega)) cp z (rapid (by simp [chain]) h0 sg) (edgeC lim (by rw [chainO,chainO]; norm_cast) (sharp (by omega : 3 ≤ s+1))) ?_ rfl
    intro i hi
    rw [o3,rW,chainO,←succ_eq_add_one,lt_succ_iff]
    exact opow_le_opow_right (by simp) (Nat.cast_le.mpr (by omega : i+2 ≤ s+1))
  have lo2 := low.trans_le en
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ v by omega)
  have g := le_trans (Nat.le_add_right d 1) (Nat.le_add_right _ (jump (tree 4) d))
  obtain ⟨y,h,e⟩ := extra b (by omega)
  have lt : ρ (Z b) < ω^ω := by
    rw [rz]; exact isPrincipal_add_omega0_opow _ (by rw [rW,opow_lt_opow_iff_right one_lt_omega0]; exact natCast_lt_omega0 _) (one_lt_omega0.trans_le (left_le_opow _ omega0_pos))
  have ll : ω < ρ (W (b+1)) := by
    rw [rW]; simpa using ((opow_lt_opow_iff_right (a:=(ω:O)) one_lt_omega0).mpr (show (1:O) < ↑(b+1:ℕ) by exact_mod_cast (by omega : 1 < b+1)))
  have f : ρ (pair leaf oa) + ρ (Z b) ≤ ρ y := by
    apply le_trans _ h
    have z : ρ (pair leaf oa) < ρ (W (b+1)) := by
      rw [rank,ra,show ρ leaf = 0 from rfl,opow_zero,rW]
      rw [rW] at ll
      exact isPrincipal_add_omega0_opow _ ll (one_lt_omega0.trans ll)
    rw [rz,←add_assoc,rW]; rw [rW] at z; rw [add_omega0_opow z]
  have lim : ω^ρ (Z b) ≤ ω^(ω^ω:O) := opow_le_opow_right (by simp) lt.le
  have z : ρ (tree 4) < ω^(ω^ρ (Z b) : O) := by
    rw [r4t,opow_lt_opow_iff_right one_lt_omega0,opow_lt_opow_iff_right one_lt_omega0,rz]; exact ll.trans_le le_self_add
  have cp : ρ (chain 2) < ρ y := by rw [chainO]; exact (natCast_lt_omega0 _).trans (ll.trans_le (le_self_add.trans h))
  rw [hb,e]
  refine finishB (n:=d+1+jump (tree 4) d) (by omega) (tree_ne 3) (by omega) (by omega) (by change depth (tree 5) ≤ b+2; omega) ((wtD 4).trans (by rw [exponent_step (n:=4) (d:=d) rfl]; omega)) cp z (fun r hr => by
    apply Below.down (collect highSpeed (by decide) _ lim f (by have := hbig y r (by omega); omega : 16 ≤ H y r))
    exact Nat.le_of_succ_le (hbig _ _ (by omega))) ?_ rfl
  intro i hi
  rw [o4,rB,opow_lt_opow_iff_right one_lt_omega0,rz,rW]
  exact (opow_le_opow_right (by simp) (Nat.cast_le.mpr (by omega : i+2 ≤ b+1))).trans_lt (lt_add_one _)

end Googology.Fusible.LogBounds
