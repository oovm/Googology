import GoogologyProofs.Ordinal

/-! Completeness is restricted to normal forms: for example φ₀(φ₁(0))
and φ₁(0) have the same value. We first compare proper subterms, then
use soundness to rule out the wrong direction of a strict comparison. -/

namespace Googology.Veblen
open Term
open Ordinal (veblen_mem_range_opow IsPrincipal isPrincipal_add_omega0_opow)

private theorem bound {t i a : Term} (h : Normal t)
    (lt : denote (leading t) < denote (phi i a)) : denote t < denote (phi i a) := by
  induction h with
  | zero => exact lt
  | principal => exact lt
  | more _ _ _ sorted _ ih =>
    have le := sorted.elim (fun e => (congrArg denote e).le) (fun l => (sound l).le)
    obtain ⟨x, hx⟩ := veblen_mem_range_opow (denote i) (denote a)
    have hp : IsPrincipal (· + ·) (denote (phi i a)) := by
      rw [denote, ← hx]
      exact isPrincipal_add_omega0_opow x
    exact hp lt (ih (le.trans_lt lt))

private theorem positive {t : Term} (h : Normal t) (nz : t ≠ zero) : Less zero t := by
  cases h with
  | zero => exact absurd rfl nz
  | principal => exact .zero
  | more => exact .beforeSum .zero

private def Tri (a b : Term) := Less a b ∨ a = b ∨ Less b a

private theorem Tri.lt {a b} (h : Tri a b) (l : denote a < denote b) : Less a b := by
  rcases h with h | rfl | h
  · exact h
  · exact (lt_irrefl _ l).elim
  · exact (not_lt_of_ge (sound h).le l).elim

private theorem compareAux (n : Nat) {s t : Term} (hs : Normal s) (ht : Normal t)
    (small : sizeOf s + sizeOf t < n) : Tri s t := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    cases hs with
    | zero =>
      by_cases eq : t = zero
      · exact .inr (.inl eq.symm)
      · exact .inl (positive ht eq)
    | @principal i x hi hx gx =>
      cases ht with
      | zero => exact .inr (.inr .zero)
      | @principal j y hj hy gy =>
        simp only [Term.phi.sizeOf_spec] at small
        rcases ih hi hj (by omega) with h | rfl | h
        · rcases ih hx (.principal hj hy gy) (by simp; omega) with u | eq | u
          · exact .inl (.lowerIndex h u)
          · exact .inr (.inr (eq ▸ gx : Less (phi j y) (phi i x)))
          · exact .inr (.inr (.higherIndex h u))
        · rcases ih hx hy (by omega) with u | rfl | u
          · exact .inl (.sameIndex u)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.sameIndex u))
        · rcases ih (.principal hi hx gx) hy (by simp; omega) with u | eq | u
          · exact .inl (.higherIndex h u)
          · exact .inl (eq.symm ▸ gy : Less (phi i x) (phi j y))
          · exact .inr (.inr (.lowerIndex h u))
      | @more j y v head tail nz sorted =>
        have p := Normal.principal hi hx gx
        simp only [Term.sum.sizeOf_spec] at small
        rcases ih p head (by omega) with h | eq | h
        · exact .inl (.beforeSum h)
        · exact .inl (by rw [eq]; exact .properPrefix (positive tail nz))
        · have le := sorted.elim (fun e => (congrArg denote e).le) (fun l => (sound l).le)
          exact .inr (.inr (.belowPhi h ((ih tail p (by omega)).lt
            (bound tail (le.trans_lt (sound h))))))
    | @more i x u head tail nz sorted =>
      simp only [Term.sum.sizeOf_spec] at small
      cases ht with
      | zero => exact .inr (.inr (.beforeSum .zero))
      | @principal j y hj hy gy =>
        have p := Normal.principal hj hy gy
        rcases ih head p (by omega) with h | eq | h
        · have le := sorted.elim (fun e => (congrArg denote e).le) (fun l => (sound l).le)
          exact .inl (.belowPhi h ((ih tail p (by omega)).lt (bound tail (le.trans_lt (sound h)))))
        · exact .inr (.inr (by rw [← eq]; exact .properPrefix (positive tail nz)))
        · exact .inr (.inr (.beforeSum h))
      | @more j y v head' tail' nz' sorted' =>
        simp only [Term.sum.sizeOf_spec] at small
        rcases ih head head' (by omega) with h | eq | h
        · have a := Normal.more head tail nz sorted
          exact .inl (.beforeSum ((ih a head' (by simp only [Term.sum.sizeOf_spec]; omega)).lt
            (bound a (sound h))))
        · rw [eq]
          rcases ih tail tail' (by omega) with h | rfl | h
          · exact .inl (.sameHead h)
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.sameHead h))
        · have b := Normal.more head' tail' nz' sorted'
          exact .inr (.inr (.beforeSum ((ih b head (by simp only [Term.sum.sizeOf_spec]; omega)).lt
            (bound b (sound h)))))

theorem trichotomy {s t : Term} (hs : Normal s) (ht : Normal t) :
    Less s t ∨ s = t ∨ Less t s :=
  compareAux _ hs ht (Nat.lt_succ_self _)

theorem less_iff {s t : Term} (hs : Normal s) (ht : Normal t) :
    Less s t ↔ denote s < denote t :=
  ⟨sound, (compareAux _ hs ht (Nat.lt_succ_self _)).lt⟩

theorem wellOrdered : IsWellOrder {t // Normal t} (fun a b => Less a.val b.val) where
  wf := normal_wellFounded
  trichotomous a b hab hba := Subtype.ext <| (trichotomy a.property b.property).resolve_left hab
    |>.resolve_right hba

end Googology.Veblen

namespace Googology.Cantor
open Term
open scoped Ordinal

private def top : Term → Term
  | zero => zero
  | cons a _ => a

private theorem parts {a x : Term} (h : Normal (cons a x)) :
    Normal a ∧ Normal x ∧ (x = zero ∨ denote (top x) ≤ denote a) := by
  cases h with
  | single ha => exact ⟨ha, .zero, .inl rfl⟩
  | more ha hx le =>
    exact ⟨ha, hx, .inr (le.elim (fun e => (congrArg denote e).le) (fun l => (sound l).le))⟩

private theorem bound {t b : Term} (h : Normal t) (lt : denote (top t) < denote b) :
    denote t < ω ^ denote b := by
  have mono : StrictMono (fun a : Ordinal.{0} => ω ^ a) := by
    intro a c h
    simpa only [Ordinal.veblen_zero_apply] using Ordinal.veblen_right_strictMono (0 : Ordinal.{0}) h
  induction h with
  | zero => exact lt_of_le_of_lt zero_le (mono lt)
  | single => simpa only [denote, top, add_zero] using mono lt
  | more _ _ sorted _ ih =>
    have le := sorted.elim (fun e => (congrArg denote e).le) (fun l => (sound l).le)
    exact Ordinal.isPrincipal_add_omega0_opow _ (mono lt) (ih (le.trans_lt lt))

private theorem tailBound {a x b : Term} (h : Normal (cons a x)) (l : Less a b) :
    denote x < denote (cons b zero) := by
  rcases (parts h).2.2 with rfl | le
  · exact sound .zero
  · simpa only [denote, add_zero] using bound (parts h).2.1 (le.trans_lt (sound l))

private def Tri (a b : Term) := Less a b ∨ a = b ∨ Less b a

private theorem Tri.lt {a b} (h : Tri a b) (l : denote a < denote b) : Less a b := by
  rcases h with h | rfl | h
  · exact h
  · exact (lt_irrefl _ l).elim
  · exact (not_lt_of_ge (sound h).le l).elim

private theorem compareAux (n : Nat) {s t : Term} (hs : Normal s) (ht : Normal t)
    (small : sizeOf s + sizeOf t < n) : Tri s t := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    cases s <;> cases t
    · exact .inr (.inl rfl)
    · exact .inl .zero
    · exact .inr (.inr .zero)
    rename_i a x b y
    obtain ⟨ha, hx, _⟩ := parts hs
    obtain ⟨hb, hy, _⟩ := parts ht
    have pos : ∀ e : Term, 0 < sizeOf e := by intro e; cases e <;> simp
    have pa := pos a
    have pb := pos b
    simp only [Term.cons.sizeOf_spec] at small
    rcases ih ha hb (by omega) with l | rfl | l
    · exact .inl (.smallerExponent l ((ih hx (.single hb) (by simp; omega)).lt (tailBound hs l)))
    · rcases ih hx hy (by omega) with l | rfl | l
      · exact .inl (.equalExponent l)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.equalExponent l))
    · exact .inr (.inr (.smallerExponent l
        ((ih hy (.single ha) (by simp; omega)).lt (tailBound ht l))))

theorem trichotomy {s t : Term} (hs : Normal s) (ht : Normal t) :
    Less s t ∨ s = t ∨ Less t s :=
  compareAux _ hs ht (Nat.lt_succ_self _)

theorem less_iff {s t : Term} (hs : Normal s) (ht : Normal t) :
    Less s t ↔ denote s < denote t :=
  ⟨sound, (compareAux _ hs ht (Nat.lt_succ_self _)).lt⟩

theorem wellOrdered : IsWellOrder {t // Normal t} (fun a b => Less a.val b.val) where
  wf := normal_wellFounded
  trichotomous a b hab hba := Subtype.ext <| (trichotomy a.property b.property).resolve_left hab
    |>.resolve_right hba

end Googology.Cantor
