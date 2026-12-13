import GoogologyProofs.Z2.SeedHeight

namespace Googology.Z2.EpsilonOrder
open Digits Hereditary Radix
open Seeded (Base lift_strict)

variable (Q : Presentation)

/-- The square with label a bounds exactly the expressions whose labels
are strictly earlier than a. This recursion only inspects smaller addresses. -/
def Cut (a x : ℕ) : Prop :=
  if Base x then Q.earlier x.unpair.2 a
  else ∀ i, i < x → 0 < digit x i → Cut a i
termination_by x

theorem cut_base {x : ℕ} (a) (h : Base x) : Cut Q a x ↔ Q.earlier x.unpair.2 a := by
  rw [Cut,ite_eq_left h]

theorem cut_digit {x : ℕ} (a) (h : ¬Base x) :
    Cut Q a x ↔ ∀ i, 0 < digit x i → Cut Q a i := by
  rw [Cut,ite_eq_right h]
  exact ⟨fun g i p => g i (by by_contra l;rw [outside le_rfl l] at p;omega) p,
    fun g i _ => g i⟩

theorem mono {a b} (h : Q.earlier a b) (x) : Cut Q a x → Cut Q b x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [Cut,Cut]
    split
    · exact fun g => Q.trans g h
    · exact fun g i l p => ih i l (g i l p)

def BeforeAll (x y : ℕ) := ∀ a, Cut Q a y → Cut Q a x

theorem comparable (x y) : BeforeAll Q x y ∨ BeforeAll Q y x := by
  by_cases h : BeforeAll Q x y
  · exact .inl h
  unfold BeforeAll at h
  push Not at h
  obtain ⟨a,u,v⟩ := h
  right
  intro b t
  rcases Q.linear a b with l|rfl|l
  · exact mono Q l y u
  · exact u
  · exact (v (mono Q l x t)).elim

def Start (x y : ℕ) := BeforeAll Q x y ∧ (BeforeAll Q y x → x < y)

theorem start_strict : Strict (Start Q) := by
  have tr {x y z} (a : BeforeAll Q x y) (b : BeforeAll Q y z) : BeforeAll Q x z :=
    fun i e => a i (b i e)
  constructor
  · intro x y
    by_cases a : BeforeAll Q x y
    · by_cases b : BeforeAll Q y x
      · rcases lt_trichotomy x y with l|l|l
        · exact .inl ⟨a,fun _ => l⟩
        · exact .inr (.inl l)
        · exact .inr (.inr ⟨b,fun _ => l⟩)
      · exact .inl ⟨a,fun h => (b h).elim⟩
    · exact .inr (.inr ⟨(comparable Q x y).resolve_left a,fun h => (a h).elim⟩)
  · rintro x y z ⟨a,b⟩ ⟨c,d⟩
    exact ⟨tr a c,fun h => (b (tr c h)).trans (d (tr h a))⟩
  · exact fun x h => Nat.lt_irrefl x (h.2 (fun _ g => g))

def Step (r : ℕ → ℕ → Prop) (x y : ℕ) :=
  if Base y then Cut Q y.unpair.2 x
  else if Base x then ¬Cut Q x.unpair.2 y else Lift r x y

def Respects (r : ℕ → ℕ → Prop) := ∀ {x y}, r x y → BeforeAll Q x y

theorem lift_respects {r} (h : Strict r) (k : Respects Q r) {x y}
    (a : ¬Base x) (b : ¬Base y) (l : Lift r x y) : BeforeAll Q x y := by
  intro i u
  rw [cut_digit Q _ b] at u
  rw [cut_digit Q _ a]
  intro j p
  rcases l with ⟨d,g,e⟩ | ⟨e,_⟩
  · have z := u d (Nat.zero_lt_of_lt g)
    rcases h.linear j d with t|rfl|t
    · exact k t i z
    · exact z
    · exact u j (by rwa [← e j t])
  · exact u j (by rwa [← e])

theorem respects {r} (h : Strict r) (k : Respects Q r) : Respects Q (Step Q r) := by
  intro x y e
  unfold Step at e
  split at e
  next b => exact fun i u => mono Q ((cut_base Q i b).mp u) x e
  next b =>
    split at e
    next a =>
      intro i u
      apply (cut_base Q i a).mpr
      rcases Q.linear x.unpair.2 i with l|l|l
      · exact l
      · exact (e (l.symm ▸ u)).elim
      · exact (e (mono Q l y u)).elim
    next a => exact lift_respects Q h k a b e

theorem step_strict {r} (h : Strict r) (k : Respects Q r) : Strict (Step Q r) := by
  have t := lift_strict h
  have keep : Respects Q (Step Q r) := respects Q h k
  constructor
  · intro x y
    by_cases a : Base x <;> by_cases b : Base y
    · simp only [Step,ite_eq_left a,ite_eq_left b,cut_base Q _ a,cut_base Q _ b]
      exact (Q.linear _ _).imp_right (Or.imp_left fun e =>
        Nat.pairEquiv.symm.injective (Prod.ext (a.trans b.symm) e))
    · simp [Step,a,b];tauto
    · simp [Step,a,b];tauto
    · simp only [Step,ite_eq_right a,ite_eq_right b];exact t.linear _ _
  · intro x y z l u
    by_cases c : Base z
    · rw [Step,ite_eq_left c] at u ⊢
      exact keep l _ u
    rw [Step,ite_eq_right c]
    by_cases a : Base x
    · rw [ite_eq_left a]
      intro g
      have e := keep l _ (keep u _ g)
      exact Q.wf.irrefl.irrefl _ ((cut_base Q _ a).mp e)
    rw [ite_eq_right a]
    by_cases b : Base y
    · rw [Step,ite_eq_left b] at l
      rw [Step,ite_eq_right c,ite_eq_left b] at u
      rcases t.linear x z with g|rfl|g
      · exact g
      · exact (u l).elim
      · exact (u (lift_respects Q h k c a g _ l)).elim
    · rw [Step,ite_eq_right b,ite_eq_right a] at l
      rw [Step,ite_eq_right c,ite_eq_right b] at u
      exact t.trans l u
  · intro x
    by_cases a : Base x
    · rw [Step,ite_eq_left a,cut_base Q _ a]
      exact Q.wf.irrefl.irrefl _
    · rw [Step,ite_eq_right a,ite_eq_right a];exact t.irrefl _

def stage : ℕ → ℕ → ℕ → Prop
  | 0 => Start Q
  | n+1 => Step Q (stage n)

theorem stage_laws (n) : Strict (stage Q n) ∧ Respects Q (stage Q n) := by
  induction n with
  | zero => exact ⟨start_strict Q,fun h => h.1⟩
  | succ _ ih => exact ⟨step_strict Q ih.1 ih.2,respects Q ih.1 ih.2⟩

theorem stage_strict (n) : Strict (stage Q n) := (stage_laws Q n).1

theorem locality {r s : ℕ → ℕ → Prop} {n x y} (b : x ≤ n) (c : y ≤ n)
    (e : ∀ i j, i < n → j < n → (r i j ↔ s i j)) : Step Q r x y ↔ Step Q s x y := by
  simp only [Step,local_eq b c e]

theorem stable (n : ℕ) {m k : ℕ} (a : n ≤ m) (b : n ≤ k) {x y : ℕ}
    (hx : x < n) (hy : y < n) : stage Q m x y ↔ stage Q k x y := by
  induction n generalizing m k x y with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [stage,stage]
        exact locality Q (n := n) (by omega) (by omega)
          (fun _ _ h l => ih (by omega) (by omega) h l)

def Earlier (x y : ℕ) := stage Q (x+y+1) x y

theorem agrees {n x y : ℕ} (hx : x < n) (hy : y < n) :
    Earlier Q x y ↔ stage Q n x y :=
  stable Q (max x y + 1) (by omega) (by omega) (by omega) (by omega)

theorem unfold_order (x y : ℕ) : Earlier Q x y ↔ Step Q (Earlier Q) x y := by
  rw [Earlier,stage]
  exact locality Q (n := x+y) (by omega) (by omega) (fun _ _ h k => (agrees Q h k).symm)

theorem strict : Strict (Earlier Q) where
  linear x y := by
    let n := x+y+1
    have a : x < n := by omega
    have b : y < n := by omega
    rw [agrees Q a b,agrees Q b a]
    exact (stage_strict Q n).linear x y
  trans := by
    intro x y z a b
    let n := x+y+z+1
    have l : x < n := by omega
    have m : y < n := by omega
    have r : z < n := by omega
    exact (agrees Q l r).mpr ((stage_strict Q n).trans ((agrees Q l m).mp a) ((agrees Q m r).mp b))
  irrefl x := (stage_strict Q (x+x+1)).irrefl x

def mark (a : ℕ) := Nat.pair 0 a

theorem base_mark (a) : Base (mark a) := by simp [Base,mark]

theorem to_mark (a x) : Earlier Q x (mark a) ↔ Cut Q a x := by
  rw [unfold_order,Step,ite_eq_left (base_mark a),mark,Nat.unpair_pair]

theorem on_marks (a b) : Earlier Q (mark a) (mark b) ↔ Q.earlier a b := by
  rw [to_mark,cut_base Q _ (base_mark a),mark,Nat.unpair_pair]

end Googology.Z2.EpsilonOrder
