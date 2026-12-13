import GoogologyProofs.Y.One.Scope

noncomputable section
namespace Googology.Y.One.Scope
open Nest Prime Graft Tower Batch

variable {w v : Word} {x : State} {n : ℕ}

/-- Only preservation is needed here. Numeric ranks are extracted at the native base. -/
def Preserve (n : ℕ) (v : Word) : Prop :=
  ∀ w, Rooted w 1 → Stable n w → Stable n (w ++ v)

/-- Only these two rules of the prefix predicate are used by the action base. -/
structure Closure (S : Word → Prop) : Prop where
  lim : ∀ {w} {g : ℕ → Word}, Rooted w 1 →
    (∀ s p, Sequence.Legal (p ++ up (s+1) w) → ∀ d,
      instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (g d))) →
    (∀ d, S (g d)) → S w
  two : ∀ {w}, Rooted w 1 → S w → S (w ++ [2])

def Admits (S : Word → Prop) (v : Word) := ∀ w, Rooted w 1 → S w → S (w ++ v)

variable {S : Word → Prop}

theorem tail_of (cl : Closure S) (r : Rooted w 1) (f : S w)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    S (w ++ (word x).tail) := by
  have wf := (acc_iff x).mpr a
  induction wf with
  | intro x _ ih =>
    let j := gap x
    have len : (word x).length = j+1 := Graft.size x
    by_cases z : j = 0
    · rw [List.eq_nil_of_length_eq_zero (show (word x).tail.length = 0 by
        rw [List.length_tail,len,z]),List.append_nil]
      exact f
    have pos := Nat.pos_of_ne_zero z
    have last : 1 < (src x).value j := x.property.2 j pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self j) len.symm)
    by_cases b : (src x).value j = 2
    · obtain ⟨u,s,_⟩ := chopped len pos
      have e : (word x).tail = (word u).tail ++ [2] := by
        have hi : j < (word x).length := by omega
        have f : (word x)[j] = 2 := by
          simp only [src,Panel.src,initial,List.getElem?_eq_getElem hi,Option.getD_some] at b
          exact b
        rw [end_two s len pos b]
        apply List.ext_getElem
        · simp [len];omega
        intro i l _
        rw [List.getElem_tail]
        rw [List.length_tail,len] at l
        by_cases b : i+1 < j
        · rw [List.getElem_append_left (by simp [len];omega),List.getElem_tail,List.getElem_dropLast]
        · rw [List.getElem_append_right (by simp [len];omega)]
          have e : i+1 = j := by omega
          simp [e,f]
      rw [e,← List.append_assoc]
      exact cl.two (extend_tail r u) (ih u s (lt_trans (One.sound s) l) (a.inv s))
    have big : 2 < (src x).value j := by omega
    choose y run using big_step len big
    refine cl.lim (extend_tail r x) (g := fun d => w ++ (word (y d)).tail) ?_ ?_
    · intro t p hw d
      rw [pack_tail] at hw ⊢
      have a' : Rooted (up (t+1) w) (t+2) := by
        rw [show t+2 = 1+(t+1) by omega];exact root_up r _
      have h := Tower.commute (x := x) ⟨t,p,_,a'⟩ hw l len big d
      rw [show instruction (word x) d = some (word (y d)) from (run d).2] at h
      rw [pack_tail];exact h
    · intro d
      have s : Prime.machine.Step (y d) x := ⟨d,run d⟩
      exact ih _ s (lt_trans (One.sound s) l) (a.inv s)

theorem pair_of (cl : Closure S) : Admits S [2,5] := by
  intro w r f
  have u : Rooted (w ++ [2,5]) 1 := by
    apply extend r
    intro i h
    change i < 2 at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  refine cl.lim u (g := fun d => w ++ (word (peak d)).tail) ?_ ?_
  · intro s p hw d
    have g : up (s+1) (w ++ [2,5]) = up (s+1) w ++ [s+3,s+6] := by
      simp [up];omega
    rw [g] at hw ⊢
    rw [pack_tail]
    exact double_step (k := s) (by rw [show s+2 = 1+(s+1) by omega];exact root_up r _) p hw d
  · exact fun d => tail_of cl r f (Return.below d) (First.power_acc (d+1))

def generalTest (cl : Closure S) : Base where
  act v _ := Admits S v
  lim := by
    intro v j r _ _ f b run sub w a h
    refine cl.lim (extend a (all_gt r)) (g := fun d => w ++ f d) ?_
      (fun d => sub d _ a h)
    intro s p hw d
    have ctx : Context (0+(s+1)) (p ++ up (s+1) w) := by
      rw [Nat.zero_add]
      exact ⟨p,_,rfl,by rw [show s+2 = 1+(s+1) by omega];exact root_up a _⟩
    simp only [up,List.map_append,← List.append_assoc] at hw ⊢
    exact run _ _ ctx hw d
  finite := by
    intro v α f _ r d w a h
    induction d with
    | zero => exact f w a h
    | succ d ih =>
      rw [copies_succ,← List.append_assoc]
      exact f _ (extend_copies a r d) ih
  pair := pair_of cl

theorem closure (n) : Closure (Stable n) :=
  ⟨fun r g h => stable_limit r g h,fun r h => repeat_two r h⟩

theorem tail (r : Rooted w 1) (f : Stable n w)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Stable n (w ++ (word x).tail) := tail_of (closure n) r f l a

theorem pair (n) : Preserve n [2,5] := pair_of (closure n)

def test (n : ℕ) : Base := generalTest (closure n)

theorem preserve (c : Ranked v) (n : ℕ) : Preserve n (Ribbon.block 0 v) :=
  (c.choose_spec (test n)).2 0

end Googology.Y.One.Scope
