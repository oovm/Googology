import GoogologyProofs.Y.One.SpineSynchronize

namespace Googology.Y.One.Level
open Spine

def pad : ℕ → Word
  | 0 => [1]
  | n+1 => pad n ++ [n+2]

def Above (n : ℕ) (s : Word) := ∀ a ∈ s, n+1 < a

/-- The current floor is n+1. The very next number returns to the
caller. Higher numbers execute the original numeric instruction. -/
def vm (n : ℕ) : VM Word ℕ where
  exec s d t := (s = t ++ [n+2] ∧ d = 0) ∨
    (n+2 < tip s ∧ instruction (pad n ++ s) d = some (pad n ++ t))

variable {n d a : ℕ} {p s t u : Word}

theorem Above.legal (h : Above n s) : Sequence.Legal (pad n ++ s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_,.inr rfl⟩
    simp only [pad,List.singleton_append,List.forall_mem_cons]
    exact ⟨by decide,fun a m => lt_trans (by decide) (h a m)⟩
  | succ n ih =>
    rw [pad,List.append_assoc]
    exact ih (List.forall_mem_append.mpr ⟨by simp,fun a m => by have := h a m;omega⟩)

theorem unit (n : ℕ) : (initial (pad n ++ [n+2])).next.value (pad n).length = 1 := by
  have form : ∃ p : Word, pad n = p ++ [n+1] := by
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n => exact ⟨pad n,rfl⟩
  obtain ⟨p,e⟩ := form
  rw [e,List.length_append,List.length_singleton]
  let m := initial (p ++ [n+1] ++ [n+2])
  have first : m.value p.length = n+1 := by simp [m,initial,List.append_assoc]
  have last : m.value (p.length+1) = n+2 := by
    rw [show p.length+1 = (p ++ [n+1]).length by simp]
    simp [m,initial]
  have par : m.parent (p.length+1) = some p.length := by
    rw [Layer.parent,Layer.seek,show m.prior (p.length+1) = p.length from rfl,
      dite_eq_left (by omega),first,last,ite_eq_left (by omega)]
  change m.next.value _ = _
  simp [Layer.next,par,first,last]

theorem Above.join (hp : Above n p) (h : Above (n+1) s) : Above n (p ++ (n+2) :: s) :=
  List.forall_mem_append.mpr ⟨hp,List.forall_mem_cons.mpr
    ⟨by omega,fun a m => by have := h a m;omega⟩⟩

theorem unique (big : n+2 < tip s) (e : (vm n).exec s d t) (f : (vm n).exec s d u) :
    t = u := by
  rcases e with ⟨rfl,_⟩|⟨_,e⟩
  · rw [tip_end] at big;omega
  rcases f with ⟨rfl,_⟩|⟨_,f⟩
  · rw [tip_end] at big;omega
  exact List.append_cancel_left (Option.some.inj (e.symm.trans f))

theorem call (h : Above (n+1) s) (big : n+1+2 < tip s) (d : ℕ) :
    ∃ t, Above (n+1) t ∧ (vm (n+1)).exec s d t ∧
      ∀ p, Above n p → (vm n).exec (p ++ (n+2) :: s) d (p ++ (n+2) :: t) := by
  have endAt (p : Word) : tip (p ++ (n+2) :: s) = tip s := by
    cases s using List.reverseRecOn with
    | nil => simp [tip,initial] at big
    | append_singleton s a => rw [← List.cons_append,← List.append_assoc,tip_end,tip_end]
  have g := h.legal
  rw [pad,List.append_assoc,List.singleton_append] at g
  obtain ⟨t,high,e,f⟩ := Insert.synchronize_legal (by omega : 0 < n+2) h (unit n) g
    (by rw [endAt];exact big) d
  refine ⟨t,high,.inr ⟨big,by simpa only [pad,List.append_assoc,List.singleton_append] using e⟩,
    fun p hp => .inr ⟨by rw [endAt];omega,?_⟩⟩
  have ok := (hp.join h).legal
  rw [← List.append_assoc] at ok
  rw [← List.append_assoc,← List.append_assoc]
  exact f p hp ok

theorem repeat_call (p : Word) (h : Above (n+1) s) (d : ℕ) :
    (vm n).exec (p ++ (n+2) :: (s ++ [n+1+2])) d
      (p ++ Prime.copies ((n+2) :: s) d) := by
  rw [← List.cons_append,← List.append_assoc]
  refine .inr ⟨by rw [tip_end];omega,?_⟩
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
  exact plain_output (by omega : 0 < n+2) h _ d

theorem discard (h : Above n (s ++ [a])) : (vm n).Step s (s ++ [a]) := by
  have pos := h a (by simp)
  rcases (show n+2 ≤ a by omega).eq_or_lt with rfl|lt
  · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
  refine ⟨0,.inr ⟨by rw [tip_end];exact lt,?_⟩⟩
  rw [One.zero h.legal (by simp),← List.append_assoc,List.dropLast_concat]

theorem trim (h : Above n (p ++ s)) :
    Relation.ReflTransGen (vm n).Step p (p ++ s) := by
  induction s using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton s a ih =>
    rw [← List.append_assoc] at h ⊢
    exact .tail (ih fun _ m => h _ (List.mem_append_left _ m)) (discard h)

end Googology.Y.One.Level
