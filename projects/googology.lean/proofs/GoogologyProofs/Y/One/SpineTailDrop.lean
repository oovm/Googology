import GoogologyProofs.Y.One.SpineDepthTest

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a n m l : ℕ} {p s v : Word}

/-- At a floor visit, keep the word after its last settled occurrence. -/
def AtFloor (w : Word) (a : ℕ) (s : Word) : Prop :=
  ∃ p : Word, w = p ++ (a :: s) ++ [a+1] ∧ ∀ y ∈ s, a < y

theorem tail_cancel (p : Word) {u v : Word} (h : p ++ u ≤ p ++ v) : u ≤ v := by
  exact le_of_not_gt fun lt => h.not_gt (List.Lex.append_left (· < ·) lt p)

theorem tail_strict (p : Word) {u v : Word} (h : p ++ u < p ++ v) : u < v := by
  exact lt_of_le_of_ne (tail_cancel p h.le) (fun e => h.ne (by rw [e]))

theorem Trace.lt_later (t : Trace x i r) (z : x 0 = [1,n+3]) (lt : m < l) :
    x l < x m :=
  (strictAnti_nat_of_succ_lt (f := x) (fun k => (t.node z k).smaller (t.step k))) lt

theorem Trace.prefix_strict (t : Trace x i r) (z : x 0 = [1,n+3]) (le : m ≤ l) :
    (x l).dropLast < x m := by
  have strict : (x l).dropLast < x l := by
    apply lt_of_le_of_ne (prefix_le (List.dropLast_prefix _))
    intro eq
    have := congrArg List.length eq
    rw [List.length_dropLast] at this
    have := List.length_pos_iff.mpr (t.node z l).single.1
    omega
  rcases le.eq_or_lt with rfl|lt
  · exact strict
  · exact strict.trans (t.lt_later z lt)

/-- The upper bound persists through every intervening root change.
After the first step even a later tip increase cannot undo it. -/
theorem Trace.copy_bound (t : Trace x i r) (z : x 0 = [1,n+3]) (pos : 0 < a)
    (start : x m = p ++ (a :: s) ++ [a+1]) (high : ∀ y ∈ s, a < y)
    (big : a < tip (x (m+1))) :
    ∃ d : ℕ, ∃ u : Word, (x (m+1)).dropLast = p ++ copies (a :: s) d ++ a :: u ∧
      (∀ y ∈ u, a < y) ∧ ∀ l > m, ∀ v : Word,
      (x l).dropLast = p ++ copies (a :: s) d ++ a :: v → v < s := by
  have g := t.node z m
  have run : machine.exec (x m) (i m,r m) (x (m+1)) := t m
  rw [start] at g run
  rw [(t m).2.2.2,tip_end] at big
  obtain ⟨d,u,eq,hi,_,le⟩ := Plain.fragment pos high g run big
  refine ⟨d,u,?_,hi,fun l ml v form => ?_⟩
  · rw [eq,← List.cons_append,← List.append_assoc,List.dropLast_concat]
  have lt := t.prefix_strict z (show m+1 ≤ l from ml)
  rw [form,eq] at lt
  have small := tail_strict (p ++ copies (a :: s) d) lt
  exact lt_of_lt_of_le (tail_strict [a] small) (tail_cancel [a] (tail_cancel p le))

/-- Between consecutive visits, no newly settled block contains a.
The next suffix is therefore strictly smaller than the previous one. -/
theorem Trace.next_floor (t : Trace x i r) (z : x 0 = [1,n+3]) (pos : 0 < a)
    (start : AtFloor (x m) a s) (lt : m < l) (last : tip (x l) = a+1)
    (above : ∀ k, m < k → k < l → a+1 < tip (x k)) :
    ∃ v < s, AtFloor (x l) a v := by
  obtain ⟨p,form,high⟩ := start
  have big : a < tip (x (m+1)) := by
    rcases (show m+1 ≤ l from lt).eq_or_lt with eq|h
    · rw [eq,last];omega
    · exact lt_trans (by omega) (above _ (by omega) h)
  obtain ⟨d,u,eq,hi,bound⟩ := t.copy_bound z pos form high big
  have extend : ∀ k, m+1 ≤ k → k ≤ l → ∃ v : Word,
      (x k).dropLast = p ++ copies (a :: s) d ++ a :: v ∧ ∀ y ∈ v, a < y := by
    intro k mk
    induction mk with
    | refl => exact fun _ => ⟨u,eq,hi⟩
    | @step k mk ih =>
      intro kl
      obtain ⟨v,f,hv⟩ := ih (by omega)
      obtain ⟨w,ew⟩ := t.prefix z k
      have floor := ((t.node z k).block_floor (t.step k) ew).2
      have top := above k mk (by omega)
      refine ⟨v ++ w,by rw [← ew,f,List.append_assoc,List.cons_append],?_⟩
      exact List.forall_mem_append.mpr ⟨hv,fun y hy => by have := floor y hy;omega⟩
  obtain ⟨v,e,hv⟩ := extend l lt le_rfl
  exact ⟨v,bound l lt v e,_,by rw [← e,← last];exact word_tip (t.node z l),hv⟩

end Googology.Y.One.Spine
