import GoogologyProofs.Y.One.SpineTailMaximum

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n k : ℕ} {p u v w : Word}

/-- Least standard word strictly above an arbitrary word bounded by
an accessible term. The input word itself may fail to be standard. -/
theorem Ready.least_above (h : Ready w) (lt : v < w) :
    ∃ z : Word, Ready z ∧ v < z ∧ ∀ y : Word, Standard y → y < z → y ≤ v := by
  obtain ⟨std,acc⟩ := h
  have a : Acc WordLt (⟨w,std⟩ : Term) := by rw [← paths];exact acc.transGen
  suffices ∀ b : Term, Acc WordLt b → v < b.val → Ready b.val →
      ∃ z : Word, Ready z ∧ v < z ∧ ∀ y : Word, Standard y → y < z → y ≤ v from
    this _ a lt ⟨std,acc⟩
  intro b ab
  induction ab with
  | intro b _ ih =>
    intro big live
    by_cases mid : ∃ y : Word, Standard y ∧ y < b.val ∧ v < y
    · obtain ⟨y,sy,low,hi⟩ := mid
      exact ih ⟨y,sy⟩ low hi (ready_down live sy low)
    exact ⟨_,live,big,fun y sy low => le_of_not_gt fun hi => mid ⟨y,sy,low,hi⟩⟩

theorem below_one (high : ∀ y ∈ v, 0 < y) (lt : v < w ++ [1]) : v ≤ w := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons b v =>
      have pos := high b (by simp)
      cases lt with
      | rel e => omega
      | cons e => cases e
  | cons b w ih =>
    cases v with
    | nil => exact le_of_lt List.Lex.nil
    | cons d v =>
      cases lt with
      | rel e => exact le_of_lt (List.Lex.rel e)
      | cons e =>
        have small := ih (fun _ m => high _ (List.mem_cons_of_mem _ m)) e
        rcases small.eq_or_lt with rfl|s
        · exact le_rfl
        · exact le_of_lt (List.Lex.cons s)

/-- A single accessible active source straddles the entire final
descending interval. Every read of that source lies below every member. -/
structure Ceiling (p : Word) (tail : ℕ → Word) (k : ℕ) (w : Word) : Prop where
  ready : Ready w
  active : Active w
  above : p ++ tail k < w
  least : ∀ l ≥ k, ∀ y : Word, Standard y → y < w → y ≤ p ++ tail l

theorem TailChain.ceiling (c : TailChain x a time tail) (h : Ready (p ++ tail n)) :
    ∃ k > n, ∃ w, Ceiling p tail k w := by
  obtain ⟨q,qn,g⟩ := c.gap h
  let k := q+1
  have nk : n < k := by unfold k;omega
  have lt : p ++ tail k < p ++ tail n := List.Lex.append_left (· < ·) (c.falls nk) p
  obtain ⟨w,ready,big,small⟩ := h.least_above lt
  have least (l) (kl : k ≤ l) (y : Word) (sy : Standard y) (lt : y < w) : y ≤ p ++ tail l := by
    have le : p ++ tail k < p ++ tail q :=
      List.Lex.append_left (· < ·) (c.falls (Nat.lt_succ_self q)) p
    exact g l (le_trans (Nat.le_succ _) kl) y sy ((small y sy lt).trans le.le)
  refine ⟨k,nk,w,ready,?_,big,least⟩
  have pos : ∀ y ∈ p ++ tail k, 0 < y := by
    obtain ⟨_,_,hi⟩ := c.visits k
    exact List.forall_mem_append.mpr ⟨fun y mem => (legal h.choose).1 y (List.mem_append_left _ mem),
      fun y mem => Nat.zero_lt_of_lt (hi y mem)⟩
  have std := ready.choose
  cases w using List.reverseRecOn with
  | nil => exact (big.not_ge (prefix_le List.nil_prefix)).elim
  | append_singleton w b =>
    have bp := (legal std).1 b (by simp)
    suffices 1 < b by simpa [Active,initial] using this
    by_contra! low
    have atMost := below_one pos (show p ++ tail k < w ++ [1] by rwa [show 1 = b by omega])
    have sw := prefix_standard std (show w <+: w ++ [b] from ⟨_,rfl⟩)
    have strict : w < w ++ [b] := by
      refine lt_of_le_of_ne (prefix_le ⟨_,rfl⟩) ?_
      intro eq
      have := congrArg List.length eq
      simp at this
    have endLe := least (k+1) (Nat.le_succ k) w sw strict
    exact (c.falls (Nat.lt_succ_self k)).not_ge (tail_cancel p (atMost.trans endLe))

theorem Ceiling.read_below (h : Ceiling p tail k w) (l) (kl : k ≤ l) (d : ℕ) :
    read w d ≤ p ++ tail l :=
  h.least l kl _ (standard h.ready.choose h.active d) (descends h.ready.choose h.active d)

end Googology.Y.One.Spine
