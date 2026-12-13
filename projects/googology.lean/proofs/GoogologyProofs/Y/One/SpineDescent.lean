import GoogologyProofs.Y.One.SpinePlain

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal
open Prime (copies)

def Bounded (k : ℕ) (w : Word) := ∀ x ∈ w, x < k

variable {k : ℕ} {w v u : Word}

theorem Bounded.prefix (b : Bounded k w) (p : v <+: w) : Bounded k v :=
  fun x h => b x (p.mem h)

theorem Bounded.copies (b : Bounded k w) (d : ℕ) : Bounded k (Prime.copies w d) := by
  induction d with
  | zero => exact b
  | succ d ih =>
    rw [Prime.copies]
    exact fun x h => (List.mem_append.mp h).elim (b _) (ih _)

theorem score_prefix (b : Bounded k w) (p : v <+: w) : score k 0 v ≤ score k 0 w := by
  obtain ⟨t,rfl⟩ := p
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t x ih =>
    rw [← List.append_assoc] at b ⊢
    have lt := b x (by simp)
    exact (ih (b.prefix ⟨_,rfl⟩)).trans
      (score_append _ (Nat.zero_le _) (by simpa using lt : x < 0+k)).le

theorem Plain.original_step (p : Plain w) (b : Bounded k w) {d}
    (e : instruction w d = some u) : Bounded k u ∧ score k 0 u < score k 0 w := by
  obtain ⟨q,a,t,pos,high,rfl⟩ := p
  rw [plain_output pos high] at e
  obtain rfl := Option.some.inj e.symm
  have cut : Bounded k (q ++ (a :: t)) := b.prefix ⟨_,rfl⟩
  have block : Bounded k (a :: t) := fun x h => cut x (List.mem_append_right _ h)
  have last := b (a+1) (by simp)
  exact ⟨fun x h => (List.mem_append.mp h).elim
    (fun g => cut _ (List.mem_append_left _ g)) (block.copies d _),
    score_copy _ (Nat.zero_le _) (Nat.lt_succ_self _) (by omega) high _⟩

theorem Plain.decreases (g : Node w) (p : Plain w) (b : Bounded k w) (e : machine.Step v w) :
    Bounded k v ∧ score k 0 v < score k 0 w := by
  obtain ⟨⟨n,a⟩,_,_,le,rfl⟩ := e
  change a ≤ digit w n at le
  obtain ⟨z,r,h,_⟩ := observed g.std g.active (n+1)
  obtain ⟨bd,lt⟩ := p.original_step b r.2
  have sub := (score_prefix bd h).trans_lt lt
  have low := bd.prefix h
  rw [next g.std g.active] at sub low
  have l := low (digit w n) (by simp)
  rcases le.eq_or_lt with rfl|sm
  · exact ⟨low,sub⟩
  refine ⟨?_,(score_lower _ (Nat.zero_le _) sm (by omega)).trans sub⟩
  intro x hx
  rcases List.mem_append.mp hx with first|last
  · exact low x (List.mem_append_left _ first)
  · rw [List.mem_singleton.mp last];exact sm.trans l

/-- The bound is selected once at the beginning of the proposed tail.
It is preserved even when arbitrarily many copies are requested. -/
theorem Trace.nonplain {x i b n} (t : Trace x i b) (z : x 0 = [1,n+3]) (m : ℕ) :
    ∃ j ≥ m, ¬Plain (x j) := by
  by_contra! h
  have bound (v : Word) : ∃ k, Bounded k v := by
    induction v with
    | nil => exact ⟨0,by simp [Bounded]⟩
    | cons a v ih =>
      obtain ⟨k,bv⟩ := ih
      refine ⟨max k (a+1),fun u e => ?_⟩
      rcases List.mem_cons.mp e with rfl|mem
      · omega
      · exact (bv u mem).trans_le (le_max_left _ _)
  obtain ⟨k,start⟩ := bound (x m)
  have bd (j : ℕ) : Bounded k (x (m+j)) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      exact ((h _ (by omega : m ≤ m+j)).decreases (t.node z _) ih (t.step _)).1
  have dec (j : ℕ) : score k 0 (x (m+(j+1))) < score k 0 (x (m+j)) :=
    ((h _ (by omega : m ≤ m+j)).decreases (t.node z _) (bd j) (t.step _)).2
  let f := fun j => score k 0 (x (m+j))
  have imposs (r : O) : ∀ j, f j = r → False := by
    induction r using (wellFounded_lt (α := O)).induction with
    | h r ih =>
      rintro j rfl
      exact ih (f (j+1)) (dec j) (j+1) rfl
  exact imposs _ 0 rfl

end Googology.Y.One.Spine
