import GoogologyProofs.Y.One.SpineTransferSuffix

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a n : ℕ}

theorem first_lower {w : Word} (small : v ≤ s) (vs : w <+: v) (ss : w <+: s)
    (sub : ¬v <+: s) :
    ∃ z : Word, ∃ b c : ℕ, ∃ t : Word, v = z ++ b :: t ∧ z ++ [c] <+: s ∧
      b < c ∧ w.length ≤ z.length := by
  have diff {x y : Word} (le : x ≤ y) (no : ¬x <+: y) :
      ∃ z : Word, ∃ b c : ℕ, ∃ t : Word, x = z ++ b :: t ∧ z ++ [c] <+: y ∧ b < c := by
    induction x generalizing y with
    | nil => exact (no List.nil_prefix).elim
    | cons b x ih =>
      have lt := le.lt_of_ne (by rintro rfl;exact no (List.prefix_refl _))
      cases y with
      | nil => cases lt
      | cons c y =>
        cases lt with
        | rel l => exact ⟨[],b,c,x,rfl,⟨y,rfl⟩,l⟩
        | cons l =>
          obtain ⟨z,d,e,t,eq,f,r⟩ := ih (y := y) (le_of_lt l) (fun ⟨w,ew⟩ => no ⟨w,by simp [ew]⟩)
          obtain ⟨w,ew⟩ := f
          exact ⟨b :: z,d,e,t,by simp [eq],⟨w,by simp [← ew]⟩,r⟩
  obtain ⟨z,b,c,t,rfl,⟨rest,eq⟩,lt⟩ := diff small sub
  have span : w.length ≤ z.length := by
    by_contra! lt'
    have l := shorter_prefix (show z ++ [b] <+: z ++ b :: t from ⟨t,by simp⟩) vs
      (by simp;omega)
    have r := shorter_prefix (show z ++ [c] <+: s from ⟨_,eq⟩) ss (by simp;omega)
    have e := (shorter_prefix l r (by simp)).eq_of_length (by simp)
    exact lt.ne (List.singleton_inj.mp (List.append_cancel_left e))
  exact ⟨z,b,c,t,rfl,⟨rest,eq⟩,lt,span⟩

/-- The common prefix costs no part of the read window. Only the
suffix strictly after the first decrease counts against the bound. -/
theorem Runway.common {w : Word} (h : Runway p u a n) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s)
    (high : ∀ y ∈ v, a < y) (vs : w <+: v) (ss : w <+: s)
    (lim : v.length ≤ w.length+1+n)
    (long : Standard (p ++ u ++ a :: v)) : Standard (p ++ a :: v) := by
  by_cases sub : v <+: s
  · obtain ⟨t,rfl⟩ := sub
    exact prefix_standard left ⟨t,by simp⟩
  obtain ⟨z,b,c,t,rfl,⟨rest,eq⟩,lt,span⟩ := first_lower small vs ss sub
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have down {q : Word} (g : Standard (q ++ a :: s)) :
      Standard (q ++ (a :: z) ++ [b+1]) := by
    have pre : q ++ (a :: z) ++ [c] <+: q ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact Fan.lower_to (prefix_standard g pre) (Nat.succ_pos _) lt
  rw [List.length_append,List.length_cons] at lim
  exact h.below (down left) (down right) high.2.1 high.1 high.2.2 (by omega) long

theorem Runway.cone (h : Runway p u a n) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s)
    (high : ∀ y ∈ v, a < y) (lim : v.length ≤ n+1)
    (long : Standard (p ++ u ++ a :: v)) : Standard (p ++ a :: v) :=
  h.common left right small high (w := []) List.nil_prefix List.nil_prefix
    (by simp;omega) long

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {k l : ℕ}

def AtContext (x : ℕ → Word) (time : ℕ → ℕ) (tail : ℕ → Word) (a k : ℕ) (p : Word) :=
  x (time k) = p ++ (a :: tail k) ++ [a+1]

theorem TailChain.context (chain : TailChain x a time tail) (k : ℕ) :
    ∃ p, AtContext x time tail a k p := by
  obtain ⟨p,e,_⟩ := chain.visits k
  exact ⟨p,e⟩

theorem AtContext.unique {q : Word} (h : AtContext x time tail a k p)
    (g : AtContext x time tail a k q) : p = q :=
  List.append_cancel_right (List.append_cancel_right (h.symm.trans g))

theorem TailChain.high (chain : TailChain x a time tail) (k : ℕ) :
    ∀ y ∈ tail k, a < y := by
  obtain ⟨_,_,h⟩ := chain.visits k
  exact h

/-- The marker at the next visit follows exactly the completed copies
of the old block. No restriction is put on the intervening searches. -/
theorem TailChain.blocks (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (old : AtContext x time tail a k p)
    (new : AtContext x time tail a (k+1) v) :
    ∃ d, v = p ++ Prime.copies (a :: tail k) d := by
  let m := time k
  let l := time (k+1)
  have lt : m < l := chain.rises (Nat.lt_succ_self k)
  have low : tip (x l) = a+1 := (chain.visits (k+1)).tip_eq
  have large : a < tip (x (m+1)) := by
    rcases (show m+1 ≤ l from lt).eq_or_lt with e|g
    · rw [e,low];omega
    exact lt_trans (Nat.lt_succ_self a) (chain.between k _ (Nat.lt_succ_self m) g)
  obtain ⟨d,u,eq,hi,_⟩ := t.copy_bound seed pos old (chain.high k) large
  obtain ⟨w,ew,hw,_⟩ := t.interval_tail seed eq lt (chain.between k)
  have visit : AtFloor (x l) a (u ++ w) :=
    ⟨_,by rw [← ew,← low];exact word_tip (t.node seed l),List.forall_mem_append.mpr ⟨hi,hw⟩⟩
  have same := visit.unique (chain.visits (k+1))
  rw [same] at ew
  exact ⟨d,new.unique (by unfold AtContext;rw [← ew,← low];exact word_tip (t.node seed l))⟩

end Googology.Y.One.Spine
