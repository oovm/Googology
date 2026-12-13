import GoogologyProofs.Y.One.SpineDoublePass

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a b j : ℕ}

/-- A continuation admitted by either side gives the same read clock
on both sides, including all restarts caused by nonmaximal choices. -/
theorem PairedRead.synchronize (h : Runway p u a b) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : w.length+j ≤ s.length) (high : ∀ y ∈ s, a < y)
    (hi : ∀ y ∈ v, a < y) (pre : w <+: s) (old : a :: w <+: u)
    (size : (s ++ v).length ≤ b + 2*(w.length+1))
    (ok : Standard (p ++ a :: (s ++ v)) ∨ Standard (p ++ u ++ a :: (s ++ v))) :
    ∃ k, 0 < k ∧ w.length+k ≤ (s ++ v).length ∧ PairedRead p u a (s ++ v) k := by
  induction v generalizing j s with
  | nil => simpa using (show ∃ k, 0 < k ∧ w.length+k ≤ s.length ∧ PairedRead p u a s k from
      ⟨j,pos,early,src⟩)
  | cons y v ih =>
    obtain ⟨z,ne,hz,g,l,e,f⟩ := src.source
    have eq : digit (p ++ a :: z) j = digit (p ++ u ++ a :: z) j := by
      by_contra diff
      have fork : Fork p u a w.length (s ++ y :: v) :=
        ⟨z,s,j,ne,hz,g,l,pos,early,⟨_,rfl⟩,by simp,e,f,diff⟩
      exact (h.double_pass (pre.trans ⟨_,rfl⟩) old
        (List.forall_mem_append.mpr ⟨high,hi⟩) fork).not_ge size
    have le : y ≤ digit (p ++ u ++ a :: z) j := by
      rcases ok with short|long
      · rw [← eq]
        apply maximal g.std g.active pos
        rw [e];exact prefix_standard short ⟨v,by simp⟩
      apply maximal l.std l.active pos
      rw [f];exact prefix_standard long ⟨v,by simp⟩
    rw [List.forall_mem_cons] at hi
    have pair : ∃ k, 0 < k ∧ w.length+k ≤ (s ++ [y]).length ∧ PairedRead p u a (s ++ [y]) k := by
      rcases le.eq_or_lt with same|lt
      · refine ⟨j+1,by omega,by simp;omega,z,ne,hz,g,l,?_,?_⟩
        · rw [next g.std g.active,e,eq,← same,List.append_assoc,List.cons_append]
        · rw [next l.std l.active,f,← same,List.append_assoc (p ++ u),List.cons_append]
      have left := contains g.std g.active (Nat.succ_pos y) (by rw [eq];exact lt)
      have right := contains l.std l.active (Nat.succ_pos y) lt
      rw [e] at left
      rw [f] at right
      exact ⟨1,by decide,by simp;omega,h.restart (fun _ hy => (high _ hy).le) hi.1 left right⟩
    obtain ⟨k,hk,ec,nxt⟩ := pair
    have hh : ∀ c ∈ s ++ [y], a < c := List.forall_mem_append.mpr ⟨high,by simpa using hi.1⟩
    simpa using ih nxt hk ec hh hi.2 (pre.trans ⟨_,rfl⟩) (by simpa using size) (by simpa using ok)

theorem Runway.double_iff (h : Runway p u a b) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s) (high : ∀ y ∈ v, a < y)
    (vs : w <+: v) (ss : w <+: s) (old : a :: w <+: u) (size : v.length ≤ b + 2*(w.length+1)) :
    Standard (p ++ a :: v) ↔ Standard (p ++ u ++ a :: v) := by
  by_cases sub : v <+: s
  · obtain ⟨t,rfl⟩ := sub
    exact iff_of_true (prefix_standard left ⟨t,by simp⟩) (prefix_standard right ⟨t,by simp⟩)
  obtain ⟨z,c,d,t,rfl,⟨rest,eq⟩,lt,span⟩ := first_lower small vs ss sub
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have down {q : Word} (g : Standard (q ++ a :: s)) :
      Standard (q ++ (a :: z) ++ [c+1]) := by
    have pre : q ++ (a :: z) ++ [d] <+: q ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact Fan.lower_to (prefix_standard g pre) (Nat.succ_pos _) lt
  have src := h.restart (fun _ hy => (high.1 _ hy).le) high.2.1 (down left) (down right)
  have hh : ∀ y ∈ z ++ [c], a < y := List.forall_mem_append.mpr ⟨high.1,by simpa using high.2.1⟩
  have pre : w <+: z ++ [c] := shorter_prefix vs ⟨t,by simp⟩ (by simp;omega)
  by_cases ok : Standard (p ++ a :: (z ++ c :: t)) ∨ Standard (p ++ u ++ a :: (z ++ c :: t))
  · obtain ⟨k,_,_,pair⟩ := src.synchronize h (v := t) (by decide) (by simpa using span)
      hh high.2.2 pre old (by simpa using size) (by simpa using ok)
    obtain ⟨_,_,_,g,l,e,f⟩ := pair.source
    have ls := standard g.std g.active k
    have rs := standard l.std l.active k
    rw [e] at ls
    rw [f] at rs
    exact iff_of_true (by simpa using ls) (by simpa using rs)
  exact iff_of_false (fun x => ok (.inl x)) (fun x => ok (.inr x))

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {z : Word} {k n l : ℕ}

theorem TailChain.transfer_twice_iff (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (later : AtContext x time tail a l z)
    (small : v ≤ tail l) (high : ∀ y ∈ v, a < y) (left : w <+: tail k) (right : w <+: v)
    (size : v.length ≤ b + 2*(w.length+1)) :
    Standard (p ++ a :: v) ↔ Standard (z ++ a :: v) := by
  have pos := Nat.zero_lt_of_lt lo
  induction kl generalizing z with
  | refl => rw [old.unique later]
  | @step l kl ih =>
    obtain ⟨q,prev⟩ := chain.context l
    obtain ⟨z',rfl,run⟩ := chain.runway_to t seed lo old pad kl prev
    have pad' := (pad.append run.inserted).shrink (Nat.le_add_right b _)
    obtain ⟨u,rfl,h,upper,_⟩ := chain.bridge t seed lo prev later pad'
    have le := small.trans (chain.falls (Nat.lt_succ_self l)).le
    have middle := common_prefix left ((prefix_le right).trans le) (chain.falls.antitone kl)
    refine (ih prev le).trans ?_
    have first := chain.earlier_block t seed pos prev later (Nat.lt_succ_self l)
    obtain ⟨s,es⟩ := first
    rw [List.append_assoc (p ++ z')] at es
    have oldBlock : a :: w <+: u := by
      obtain ⟨z,ez⟩ := middle
      exact List.IsPrefix.trans (show a :: w <+: a :: tail l from ⟨z,by simp [ez]⟩)
        ⟨s,List.append_cancel_left es⟩
    exact h.double_iff (prev.head t seed) upper le high right middle oldBlock size

theorem TailChain.project_twice (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (pre : v <+: tail l)
    (left : w <+: tail k) (right : w <+: v) (size : v.length ≤ b + 2*(w.length+1)) :
    Standard (p ++ a :: v) := by
  obtain ⟨q,ctx⟩ := chain.context l
  apply (chain.transfer_twice_iff t seed lo old pad kl ctx (prefix_le pre)
    (fun _ hy => chain.high l _ (pre.mem hy)) left right size).mpr
  obtain ⟨r,e⟩ := pre
  exact prefix_standard (ctx.head t seed) ⟨r,by simp [e]⟩

theorem TailChain.next_double_growth (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (bad : ¬Standard (p ++ a :: tail (k+1))) :
    b + offset i time tail k + 1 < (x (time (k+1))).length - (x (time k+1)).length := by
  obtain ⟨v,pre,post,len⟩ := (chain.pivot t seed (Nat.zero_lt_of_lt lo) k).prefix
  have size := chain.balance t seed (Nat.zero_lt_of_lt lo) k
  unfold offset
  exact lt_of_not_ge fun h => bad (chain.project_twice t seed lo old pad (Nat.le_succ k)
    (List.prefix_refl _) pre post (by omega))

end Googology.Y.One.Spine
