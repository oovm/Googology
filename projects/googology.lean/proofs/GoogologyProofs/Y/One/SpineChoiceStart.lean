import GoogologyProofs.Y.One.SpineLastChoice

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m n b : ℕ} {p q u s : Word}

/-- A valid projected prefix of the very next visit cannot already
contain the digit at the next rejected permanent position. -/
theorem Consecutive.short (pair : Consecutive i time tail k l)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (bad : ¬ AdmitsChoice p a i r time tail l)
    (sub : s <+: tail (k+1)) (ok : Standard (p ++ a :: s)) :
    s.length < offset i time tail l := by
  obtain ⟨v,y,len,old,cap,big,_,_⟩ := chain.final_digit t seed pos pair.last
  have pre := (show v <+: v ++ [y] from ⟨_,rfl⟩).trans old
  have early := pair.prefix chain t seed pos pre len
  by_contra! long
  obtain ⟨rest,eq⟩ := shorter_prefix early sub (by omega)
  cases rest with
  | nil => simp at eq;subst s;omega
  | cons d rest =>
    obtain ⟨z,ez⟩ := sub
    obtain ⟨w,ew⟩ := old
    have le := chain.falls.antitone (show k+1 ≤ l from pair.later)
    rw [← ew,← ez,← eq,List.append_assoc,List.append_assoc,List.singleton_append,
      List.cons_append] at le
    have bound : y ≤ d := le_of_not_gt (fun lt => le.not_gt (at_digit lt))
    have part : p ++ (a :: v) ++ [d] <+: p ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact bad ⟨v,len,pre,Fan.lower_to (prefix_standard ok part) (by omega) (cap.trans bound)⟩

/-- Compute the exact state just after the copying instruction using
the context of the next visit, rather than a chosen number of copies. -/
theorem AtContext.outgoing (ctx : AtContext x time tail a (k+1) q)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (last : FinalChange i time tail k) :
    ∃ w : Word, w <+: tail k ∧ w.length+1 = offset i time tail k ∧
      x (time k+1) = q ++ a :: (w ++ [r (time k)]) := by
  obtain ⟨p,old⟩ := chain.context k
  have g := old.node t seed
  have step : machine.exec (p ++ (a :: tail k) ++ [a+1]) (i (time k),r (time k))
      (x (time k+1)) := by rw [← show x (time k) = _ from old];exact t (time k)
  obtain ⟨_,_,_,_,_,big,_⟩ := chain.final_digit t seed pos last
  obtain ⟨d,w,y,sub,_,_,rem,out⟩ := floor_offset pos (chain.high k) g step (by omega)
  let f := p ++ Prime.copies (a :: tail k) d
  have head : (x (time k+1)).dropLast = f ++ a :: w := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
  have pre := (show w <+: w ++ [y] from ⟨_,rfl⟩).trans sub
  obtain ⟨v,form,high,_⟩ := t.interval_tail seed head (chain.rises (Nat.lt_succ_self k))
    (chain.between k)
  have visit : AtFloor (x (time (k+1))) a (w ++ v) :=
    ⟨f,by rw [← form,← (chain.visits _).tip_eq];exact word_tip (t.node seed _),
      List.forall_mem_append.mpr ⟨fun y hy => chain.high k y (pre.mem hy),high⟩⟩
  have same := (chain.visits (k+1)).unique visit
  rw [← same] at form
  have id : q = f := ctx.unique (by
    unfold AtContext
    rw [← form,← (chain.visits _).tip_eq]
    exact word_tip (t.node seed _))
  exact ⟨w,pre,rem.symm,by rw [id];exact out⟩

theorem AdmitsChoice.start (ok : AdmitsChoice p a i r time tail l)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a k p) (kl : k ≤ l)
    (last : FinalChange i time tail l) (one : Prime.Single p)
    (pre : u <+: tail l) (len : u.length+1 = offset i time tail l) :
    Node (p ++ a :: (u ++ [r (time l)])) ∧ Ready (p ++ a :: (u ++ [r (time l)])) := by
  obtain ⟨n,seed⟩ := cut.seed
  have curr := cut.critical (time k)
  have lo : 1 < a := by
    have h := curr.tip_large
    rw [(chain.visits k).tip_eq] at h;omega
  obtain ⟨v,y,size,sub,cap,big,_⟩ := chain.final_digit cut.trace seed (by omega) last
  have vp := (show v <+: v ++ [y] from ⟨_,rfl⟩).trans sub
  have eq := (shorter_prefix vp pre (by omega)).eq_of_length (by omega)
  subst v
  have std := ok.at_prefix pre len
  have high : ∀ b ∈ a :: u, 1 < b :=
    List.forall_mem_cons.mpr ⟨lo,fun b h => lo.trans (chain.high l b (pre.mem h))⟩
  rw [← List.cons_append,← List.append_assoc]
  refine ⟨⟨std,single_append (single_extend one high) (by omega),high_append (by omega)⟩,?_⟩
  rw [show x (time k) = _ from old] at curr
  apply ready_le curr.left std
  have le : u ++ [r (time l)] ≤ u ++ [y] := by
    rcases cap.eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (at_digit lt)
  have small := le.trans ((prefix_le sub).trans (chain.falls.antitone kl))
  rw [List.append_assoc,List.cons_append]
  rcases small.eq_or_lt with eq|lt
  · rw [eq]
  exact le_of_lt (by simpa using List.Lex.append_left (· < ·) lt (p ++ [a]))

end Googology.Y.One.Spine
