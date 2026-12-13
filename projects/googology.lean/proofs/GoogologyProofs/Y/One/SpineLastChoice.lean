import GoogologyProofs.Y.One.SpineConsecutive

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m n b : ℕ} {p q u : Word}

theorem AtContext.admits (ctx : AtContext x time tail a k p) (chain : TailChain x a time tail)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (last : FinalChange i time tail k) : AdmitsChoice p a i r time tail k := by
  obtain ⟨w,y,len,sub,cap,big,_⟩ := chain.final_digit t seed pos last
  have pre := (show w <+: w ++ [y] from ⟨_,rfl⟩).trans sub
  obtain ⟨z,eq⟩ := sub
  have left : p ++ (a :: w) ++ [y] <+: p ++ a :: tail k := ⟨z,by simp [← eq]⟩
  exact ⟨w,len,pre,Fan.lower_to (prefix_standard (ctx.head t seed) left) (by omega) cap⟩

theorem ConeGap.rejects_choice (gap : ConeGap (p ++ [a]) tail m)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (mk : m ≤ k)
    (last : FinalChange i time tail k) : ¬AdmitsChoice p a i r time tail k := by
  intro ok
  obtain ⟨w,y,len,sub,cap,big,_,later⟩ := chain.final_digit t seed pos last
  have pre := (show w <+: w ++ [y] from ⟨_,rfl⟩).trans sub
  have std := ok.at_prefix pre len
  let v := w ++ [r (time k)]
  have le : v ≤ tail k := by
    apply le_trans _ (prefix_le sub)
    rcases cap.eq_or_lt with eq|lt
    · exact le_of_eq (by simp [v,eq])
    exact le_of_lt (at_digit lt)
  have bound : p ++ [a] ++ v ≤ p ++ [a] ++ tail m := by
    rcases (le.trans (chain.falls.antitone mk)).eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (List.Lex.append_left (· < ·) lt _)
  have small := tail_cancel (p ++ [a]) (gap (k+1) (by omega) _ (by simpa [v] using std) bound)
  obtain ⟨z,e⟩ := later (k+1) (by omega)
  rw [← e,List.append_assoc,List.singleton_append] at small
  exact small.not_gt (at_digit (show r (time k)-1 < r (time k) by omega))

/-- The last admissible raised prefix is followed by a rejection at
the very next permanent change, in this same fixed old context. -/
theorem Cut.last_admitted (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a k p) (last : FinalChange i time tail k) :
    ∃ j ≥ k, ∃ l, Consecutive i time tail j l ∧
      AdmitsChoice p a i r time tail j ∧ ¬AdmitsChoice p a i r time tail l := by
  classical
  obtain ⟨n,seed⟩ := cut.seed
  have curr := cut.critical (time k)
  have pos : 0 < a := by
    have high := curr.tip_large
    rw [(chain.visits k).tip_eq] at high
    omega
  rw [show x (time k) = _ from old] at curr
  have ready : Ready (p ++ [a] ++ tail k) := by simpa using curr.left
  obtain ⟨m,km,gap⟩ := chain.gap ready
  let P := fun j => FinalChange i time tail j ∧ AdmitsChoice p a i r time tail j
  have start : P k := ⟨last,old.admits chain cut.trace seed pos last⟩
  have bound (j) (pj : P j) : j < m :=
    lt_of_not_ge fun mj => gap.rejects_choice chain cut.trace seed pos mj pj.1 pj.2
  let j := Nat.findGreatest P m
  have kj : k ≤ j := Nat.le_findGreatest km start
  have pj : P j := Nat.findGreatest_spec km start
  obtain ⟨l,pair⟩ := (chain.residues cut.trace seed pos).consecutive pj.1
  refine ⟨j,kj,l,pair,pj.2,fun ok => ?_⟩
  have pl : P l := ⟨pair.last,ok⟩
  exact pair.later.not_ge (Nat.le_findGreatest (bound l pl).le pl)

theorem TailChain.runway_to (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (new : AtContext x time tail a l q) :
    ∃ u : Word, q = p ++ u ∧ Runway p u a b := by
  induction kl generalizing q with
  | refl =>
    rw [new.unique old]
    have ne : p ≠ [] := by obtain ⟨_,_,eq,ne,_⟩ := pad;rw [eq];simp [ne]
    have one := old.single t seed ne
    exact ⟨[],by simp,lo,one,by simpa using one,by simp,pad⟩
  | @step l kl ih =>
    obtain ⟨v,prev⟩ := chain.context l
    obtain ⟨u,rfl,h⟩ := ih prev
    obtain ⟨w,rfl,next,_⟩ := chain.bridge t seed lo prev new (pad.append h.inserted)
    exact ⟨u ++ w,List.append_assoc _ _ _,lo,h.single,by rw [← List.append_assoc];exact next.longer,
      List.forall_mem_append.mpr ⟨h.inserted,next.inserted⟩,pad⟩

end Googology.Y.One.Spine
