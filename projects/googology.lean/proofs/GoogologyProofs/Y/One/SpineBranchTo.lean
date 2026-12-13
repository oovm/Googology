import GoogologyProofs.Y.One.SpineInnerCopy

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m l n b : ℕ} {v : Word}

/-- Stop at the first instruction reaching the prescribed settled
length. The positive read may end strictly inside that instruction. -/
theorem Trace.read_to (t : Trace x i r) (seed : x 0 = [1,n+3])
    (ml : m ≤ l) (start : (x m).dropLast.length < v.length)
    (last : v <+: (x l).dropLast) :
    ∃ h j, m ≤ h ∧ h < l ∧ 0 < j ∧ j ≤ i h ∧ read (x h) j = v := by
  induction ml with
  | refl => exact (start.not_ge last.length_le).elim
  | @step l ml ih =>
    by_cases endAt : v.length ≤ (x l).dropLast.length
    · obtain ⟨h,j,mh,hl,pos,le,e⟩ := ih (shorter_prefix last (t.prefix seed l) endAt)
      exact ⟨h,j,mh,by omega,pos,le,e⟩
    rw [(t l).2.2.2,List.dropLast_concat] at last
    have g := t.node seed l
    rw [List.length_dropLast] at endAt
    obtain ⟨j,pos,e⟩ := prefix_read g.std g.active last (by omega)
    have len := last.length_le
    rw [← e,length g.std g.active,length g.std g.active] at len
    exact ⟨l,j,ml,by omega,pos,by omega,e⟩

/-- Reaching a ready word from a critical run always leaves it on
the last instruction, strictly below the actual pair of parameters. -/
theorem Cut.branch_to (cut : Cut x i r) (ml : m ≤ l)
    (start : (x m).dropLast.length < v.length) (last : v <+: (x l).dropLast)
    (big : 2 < b) (ready : Ready (v ++ [b])) :
    ∃ h j, m ≤ h ∧ h < l ∧ (j < i h ∨ (j = i h ∧ b < r h)) ∧
      machine.exec (x h) (j,b) (v ++ [b]) := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨h,j,mh,hl,pos,le,e⟩ := cut.trace.read_to seed ml start last
  have g := cut.critical h
  have bound : b ≤ digit (x h) j := maximal g.std g.active pos (by rw [e];exact ready.choose)
  refine ⟨h,j,mh,hl,?_,pos,big,bound,by change _ = read (x h) j ++ [b];rw [e]⟩
  rcases le.eq_or_lt with eq|lt
  · refine .inr ⟨eq,?_⟩
    by_contra! small
    have bad := cut.critical (h+1)
    apply bad.fails
    apply ready_le ready bad.std
    rw [(cut.trace h).2.2.2,← eq,e]
    rcases small.eq_or_lt with same|lt
    · rw [same]
    exact le_of_lt (at_digit lt)
  exact .inl lt

end Googology.Y.One.Spine
