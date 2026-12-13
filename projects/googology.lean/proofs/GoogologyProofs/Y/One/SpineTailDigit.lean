import GoogologyProofs.Y.One.SpineTailStream

namespace Googology.Y.One.Spine

variable {p u v w : Word} {a b k l : ℕ} {tail : ℕ → Word}

theorem first_read_prefix (g : Standard w) (active : Active w)
    (lo : read w 1 ≤ v) (hi : v < w) : read w 1 <+: v := by
  cases w using List.reverseRecOn with
  | nil => exact (live active rfl).elim
  | append_singleton p b =>
    cases b with
    | zero => simp [Active,initial] at active
    | succ b =>
      have pos : 0 < b := by simpa [Active,initial] using active
      rw [one g pos] at lo ⊢
      have pre : p <+: v := common_prefix (show p <+: p ++ [b+1] from ⟨_,rfl⟩)
        ((prefix_le ⟨[b],rfl⟩).trans lo) hi.le
      obtain ⟨s,rfl⟩ := pre
      have low := tail_cancel p lo
      have high := tail_strict p hi
      cases s with
      | nil => exact (low.not_gt List.Lex.nil).elim
      | cons d s =>
        have le : b ≤ d := le_of_not_gt fun lt => low.not_gt (List.Lex.rel lt)
        have lt : d < b+1 := by
          cases high with
          | rel e => exact e
          | cons e => cases e
        exact ⟨s,by rw [show d = b by omega];simp⟩

theorem prefix_read (g : Standard w) (active : Active w) {d : ℕ}
    (pre : v <+: read w d) (size : w.length ≤ v.length) :
    ∃ j > 0, read w j = v := by
  let j := v.length - (w.length-1)
  have ne := List.length_pos_iff.mpr (live active)
  have lengthV : (read w j).length = v.length := by
    rw [length g active];unfold j;omega
  have le := pre.length_le
  rw [length g active] at le
  exact ⟨j,by unfold j;omega,
    (shorter_prefix (nested g active (by unfold j;omega : j ≤ d)) pre lengthV.le).eq_of_length lengthV⟩

/-- Every first failure is a strict comparison against a concrete digit
of the same standard source. The source is fixed before choosing l. -/
theorem Ceiling.rejected_digit (h : Ceiling p tail k w) (fall : StrictAnti tail)
    (kl : k ≤ l) (actual : u ++ [b] <+: tail l) (ok : Standard (p ++ u))
    (bad : ¬Standard (p ++ u ++ [b])) (pos : 0 < b) :
    ∃ j > 0, read w j = p ++ u ∧ digit w j < b := by
  obtain ⟨s,es⟩ := actual
  have pre : p ++ u ++ [b] <+: p ++ tail l := ⟨s,by simp [← es]⟩
  have sub := (show p ++ u <+: p ++ u ++ [b] from ⟨_,rfl⟩).trans pre
  obtain ⟨d,r⟩ := (h.prefix_iff fall kl sub).mp ok
  have first := first_read_prefix h.ready.choose h.active (h.read_below l kl 1) (h.upper fall kl)
  have size : w.length ≤ (p ++ u).length := by
    by_contra! small
    have len := length h.ready.choose h.active 1
    have ne := List.length_pos_iff.mpr (live h.active)
    exact bad (prefix_standard (standard h.ready.choose h.active 1)
      (shorter_prefix pre first (by rw [List.length_append,List.length_singleton];omega)))
  obtain ⟨j,live,e⟩ := prefix_read h.ready.choose h.active r size
  refine ⟨j,live,e,lt_of_not_ge fun le => bad ?_⟩
  rw [← e]
  exact contains h.ready.choose h.active pos le

/-- A floor visit generates a whole additional copy. Any digit inside
its tail is an actual native next-digit maximum in that new copy. -/
theorem floor_digit {s : Word} (g : Node (p ++ (a :: s) ++ [a+1]))
    (pos : 0 < a) (hi : ∀ y ∈ s, a < y) (pre : u ++ [b] <+: s) :
    let w := p ++ (a :: s) ++ [a+1]
    read w (u.length+1) = p ++ (a :: s) ++ a :: u ∧ digit w (u.length+1) = b := by
  let w := p ++ (a :: s) ++ [a+1]
  let q := p ++ (a :: s)
  have out := plain_output pos hi p 1
  have e : instruction w 1 = some (q ++ a :: s) := by
    simpa [w,q,Prime.copies_succ,Prime.copies] using out
  obtain ⟨t,eq⟩ := pre
  have full : q ++ a :: (u ++ [b]) <+: q ++ a :: s := ⟨t,by simp [← eq]⟩
  have short : q ++ a :: u <+: q ++ a :: s :=
    (show q ++ a :: u <+: q ++ a :: (u ++ [b]) from ⟨[b],by simp⟩).trans full
  have part {z : Word} (sub : q ++ a :: z <+: q ++ a :: s) :
      read w (z.length+1) = q ++ a :: z := by
    have size : w.length-1+(z.length+1) = (q ++ a :: z).length := by simp [w,q];omega
    rw [agree g.std g.active e (size.le.trans sub.length_le),size]
    obtain ⟨v,hv⟩ := sub
    rw [← hv,List.take_left]
  have head := part short
  have all := part full
  rw [List.length_append,List.length_singleton,next g.std g.active,head] at all
  rw [← List.cons_append,← List.append_assoc] at all
  exact ⟨head,(List.cons.inj (List.append_cancel_left all)).1⟩

end Googology.Y.One.Spine
