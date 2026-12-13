import GoogologyProofs.Y.One.SpineFloorRecord

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a n k h : ℕ} {p w : Word}

/-- In a fixed gap, an entry which is about to fall permanently
cannot still be available in the old context. -/
theorem ConeGap.rejects (g : ConeGap p tail h) (fall : StrictAnti tail) (hk : h ≤ k)
    {u : Word} {y b : ℕ} (pre : u ++ [y] <+: tail k)
    (le : b ≤ y) (pos : 0 < b) (next : u ++ [b-1] <+: tail (k+1)) :
    ¬Standard (p ++ u ++ [b]) := by
  intro valid
  obtain ⟨v,ev⟩ := pre
  obtain ⟨s,es⟩ := next
  have low : p ++ u ++ [b] ≤ p ++ tail k := by
    rw [← ev,← List.append_assoc,← List.append_assoc]
    rcases le.eq_or_lt with rfl|lt
    · exact prefix_le ⟨_,rfl⟩
    rw [List.append_assoc (p ++ u)]
    exact le_of_lt (at_digit lt)
  have hi : p ++ tail (k+1) < p ++ u ++ [b] := by
    rw [← es,← List.append_assoc,← List.append_assoc,List.append_assoc (p ++ u)]
    exact at_digit (by omega)
  have older : p ++ tail k ≤ p ++ tail h := by
    rcases hk.eq_or_lt with rfl|lt
    · exact le_rfl
    exact le_of_lt (List.Lex.append_left (· < ·) (fall lt) p)
  exact hi.not_ge (g _ (by omega : h ≤ k+1) _ valid (low.trans older))

/-- In the moving case the first excess occurs exactly at the
record residue, not merely at some unbounded position. -/
theorem TailChain.record_overflow (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (ceiling : Ceiling p tail h w)
    (follows : FollowsStream p tail w) (hk : h ≤ k) (last : FinalChange i time tail k) :
    ∃ u : Word, ∃ y, u.length+1 = offset i time tail k ∧ r (time k) ≤ y ∧
      Overflow p tail k u y (r (time k)-1) ∧
      ∃ j > 0, read w j = p ++ u ∧ digit w j + 1 = r (time k) := by
  obtain ⟨u,y,len,pre,le,big,_,stay⟩ := chain.final_digit t seed pos last
  have stable : StablePrefix tail (u ++ [r (time k)-1]) := ⟨k+1,stay⟩
  have valid := (ceiling.follows_iff chain.falls).mp follows _ stable
  rw [← List.append_assoc] at valid
  have bad := ceiling.gap.rejects chain.falls hk pre le (by omega) (stay _ (Nat.lt_succ_self _))
  have max (d) (s : Standard (p ++ u ++ [d])) : d ≤ r (time k)-1 :=
    le_of_not_gt fun lt => bad (Fan.lower_to s (by omega) (by omega))
  have ov : Overflow p tail k u y (r (time k)-1) :=
    ⟨pre,stable,by omega,valid,max⟩
  have ok := prefix_standard valid (show p ++ u <+: p ++ u ++ [r (time k)-1] from ⟨_,rfl⟩)
  obtain ⟨j,jp,e,_⟩ := ceiling.rejected_digit chain.falls hk pre ok
    (fun s => ov.smaller.not_ge (max _ s)) (by omega)
  have eq := ov.exact_digit ceiling.ready.choose ceiling.active j jp e
  exact ⟨u,y,len,le,ov,j,jp,e,by omega⟩

end Googology.Y.One.Spine
