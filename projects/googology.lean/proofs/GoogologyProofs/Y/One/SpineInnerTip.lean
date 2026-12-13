import GoogologyProofs.Y.One.SpineInnerDescent

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c n : ℕ}

/-- The stable minimum is produced by an actual lowering instruction
in arbitrarily late intervals. The selected occurrence may be earlier
than the requested one in the same output, but is still beyond N. -/
theorem TailChain.inner_tip (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (rep : RecursDigit tail b) (floor : StableFloor tail b c) (N : ℕ) :
    ∃ k ≥ N, ∃ h q u, time k < h ∧ h < time (k+1) ∧ FinalChange i time tail k ∧
      AtContext x time tail a (k+1) q ∧ N ≤ u.length ∧
      StablePrefix tail (u ++ [b]) ∧ x h = q ++ (a :: u) ++ [b+1] := by
  obtain ⟨m,late⟩ := chain.residues t seed pos (max c N)
  let l := max m N
  obtain ⟨j,lo,p,jp,st⟩ := rep (offset i time tail l)
  obtain ⟨k,lk,le,last⟩ := (chain.residues t seed pos).last_touch
    (show offset i time tail l ≤ (p ++ [b]).length from by rw [List.length_append];omega)
  have final : FinalChange i time tail k := fun u ku => le.trans_lt (last u ku)
  have here := chain.touch_prefix t seed pos st last
  obtain ⟨q,ctx⟩ := chain.context (k+1)
  obtain ⟨w,_,size,out⟩ := ctx.outgoing chain t seed pos final
  let f := q ++ [a]
  have start : (x (time k+1)).dropLast = f ++ w := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
    simp [f]
  have finish : (x (time (k+1))).dropLast = f ++ tail (k+1) := by
    rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat];simp [f]
  have clk : time k+1 ≤ time (k+1) := chain.rises (Nat.lt_succ_self k)
  have keep := t.keep seed clk
  rw [start,finish] at keep
  have pre : w <+: tail (k+1) := by
    obtain ⟨z,eq⟩ := keep
    rw [List.append_assoc] at eq
    exact ⟨z,List.append_cancel_left eq⟩
  have pw : w <+: p := shorter_prefix pre
    ((show p <+: p ++ [b] from ⟨_,rfl⟩).trans here) (by simp at le;omega)
  obtain ⟨z,eq⟩ := pw
  have lateK : max c N < offset i time tail k := late k ((le_max_left _ _).trans lk)
  have clear : ∀ y ∈ z, b ≤ y := by
    have high := floor _ (st.sub (show p <+: p ++ [b] from ⟨_,rfl⟩))
    rw [← eq,List.drop_append_of_le_length (by omega : c ≤ w.length)] at high
    exact fun y hy => high y (List.mem_append_right _ hy)
  have before : (x (time k+1)).dropLast ++ z = f ++ p := by
    rw [start,List.append_assoc f,eq]
  have after : f ++ p ++ [b] <+: (x (time (k+1))).dropLast := by
    obtain ⟨z',ez⟩ := here
    exact ⟨z',by simp [finish,← ez]⟩
  obtain ⟨h,low,lt,v,beforeH,highH,afterH⟩ := t.writes_marker seed clk before clear after
  have tipH := ((t.node seed h).marker_origin (t.step h) beforeH afterH highH).1
  obtain ⟨r',hr⟩ := t.keep seed low
  rw [start,List.append_assoc f] at hr
  let u := w ++ r'
  have part : u ++ v = p := by
    rw [← hr,List.append_assoc f] at beforeH
    exact List.append_cancel_left beforeH
  have sub : u ++ [b] <+: p ++ [b] := by
    have keepH := ((t.node seed h).settle (t.step h)).trans (t.keep seed lt)
    rw [← hr,tipH,Nat.add_sub_cancel,List.append_assoc f,finish] at keepH
    obtain ⟨s,es⟩ := keepH
    rw [List.append_assoc f] at es
    have short : u ++ [b] <+: tail (k+1) := ⟨s,List.append_cancel_left es⟩
    exact shorter_prefix short here (by rw [← part];simp)
  refine ⟨k,(le_max_right _ _).trans lk,h,q,u,low,lt,final,ctx,by simp [u];omega,st.sub sub,?_⟩
  have form := word_tip (t.node seed h)
  rw [← hr,tipH] at form
  simpa [u,f] using form

end Googology.Y.One.Spine
