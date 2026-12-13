import GoogologyProofs.Y.One.SpineReplayDigit

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s w : Word} {a n l k j q d row y h : ℕ}

theorem Trace.choice_at {v : Word} (t : Trace x i r) (seed : x 0 = [1,n+3]) (lk : l < k)
    (floor : AboveFrom x a (l+1)) (sub : w ++ [y] <+: s)
    (out : x (l+1) = p ++ copies (a :: s) h ++ a :: (w ++ [r l]))
    (form : x k = p ++ copies (a :: s) h ++ a :: v) (ne : v ≠ []) (hi : ∀ z ∈ v, a ≤ z) :
    ∃ u : Word, ∃ b, v = u ++ [b+1] ∧ (∀ z ∈ u, a ≤ z) ∧ a ≤ b ∧
      tip (x k) = b+1 ∧ (a :: w) ++ [y] <+: copies (a :: s) h ∧
      (a :: w) ++ [r l-1] <+: (a :: u) ++ [b] := by
  have big := (floor k lk).1
  rw [form] at big
  have pre := t.lowered_prefix seed (show l+1 ≤ k from lk)
  obtain ⟨u,b,id⟩ : ∃ u : Word, ∃ b, v = u ++ [b+1] := by
    obtain ⟨u,b,e⟩ : ∃ u : Word, ∃ b, v = u ++ [b] :=
      ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
    rw [e,← List.cons_append,← List.append_assoc,tip_end] at big
    exact ⟨u,b-1,by rw [Nat.sub_add_cancel (by omega : 1 ≤ b),e]⟩
  have tall : ∀ c ∈ u, a ≤ c := fun _ hc => hi _ (by rw [id];simp [hc])
  have last : tip (p ++ copies (a :: s) h ++ a :: v) = b+1 := by
    rw [id,← List.cons_append,← List.append_assoc,tip_end]
  rw [last] at big
  rw [out,form,last,id,← List.cons_append,← List.append_assoc,List.dropLast_concat,
    tip_end,← List.cons_append,← List.append_assoc,List.dropLast_concat,Nat.add_sub_cancel] at pre
  have lower : (a :: w) ++ [r l-1] <+: (a :: u) ++ [b] := by
    obtain ⟨rest,e⟩ := pre
    simp only [List.append_assoc] at e
    exact ⟨rest,by rw [List.append_assoc];exact List.append_cancel_left (List.append_cancel_left e)⟩
  have first : (a :: w) ++ [y] <+: copies (a :: s) h := by
    have part : (a :: w) ++ [y] <+: a :: s := by
      obtain ⟨rest,e⟩ := sub
      exact ⟨rest,by simp [← e]⟩
    cases h with
    | zero => exact part
    | succ h => exact part.trans ⟨_,rfl⟩
  exact ⟨u,b,id,tall,by omega,by rw [form,last],first,lower⟩

/-- A failed replay keeps seeing the position chosen at launch, even
after further floor visits. The old digit and choice determine both
bounds exactly. -/
theorem Fault.exact_read (fault : Fault x i r p (copies (a :: s) h) a k j q d row)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (anc : NearAnchor p a) (lk : l < k)
    (floor : AboveFrom x a (l+1)) (sub : w ++ [y] <+: s) (pos : a < r l) (cap : r l ≤ y)
    (out : x (l+1) = p ++ copies (a :: s) h ++ a :: (w ++ [r l])) :
    d = 0 ∧ row = 1 ∧ (initial p).value q + 2 = a ∧ j = p.length-q+(w.length+1) ∧
      digit (eraseAt p (copies (a :: s) h) (x k)) j + a = r l + tip (x k) ∧
      digit (x k) j + a = y+1 + tip (x k) := by
  obtain ⟨g,left,plan,other,_,_,v,z,form,_,ne,hi,mismatch⟩ := fault
  have current := t.node seed k
  obtain ⟨u,b,id,tall,big,last,first,lower⟩ := t.choice_at seed lk floor sub out form ne hi
  rw [last]
  rw [form,eraseAt_eq] at g plan ⊢
  rw [form] at current other
  obtain ⟨hd,hr,root,eq,lo,up⟩ := anc.compare_replay g current left plan other id tall
    (by omega) first lower pos cap mismatch.earlier mismatch.different
  exact ⟨hd,hr,root,eq,lo,up⟩

end Googology.Y.One.Spine
