import GoogologyProofs.Y.One.SpineTranslateDigit

namespace Googology.Y.One.Spine

variable {w p z : Word} {q j a b : ℕ}

/-- Every prefix of the word before the marker is translated by
a single positive amount, up to the end of that prefix. -/
theorem Node.translated_prefix (g : Node w) (plan : Profile w q 0 1)
    (unit : (initial w).next.value q = 1) (pre : p <+: w.dropLast)
    (lt : q < p.length) :
    ∃ δ > 0, read w (p.length-q) = w.dropLast ++ (p.drop q).map (· + δ) := by
  let δ := tip w - 1 - (initial w).value q
  obtain ⟨u,qu,edge,diff⟩ := plan.row_one unit
  have low : (initial w).value q ≤ (initial w).value u := by
    rcases qu.eq_or_lt with rfl|h
    · exact le_rfl
    exact (g.root_minimum (plan.hit (legal g.std)) h
      (by have := (Layer.hit edge).1;omega)).le
  have inc : 0 < δ := by unfold δ;omega
  have bound := pre.length_le
  rw [List.length_dropLast] at bound
  have agree (i) (hi : i < p.length-q) : digit w i = p[q+i]'(by omega) + δ := by
    have h := g.translated_digit plan unit (show i < w.length-1-q by omega)
    have ix : q+i < p.length := by omega
    rw [prefix_value_eq (pre.trans (List.dropLast_prefix _)) ix] at h
    have v : (initial p).value (q+i) = p[q+i] := by simp [initial,List.getElem?_eq_getElem ix]
    rw [v] at h
    unfold δ
    omega
  let v := (p.drop q).map (· + δ)
  have len : v.length = p.length-q := by simp [v]
  have readAt (i) (hi : i ≤ p.length-q) : read w i = w.dropLast ++ v.take i := by
    induction i with
    | zero => simp [zero g.std g.active]
    | succ i ih =>
      have ix : i < v.length := by omega
      have val : digit w i = v[i] := by rw [agree i hi];simp [v,List.getElem_drop]
      rw [next g.std g.active,ih (by omega),val,List.take_succ_eq_append_getElem ix,List.append_assoc]
  exact ⟨δ,inc,by simpa only [List.take_of_length_le len.le] using readAt _ le_rfl⟩

end Googology.Y.One.Spine
