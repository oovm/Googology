import GoogologyProofs.Y.One.SpineRenewal

namespace Googology.Y.One.Spine

variable {a j k : ℕ} {w : Word}

theorem suffix_minimum (w : Word) (h : a ∈ w) :
    ∃ (u s : Word) (b : ℕ), w = u ++ b :: s ∧ b ≤ a ∧ ∀ y ∈ w, b ≤ y := by
  induction w generalizing a with
  | nil => contradiction
  | cons d w ih =>
    by_cases low : ∀ y ∈ w, d ≤ y
    · have bound := List.forall_mem_cons.mpr (And.intro (le_refl d) low)
      exact ⟨[],w,d,rfl,bound a h,bound⟩
    push Not at low
    obtain ⟨y,m,l⟩ := low
    obtain ⟨u,s,b,e,le,f⟩ := ih m
    have bound : ∀ z ∈ d :: w, b ≤ z := List.forall_mem_cons.mpr ⟨by omega,f⟩
    exact ⟨d :: u,s,b,by rw [e];rfl,bound a h,bound⟩

/-- Even after recursive diagonal extraction the selected root is a
strict right-to-left minimum in the original word. -/
theorem Node.root_minimum (g : Node w) (hit : RowScan.root w = some j)
    (lo : j < k) (hi : k < w.length) :
    (initial w).value j < (initial w).value k := by
  by_cases z : j = 0
  · have h := (legal g.std).2.resolve_left g.single.1
    have val : (initial w).value 0 = 1 := by
      cases w with
      | nil => rfl
      | cons b t => simp [initial] at h ⊢;exact h
    rw [z,val];exact g.single.2 k (by omega) hi
  let p := w.take j
  let u := w.drop (j+1)
  have live : j < w.length := lo.trans hi
  have len : p.length = j := by simp [p,Nat.min_eq_left live.le]
  have eq : w = p ++ w[j] :: u := by
    unfold p u
    rw [← List.drop_eq_getElem_cons live,List.take_append_drop]
  have mem : w[k] ∈ u := by
    have l : k-(j+1) < u.length := by simp [u];omega
    have h := List.getElem_mem (l := u) l
    simpa [u,List.getElem_drop,Nat.add_sub_of_le lo] using h
  obtain ⟨v,s,b,form,le,bound⟩ := suffix_minimum _ mem
  have pos : 0 < b := (legal g.std).1 b (by rw [eq,form];simp)
  rw [form,List.forall_mem_append,List.forall_mem_cons] at bound
  have e : w = p ++ (w[j] :: v) ++ b :: s := by
    rw [List.append_assoc,List.cons_append,← form];exact eq
  have less : w[j] < b := by
    by_contra! ge
    have ins := List.forall_mem_cons.mpr (And.intro ge bound.1)
    have h := root_gap pos ins bound.2.2 (p := p) (by intro bad;rw [bad] at len;simp at len;omega)
      (e ▸ g) (by rw [← e];exact hit : RowScan.root (p ++ (w[j] :: v) ++ b :: s) = some j)
      (by simp [len])
    omega
  simpa [initial,List.getElem?_eq_getElem live,List.getElem?_eq_getElem hi] using less.trans_le le

end Googology.Y.One.Spine
