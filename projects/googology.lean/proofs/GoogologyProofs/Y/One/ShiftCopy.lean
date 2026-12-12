import GoogologyProofs.Y.One.ShiftColumns

namespace Googology.Y.One.ShiftRows
open BM4 Offset

variable {k : ℕ} {s : Tape} {i : ℕ}

def Wrapped (k : ℕ) (c b : Column) : Prop :=
  if c.height = 0 then b.height = 1 ∧ b.parent 0 = 0 else Moved k c b

theorem wrapLaw (hk : 0 < k) : CopyLaw k (Wrapped k) := by
  have active {c b : Column} (h : Wrapped k c b) (u : 0 < c.height) : Moved k c b := by
    rwa [Wrapped,ite_eq_right (by omega)] at h
  refine ⟨@active,?_,?_⟩
  · intro c b h j w
    by_cases e : c.height = 0
    · simp only [Wrapped,shift,e,ite_true] at h ⊢
      exact ⟨h.1,by rw [h.2,bump,ite_eq_left (by omega)]⟩
    · rw [Wrapped,ite_eq_right (show (shift j w c).height ≠ 0 from e)]
      exact shifted (active h (by omega)) j w
  · intro c b x y r l h z
    cases r with
    | zero => simpa [splice] using l
    | succ r =>
      rw [Wrapped,ite_eq_right (by simp [splice])]
      have u := active h (by omega)
      by_cases e : c.height = 0
      · rw [Wrapped,ite_eq_left e] at l
        refine ⟨by simp [splice,l.1,e],?_⟩
        intro j t
        simp only [splice,e,max_eq_left (Nat.zero_le _)] at t ⊢
        rw [ite_eq_left t,ite_eq_left t]
        exact u.par j (by omega)
      · exact copied (active l (by omega)) u z

theorem wrapped (p : Prime.State) (c : Chart s) (h : i < s.length) :
    (dst p s).roof (off p+i) = 1 ∧ Wrapped (off p) (cell s i) ((dst p s).col (off p+i)) := by
  unfold Wrapped
  split
  next e =>
    obtain ⟨a,b,t⟩ := Period.tip (root p h e) (by rw [at_dst p h,first,Zero.past e.le])
    exact ⟨t,a,b⟩
  next e => exact moved p c h (Nat.pos_of_ne_zero e)

theorem pos (p : Prime.State) : 0 < off p := List.length_pos_iff.mpr p.property.1

end Googology.Y.One.ShiftRows
