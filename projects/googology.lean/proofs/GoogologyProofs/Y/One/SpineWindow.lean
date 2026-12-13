import GoogologyProofs.Y.One.SpineFloor

noncomputable section
namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

/-- The second component records whether a 3 has closed the current block. -/
def feed (z : Word × Bool) (a : ℕ) : Word × Bool :=
  if a = 2 then ([],false) else if a = 3 then (z.1,true) else
  if z.2 then z else (z.1 ++ [a],false)

def window (w : Word) := w.foldl feed ([],false)
def track (w : Word) := (window w).1

variable {p t w v : Word} {k a b : ℕ} {r : O}

theorem window_end (p : Word) (a : ℕ) : window (p ++ [a]) = feed (window p) a := by
  simp [window]

theorem window_closed (h : (window p).2 = true) (l : ∀ x ∈ t, 2 < x) :
    window (p ++ t) = window p := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [List.forall_mem_append] at l
    have ha := l.2 a (by simp)
    rw [← List.append_assoc,window_end,ih l.1]
    simp only [feed,ite_eq_right (show a ≠ 2 by omega),h,ite_true]
    split
    · exact Prod.ext rfl h.symm
    · rfl

theorem window_open (h : (window p).2 = false) (l : ∀ x ∈ t, 3 < x) :
    window (p ++ t) = (track p ++ t,false) := by
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil,List.append_nil];exact Prod.ext rfl h
  | append_singleton t a ih =>
    rw [List.forall_mem_append] at l
    have ha := l.2 a (by simp)
    rw [← List.append_assoc,window_end,ih l.1]
    simp [feed,show a ≠ 2 by omega,show a ≠ 3 by omega]

theorem window_two (p t : Word) : window (p ++ (2 :: t)) = window t := by
  simp [window,List.foldl_append,feed]

theorem window_high (p : Word) (l : ∀ x ∈ t, 3 < x) :
    window (p ++ (2 :: t)) = (t,false) := by
  rw [window_two]
  simpa [track,window] using window_open (p := []) rfl l

theorem track_three (p : Word) : track (p ++ [3]) = track p := by
  simp [track,window_end,feed]

theorem window_three (p : Word) (h : ∀ x ∈ t, 2 < x) :
    window (p ++ [3] ++ t) = (track p,true) := by
  rw [window_closed (by simp [window_end,feed]) h,window_end]
  rfl

def Pays (k : ℕ) (r : O) (w : Word) :=
  Bounded k (track w) ∧ score k 0 (track w) ≤ r

theorem Pays.of_prefix (h : Pays k r w) (p : track v <+: track w) : Pays k r v :=
  ⟨h.1.prefix p,(score_prefix h.1 p).trans h.2⟩

theorem track_extend (p : Word) (l : 2 < a) : track p <+: track (p ++ [a]) := by
  unfold track
  rw [window_end,feed,ite_eq_right (by omega)]
  split
  · exact List.prefix_rfl
  split
  · exact List.prefix_rfl
  · exact ⟨_,rfl⟩

theorem Pays.drop (h : Pays k r (p ++ t)) (l : ∀ x ∈ t, 2 < x) : Pays k r p := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t a ih =>
    rw [List.forall_mem_append] at l
    rw [← List.append_assoc] at h
    exact ih (h.of_prefix (track_extend _ (l.2 a (by simp)))) l.1

theorem Pays.lower (h : Pays k r (p ++ [b])) (l : 2 < a) (u : a ≤ b) :
    Pays k r (p ++ [a]) := by
  rcases u.eq_or_lt with rfl|lt
  · exact h
  rcases (show a = 3 ∨ 3 < a by omega) with rfl|hi
  · apply h.of_prefix
    rw [track_three]
    exact track_extend _ (by omega)
  cases e : (window p).2 with
  | true =>
    unfold Pays track at h ⊢
    rw [window_closed e (by simpa using (show 2 < a by omega))]
    rw [window_closed e (by simpa using (show 2 < b by omega))] at h
    exact h
  | false =>
    unfold Pays track at h ⊢
    rw [window_open e (by simpa using hi)]
    rw [window_open e (by simpa using hi.trans lt)] at h
    change Bounded k (track p ++ [b]) ∧ score k 0 (track p ++ [b]) ≤ r at h
    have x := h.1 b (by simp)
    refine ⟨?_,(score_lower (track p) (Nat.zero_le _) lt (by omega)).le.trans h.2⟩
    intro c mem
    change c ∈ track p ++ [a] at mem
    rcases List.mem_append.mp mem with g|g
    · exact h.1 c (List.mem_append_left _ g)
    · rw [List.mem_singleton.mp g];omega

end Googology.Y.One.Spine
