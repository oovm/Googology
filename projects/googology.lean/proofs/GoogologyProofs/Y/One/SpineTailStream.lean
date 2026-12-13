import GoogologyProofs.Y.One.SpineTailCeiling

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l : ℕ} {p u v w : Word}

theorem Ceiling.upper (h : Ceiling p tail k w) (fall : StrictAnti tail) (kl : k ≤ l) :
    p ++ tail l < w := by
  rcases kl.eq_or_lt with rfl|lt
  · exact h.above
  exact lt_trans (List.Lex.append_left (· < ·) (fall lt) p) h.above

/-- Once the ceiling is fixed, every standard prefix of a projected
word must lie on its unique native stream, including the old context. -/
theorem Ceiling.prefix_iff (h : Ceiling p tail k w) (fall : StrictAnti tail)
    (kl : k ≤ l) (pre : v <+: p ++ tail l) :
    Standard v ↔ ∃ d, v <+: read w d := by
  constructor
  · intro sv
    have below := (prefix_le pre).trans_lt (h.upper fall kl)
    obtain ⟨d,lt⟩ := cofinal h.ready.choose h.active (x := ⟨_,sv⟩) below
    exact ⟨d,common_prefix pre lt.le (h.read_below l kl d)⟩
  · rintro ⟨d,sub⟩
    exact prefix_standard (standard h.ready.choose h.active d) sub

theorem Ceiling.stable_iff (h : Ceiling p tail k w) (fall : StrictAnti tail)
    (stable : StablePrefix tail u) :
    Standard (p ++ u) ↔ ∃ d, p ++ u <+: read w d := by
  obtain ⟨m,pre⟩ := stable
  obtain ⟨v,e⟩ := pre (max k m) (le_max_right _ _)
  exact h.prefix_iff fall (le_max_left k m) ⟨v,by rw [List.append_assoc,e]⟩

def FollowsStream (p : Word) (tail : ℕ → Word) (w : Word) : Prop :=
  ∀ d, ∃ m, ∀ l ≥ m, read w d <+: p ++ tail l

theorem Ceiling.follows_iff (h : Ceiling p tail k w) (fall : StrictAnti tail) :
    FollowsStream p tail w ↔ ∀ u, StablePrefix tail u → Standard (p ++ u) := by
  constructor
  · rintro follows u ⟨m,stable⟩
    let d := (p ++ u).length
    obtain ⟨q,sub⟩ := follows d
    obtain ⟨v,e⟩ := stable (max q m) (le_max_right _ _)
    have pre : p ++ u <+: p ++ tail (max q m) := ⟨v,by rw [List.append_assoc,e]⟩
    apply prefix_standard (standard h.ready.choose h.active d)
    apply shorter_prefix pre (sub _ (le_max_left _ _))
    rw [length h.ready.choose h.active]
    exact Nat.le_add_left _ _
  intro valid d
  obtain ⟨u,len,st⟩ := stable_length fall (read w d).length
  obtain ⟨e,pre⟩ := (h.stable_iff fall st).mp (valid _ st)
  have size : (read w d).length ≤ (p ++ u).length := by simp [len]
  have bound := size.trans pre.length_le
  rw [length h.ready.choose h.active,length h.ready.choose h.active] at bound
  have small := shorter_prefix (nested h.ready.choose h.active (by omega : d ≤ e)) pre size
  obtain ⟨m,sub⟩ := st
  refine ⟨m,fun l ml => small.trans ?_⟩
  obtain ⟨v,eq⟩ := sub l ml
  exact ⟨v,by rw [List.append_assoc,eq]⟩

/-- The first excessive digit moves beyond *every* fixed position.
At each divergence the smaller limiting digit is the old maximum. -/
theorem TailChain.moving (c : TailChain x a time tail) (g : ConeGap p tail k)
    (std : Standard p) (valid : ∀ u, StablePrefix tail u → Standard (p ++ u)) (size : ℕ) :
    ∃ m ≥ k, ∀ l ≥ m, ∃ u b d, size ≤ u.length ∧ Overflow p tail l u b d := by
  obtain ⟨v,len,st⟩ := stable_length c.falls size
  have ok := valid _ st
  obtain ⟨q,fix⟩ := st
  refine ⟨max k q,le_max_left _ _,fun l ml => ?_⟩
  obtain ⟨u,b,d,ov⟩ := c.overflow g std valid (by omega : k ≤ l)
  exact ⟨u,b,d,len ▸ ov.beyond (fix l (by omega)) ok,ov⟩

end Googology.Y.One.Spine
