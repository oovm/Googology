import GoogologyProofs.Y.One.SpineCrossLocation

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail P S : ℕ → Word}
variable {a b c N : ℕ} {w : Word}

/-- Arbitrarily late actual crossings in the inner blocks must start
after any fixed common prefix. The whole approach from the last b to
the crossing avoids b+1, even outside that prefix. -/
theorem Cut.inner_cross (cut : Cut x i r) (chain : TailChain x a time tail)
    (floor : StableFloor tail b c) (blocks : MarkerBlocks tail b N P S)
    (fixed : StablePrefix S w) (B : ℕ) :
    ∃ j ≥ B, ∃ v d, w <+: v ∧ v ++ [d] <+: S (j+1) ∧
      ¬v ++ [d] <+: S j ∧ (∀ y ∈ v, b+1 < y) ∧
      LiveCross x i time tail a (P (j+1) ++ b :: v) d := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have h := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at h;omega
  obtain ⟨h,late⟩ := chain.residues cut.trace seed pos c
  obtain ⟨L,fix⟩ := fixed
  let M := max (max L B) (offset i time tail h)
  obtain ⟨z,d,big,cross⟩ := cut.late_cross chain (P (M+1)).length
  obtain ⟨j,mj,loc⟩ := blocks.locate cross.stable big
  have leng : StrictMono (fun j => (P j).length) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp [blocks.next j]
  have long : j+1 ≤ (P (j+1)).length := leng.id_le _
  have seen : offset i time tail h ≤ (P j ++ b :: S j).length+1 := by
    rw [← blocks.next j];unfold M at mj;omega
  have bp : 0 < b := Nat.zero_lt_of_lt (chain.stable_high (blocks.stable j) b (by simp))
  rcases loc with ⟨rfl,rfl⟩|⟨v,rfl,part⟩
  · rw [blocks.next j] at cross
    exact (cross.not_marker bp (blocks.high j)).elim
  have diff : ¬v ++ [d] <+: S j := by
    rw [blocks.next j] at cross
    exact cross.outside_copy chain cut.trace seed pos floor (blocks.high j) late seen
  have first := fix j (by unfold M at mj;omega)
  have second := fix (j+1) (by unfold M at mj;omega)
  have before : w <+: v := by
    have sz : w.length ≤ v.length := by
      by_contra! small
      exact diff ((shorter_prefix part second (by simpa using small)).trans first)
    exact shorter_prefix second ((show v <+: v ++ [d] from ⟨_,rfl⟩).trans part) sz
  have high : ∀ y ∈ v, b < y := fun y hy =>
    blocks.high (j+1) y (part.mem (List.mem_append_left _ hy))
  have gt := blocks.high (j+1) d (part.mem (by simp))
  refine ⟨j,by unfold M at mj;omega,v,d,before,part,diff,?_,cross⟩
  intro y hy
  exact lt_of_le_of_ne (high y hy) (fun eq =>
    cross.no_shield gt ⟨a :: P (j+1),v,rfl,eq.symm ▸ hy,high⟩)

/-- The stable limit of the inner high blocks omits the successor
of their marker, without assuming an inner critical trace. -/
theorem Cut.inner_gap (cut : Cut x i r) (chain : TailChain x a time tail)
    (floor : StableFloor tail b c) (blocks : MarkerBlocks tail b N P S)
    (fixed : StablePrefix S w) : ∀ y ∈ w, b+1 < y := by
  obtain ⟨_,_,_,_,pre,_,_,high,_⟩ := cut.inner_cross chain floor blocks fixed 0
  exact fun y hy => high y (pre.mem hy)

theorem StablePrefix.of_subsequence {j : ℕ → ℕ} (st : StablePrefix (S ∘ j) w)
    (anti : Antitone S) (mono : StrictMono j) : StablePrefix S w := by
  obtain ⟨m,fix⟩ := st
  refine ⟨j m,fun l ml => common_prefix (fix m le_rfl) ?_ (anti ml)⟩
  exact (prefix_le (fix (max m l) (le_max_left _ _))).trans
    (anti ((le_max_right _ _).trans (mono.id_le _)))

/-- An infinite second limiting word, with witnesses for every finite
length and height at least two above its own recurrent minimum. -/
theorem Cut.second_limit (cut : Cut x i r) (chain : TailChain x a time tail)
    (rep : RecursDigit tail b) :
    ∃ y, a+1 < y ∧ y ≤ b ∧ ∃ c N, c ≤ N ∧ StableFloor tail y c ∧
      ∃ P S, MarkerBlocks tail y N P S ∧ Antitone S ∧
        (∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (S ∘ j)) ∧
        (∀ L, ∃ w : Word, w.length = L ∧ StablePrefix S w) ∧
        ∀ w, StablePrefix S w → ∀ d ∈ w, y+1 < d := by
  obtain ⟨y,ay,yb,c,N,cn,floor,P,S,blocks,anti,j,mono,down⟩ := cut.inner_descent chain rep
  refine ⟨y,ay,yb,c,N,cn,floor,P,S,blocks,anti,⟨j,mono,down⟩,?_,
    fun _ st => cut.inner_gap chain floor blocks st⟩
  intro L
  obtain ⟨w,len,m,fix⟩ := stable_length down L
  exact ⟨w,len,(show StablePrefix (S ∘ j) w from ⟨m,fix⟩).of_subsequence anti mono⟩

end Googology.Y.One.Spine
