import GoogologyProofs.Y.One.SpineTailDigit

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {i r : ℕ → ℕ} {a n k l b d : ℕ} {p u w : Word}

/-- Search for the first digit that an old context cannot generate.
Both digits in the inequality are native VM reads. -/
def Cross (w v u : Word) (p : Word) (a b : ℕ) : Prop :=
  ∃ j > 0, read w j = p ++ u ∧ read v (u.length+1) = v.dropLast ++ a :: u ∧
    digit w j < b ∧ digit v (u.length+1) = b

theorem Cut.cross (c : Cut x i r) (chain : TailChain x a time tail)
    (pos : 0 < a) (h : Ceiling p tail k w) (kl : k ≤ l)
    (pre : u ++ [b] <+: tail l) (ok : Standard (p ++ u))
    (bad : ¬Standard (p ++ u ++ [b])) :
    Cross w (x (time l)) u p a b := by
  obtain ⟨q,form,high⟩ := chain.visits l
  have big := high b (pre.mem (by simp))
  obtain ⟨j,jp,eq,lt⟩ := h.rejected_digit chain.falls kl pre ok bad (by omega)
  have node := (c.critical (time l)).toNode
  rw [form] at node ⊢
  obtain ⟨head,val⟩ := floor_digit node pos high pre
  exact ⟨j,jp,eq,by rw [List.dropLast_concat];exact head,lt,val⟩

theorem Ceiling.gap (h : Ceiling p tail k w) : ConeGap p tail k :=
  fun l kl y sy le => h.least l kl y sy (le.trans_lt h.above)

theorem Overflow.exact_digit (o : Overflow p tail l u b d)
    (g : Standard w) (active : Active w) (j : ℕ) (jp : 0 < j)
    (e : read w j = p ++ u) : digit w j = d := by
  have valid := o.valid
  rw [← e] at valid
  apply le_antisymm _ (maximal g active jp valid)
  apply o.maximum
  rw [← e,← next g active]
  exact standard g active _

/-- The first disagreement either stays in the same place forever or
moves past every finite position along a single, fixed native stream. -/
def Crossing (x : ℕ → Word) (time : ℕ → ℕ) (tail : ℕ → Word) (p : Word) (a : ℕ) : Prop :=
  ∃ w : Word, Standard w ∧ Active w ∧
    ((∃ u b m, Barrier p tail u b m ∧ ∀ l ≥ m, Cross w (x (time l)) u p a b) ∨
     (FollowsStream p tail w ∧ ∀ size : ℕ, ∃ m, ∀ l ≥ m,
      ∃ u b d, size ≤ u.length ∧ Overflow p tail l u b d ∧ Cross w (x (time l)) u p a b))

theorem Cut.crossing (c : Cut x i r) (chain : TailChain x a time tail)
    (pos : 0 < a) (ready : Ready (p ++ tail n)) : Crossing x time tail p a := by
  have std := prefix_standard ready.choose (show p <+: p ++ tail n from ⟨_,rfl⟩)
  obtain ⟨k,_,w,h⟩ := chain.ceiling ready
  refine ⟨w,h.ready.choose,h.active,?_⟩
  rcases chain.barrier_or_prefixes std with ⟨u,b,m,bar⟩|good
  · left
    refine ⟨u,b,max k m,⟨bar.valid,bar.ceiling,fun l ml => bar.fixed l (by omega)⟩,
      fun l ll => c.cross chain pos h (by omega : k ≤ l) (bar.fixed l (by omega)) bar.valid ?_⟩
    exact fun s => (lt_irrefl b) (bar.ceiling b s)
  right
  refine ⟨(h.follows_iff chain.falls).mpr good,fun size => ?_⟩
  obtain ⟨m,km,all⟩ := chain.moving h.gap std good size
  refine ⟨m,fun l ml => ?_⟩
  obtain ⟨v,b,d,large,o⟩ := all l ml
  have sv := prefix_standard o.valid (show p ++ v <+: p ++ v ++ [d] from ⟨_,rfl⟩)
  exact ⟨v,b,d,large,o,c.cross chain pos h (km.trans ml) o.actual sv
    (fun s => o.smaller.not_ge (o.maximum _ s))⟩

end Googology.Y.One.Spine
