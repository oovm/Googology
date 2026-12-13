import GoogologyProofs.Y.One.SpineShieldTest

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {p w u : Word} {a j q d r : ℕ}

/-- Read through the first replacement.  Its place in the stable
tail is fixed even when the original tip immediately follows the marker. -/
theorem FollowsStream.first_read (f : FollowsStream p tail w)
    (g : Node w) (len : p.length < w.length) :
    ∃ u, w.dropLast = p ++ u ∧ StablePrefix tail (u ++ [digit w 0]) := by
  obtain ⟨u,e,_⟩ := f.align g len 0
  obtain ⟨v,ev,st⟩ := f.align g len 1
  rw [next g.std g.active,e,List.append_assoc] at ev
  rw [zero g.std g.active] at e
  exact ⟨u,e,(List.append_cancel_left ev).symm ▸ st⟩

/-- The bottom parent is in the marked suffix. Its intervening entries
are bounded below by the old tip, not just by the parent's value. -/
theorem split_parent_of_legal (leg : Sequence.Legal w) (e : w.dropLast = p ++ a :: u)
    (small : a < tip w) (edge : (initial w).parent (w.length-1) = some j) :
    p.length ≤ j ∧ ∃ z t : Word, a :: u = z ++ (initial w).value j :: t ∧
      ∀ y ∈ t, tip w ≤ y := by
  have live := (Layer.hit edge).1
  have anc := anchored leg (show w.length = w.length-1+1 by omega)
  have inside : p.length < w.dropLast.length := by rw [e];simp
  have marker : (initial w).value p.length = a := by
    rw [prefix_value_eq (List.dropLast_prefix _) inside,e];simp [initial]
  rw [List.length_dropLast] at inside
  have le : p.length ≤ j := seek_floor inside (anc.pos _ inside.le)
    (marker.trans_lt small) edge
  let k := j-p.length
  have size : j < w.dropLast.length := by rwa [List.length_dropLast]
  have bound : k < (a :: u).length := by rw [e,List.length_append] at size;unfold k;omega
  have val : (initial w).value j = (a :: u)[k] := by
    rw [prefix_value_eq (List.dropLast_prefix _) size,e]
    simp [initial,List.getElem?_append_right le,k,List.getElem?_eq_getElem bound]
  refine ⟨le,(a :: u).take k,(a :: u).drop (k+1),?_,?_⟩
  · rw [val,← List.drop_eq_getElem_cons bound,List.take_append_drop]
  intro y mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_drop] at hi
  have lt : k+1+i < (a :: u).length := by omega
  have ix : p.length+(k+1+i) < w.dropLast.length := by rw [e,List.length_append];omega
  have high : tip w ≤ (initial w).value (p.length+(k+1+i)) := by
    rw [List.length_dropLast] at ix
    by_contra! lower
    have := seek_floor ix (anc.pos _ ix.le) lower edge
    unfold k at this
    omega
  rw [prefix_value_eq (List.dropLast_prefix _) ix,e] at high
  simp only [initial,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt,Option.getD_some] at high
  rw [List.getElem_drop]
  exact high

theorem Node.split_parent (g : Node w) (e : w.dropLast = p ++ a :: u)
    (small : a < tip w) (edge : (initial w).parent (w.length-1) = some j) :
    p.length ≤ j ∧ ∃ z t : Word, a :: u = z ++ (initial w).value j :: t ∧
      ∀ y ∈ t, tip w ≤ y :=
  split_parent_of_legal (legal g.std) e small edge

/-- A first drop of one would leave a permanent successor of the
bottom parent if the original difference were two. -/
theorem ShieldLaw.parent_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream (p ++ [a]) tail w) (g : Node w) (hard : ¬Plain w)
    (len : (p ++ [a]).length < w.length)
    (edge : (initial w).parent (w.length-1) = some j) :
    p.length ≤ j ∧ (initial w).value j + 2 < tip w := by
  obtain ⟨u,e,st⟩ := f.first_read g len
  have eq := g.digit_zero_eq
  have floor := law.floor_gap chain st (digit w 0) (by simp)
  have form : w.dropLast = p ++ a :: u := by simpa using e
  obtain ⟨left,z,t,split,high⟩ := g.split_parent form (by omega) edge
  refine ⟨left,?_⟩
  let b := (initial w).value j
  have low : b < tip w := (Layer.hit edge).2.2
  have ab : a ≤ b := by
    have mem : b ∈ a :: u := by rw [split];simp [b]
    rcases List.mem_cons.mp mem with h|h
    · exact h.ge
    exact (chain.stable_high st _ (List.mem_append_left _ h)).le
  have gt : b + 1 < tip w := by
    refine lt_of_le_of_ne low ?_
    intro unit
    apply hard
    exact ⟨p ++ z,b,t,(Layer.hit edge).2.1,fun _ hy => low.trans_le (high _ hy),
      by rw [word_tip g,form,split,← List.append_assoc,unit]⟩
  change b+2 < tip w
  refine lt_of_le_of_ne gt ?_
  intro two
  have succ : b+1 = digit w 0 := by omega
  have sh : Shield a (u ++ [digit w 0]) b := by
    refine ⟨z,t ++ [digit w 0],?_,by simp [succ],?_⟩
    · rw [← List.cons_append,split,List.append_assoc,List.cons_append]
    exact List.forall_mem_append.mpr ⟨fun _ hy => low.trans_le (high _ hy),by simp;omega⟩
  obtain ⟨v,later,y,mem,small⟩ := law _ _ st sh ab
  rw [List.append_assoc,List.singleton_append] at later
  obtain ⟨q,root,_⟩ := RowScan.active (legal g.std)
    (show w.length = w.length-1+1 by omega) g.active
  have min (i) (lt : 0 < i) : digit w 0 < digit w i := by
    simpa using g.head_strict (h := 0) (i := i) hard root (by simpa)
  have big := f.after_minimum g ((zero g.std g.active).trans e) min later y mem
  omega

/-- At distance two only one diagonal extraction remains possible.
The bottom parent of the tip need not be the final search root. -/
theorem ShieldLaw.profile_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream (p ++ [a]) tail w) (g : Node w) (hard : ¬Plain w)
    (len : (p ++ [a]).length < w.length) (profile : Profile w j d r)
    (lo : j < q) (hi : q < w.length)
    (two : (initial w).value q = (initial w).value j + 2) :
    d = 1 ∧ r = 0 ∧ (initial w).next.value j ≠ 1 := by
  apply (g.profile_two profile hard lo hi two).resolve_left
  rintro ⟨rfl,rfl,one⟩
  obtain ⟨_,_,edge,diff⟩ := profile.row_one one
  exact (law.parent_gap chain f g hard len edge).2.ne diff.symm

/-- The two restrictions hold for every matching source, including
the one carrying the width and the growth estimates in SpacedStream. -/
def ParentLaw (p : Word) (a : ℕ) (tail : ℕ → Word) : Prop :=
  ∀ w, FollowsStream (p ++ [a]) tail w → Node w → ¬Plain w → (p ++ [a]).length < w.length →
    (∀ j, (initial w).parent (w.length-1) = some j →
      p.length ≤ j ∧ (initial w).value j + 2 < tip w) ∧
    ∀ j d r, Profile w j d r → ∀ q, j < q → q < w.length →
      (initial w).value q = (initial w).value j + 2 →
      d = 1 ∧ r = 0 ∧ (initial w).next.value j ≠ 1

theorem ShieldLaw.parent_law (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (p : Word) : ParentLaw p a tail :=
  fun _ f g hard len =>
    ⟨fun _ => law.parent_gap chain f g hard len,
     fun _ _ _ profile _ => law.profile_gap chain f g hard len profile⟩

end Googology.Y.One.Spine
