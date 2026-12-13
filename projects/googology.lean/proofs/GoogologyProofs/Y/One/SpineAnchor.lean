import GoogologyProofs.Y.One.SpineRecurrence

namespace Googology.Y.One.Spine

variable {p s w : Word} {a j : ℕ}

/-- At the maximal supported level a, the last occurrence of a-1
is followed only by values strictly above a. -/
theorem anchor_form (g : Node w) (f : frontier w.dropLast = a)
    (one : [1] <+: w.dropLast) :
    ∃ p s : Word, w.dropLast = p ++ (a-1) :: s ∧ (∀ y ∈ s, a < y) ∧
      (p = [] ∨ Chain p (a-1)) := by
  have ne : w.dropLast ≠ [] := by intro e;rw [e] at one;simp at one
  have h := single_prefix g.single ne (List.dropLast_prefix w)
  have ch := frontier_chain h
  rw [f] at ch
  generalize eq : w.dropLast = v at f h ch one ⊢
  cases ch with
  | base =>
    obtain ⟨s,rfl⟩ := one
    refine ⟨[],s,rfl,?_,.inl rfl⟩
    have high : ∀ y ∈ s, 2 ≤ y := by
      intro y mem
      obtain ⟨k,l,rfl⟩ := List.mem_iff_getElem.mp mem
      have b := h.2 (k+1) (by omega) (by simp;omega)
      change 1 < s[k]
      simpa [initial,List.getElem?_eq_getElem l] using b
    intro y mem
    apply lt_of_le_of_ne (high y mem)
    rintro rfl
    exact (fold_rise high mem).ne f.symm
  | @step p b s prev hi =>
    refine ⟨p,s,rfl,?_,.inr prev⟩
    rw [frontier_append prev.single.1,List.foldl_cons,advance,ite_eq_left prev.le_frontier] at f
    intro y mem
    apply lt_of_le_of_ne (hi y mem)
    intro e
    exact (fold_rise (a := b+1) hi (e.symm ▸ mem)).ne f.symm

theorem anchor_lower (g : Node w) (form : w.dropLast = p ++ a :: s) (ch : Chain p a)
    (hi : ∀ y ∈ s, a < y) (big : a+1 < tip w) (hit : RowScan.root w = some j) :
    p.length ≤ j := by
  have live : p.length < w.length-1 := by rw [← List.length_dropLast,form];simp
  have sub : p ++ a :: s <+: w := by rw [← form];exact List.dropLast_prefix _
  have pre : p ++ [a] <+: w := (show p ++ [a] <+: p ++ a :: s from ⟨s,by simp⟩).trans sub
  have val : (initial w).value p.length = a := by
    rw [prefix_value_eq pre (by simp)];simp [initial]
  have b : Boundary w p.length := by
    refine ⟨by omega,?_,?_⟩
    · rw [prefix_difference pre (by simp)];exact ch.unit (prefix_standard g.std pre)
    intro k l u
    rw [val]
    by_cases z : k = w.length-1
    · rw [z];exact lt_trans (Nat.lt_succ_self _) big
    have inside : k < (p ++ a :: s).length := by rw [← form,List.length_dropLast];omega
    rw [prefix_value_eq sub inside]
    exact Insert.above hi l inside
  have len : w.length = w.length-1+1 := by omega
  obtain ⟨o,e,_⟩ := resolve_ok 0 (anchored (legal g.std) len) g.active
  rw [RowScan.root_eq (legal g.std) 0,e,Option.map_some] at hit
  rw [← Option.some.inj hit]
  exact Insert.root b (legal g.std) len live (by rw [val];exact big) e

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m k : ℕ}

theorem Cut.anchor_hit (c : Cut x i r) (h : Missing x a m)
    (form : (x m).dropLast = p ++ (a-1) :: s) (hi : ∀ y ∈ s, a < y)
    (ch : p = [] ∨ Chain p (a-1))
    (seen : ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ a+1 ∈ t)
    (le : m ≤ k) (hit : RowScan.root (x k) = some j) (lt : j < (x m).dropLast.length) :
    j = p.length := by
  obtain ⟨v,e,bound⟩ := h.floor.extend le
  obtain ⟨w,f,mem⟩ := seen
  obtain rfl := List.append_cancel_left (e.trans f.symm)
  obtain ⟨u,t,rfl,_⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  rw [form] at e lt
  have g := (c.critical k).toNode
  have top := (h k le).2.1
  have low : p.length ≤ j := by
    rcases ch with rfl|ch
    · simp
    rw [List.append_assoc,List.cons_append] at e
    exact anchor_lower g e.symm ch (List.forall_mem_append.mpr
      ⟨fun y hy => by have := hi y hy;omega,List.forall_mem_append.mpr
        ⟨fun y hy => by have := bound.1 y hy;omega,List.forall_mem_cons.mpr
          ⟨by omega,fun y hy => by have := bound.2.2 y hy;omega⟩⟩⟩) (by omega) hit
  let q := p ++ [a-1]
  have eq : x k = q ++ (s ++ u) ++ (a+1) :: (t ++ [tip (x k)]) := by
    have id := word_tip g
    rw [← e] at id
    simpa [q] using id
  have big : ∀ y ∈ t ++ [tip (x k)], a+1 ≤ y :=
    List.forall_mem_append.mpr ⟨bound.2.2,by simpa using top.le⟩
  have ins : ∀ y ∈ s ++ u, a+1 ≤ y := List.forall_mem_append.mpr ⟨hi,bound.1⟩
  have len : j < (q ++ (s ++ u)).length := by simp [q] at lt ⊢;omega
  rw [eq] at g hit
  have upper := root_gap (Nat.succ_pos a) ins big (by simp [q]) g hit len
  simp only [q,List.length_append,List.length_singleton] at upper
  omega

/-- Every return to the minimum pending digit after its first appearance
forces a later visit to exactly the last supported anchor. -/
theorem Cut.anchor_recurrence (c : Cut x i r) (h : Missing x a m)
    (many : Often (fun k => tip (x k) = a+2)) :
    ∃ p s : Word, (x m).dropLast = p ++ (a-1) :: s ∧ (∀ y ∈ s, a < y) ∧
      Often (fun k => RowScan.root (x k) = some p.length) := by
  obtain ⟨n,z⟩ := c.seed
  have one : [1] <+: (x m).dropLast := by
    have pre := c.trace.keep z (Nat.zero_le m)
    rw [z] at pre
    exact pre
  obtain ⟨p,s,form,high,ch⟩ := anchor_form (c.critical m).toNode (h _ le_rfl).1 one
  obtain ⟨j,lt,often⟩ := c.recurrent_root (Nat.succ_pos a) h.floor many
  obtain ⟨l,lo,low⟩ := many m
  obtain ⟨k,le,hit⟩ := often (l+1)
  have fixed := (c.critical l).toNode.settle (c.trace.step l)
  rw [low,show a+2-1 = a+1 by omega] at fixed
  obtain ⟨u,eu⟩ := c.trace.keep z lo
  obtain ⟨v,ev⟩ := fixed.trans (c.trace.keep z le)
  have seen : ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ a+1 ∈ t :=
    ⟨u ++ [a+1] ++ v,by rw [← List.append_assoc,← List.append_assoc,eu,ev],by simp⟩
  have id := c.anchor_hit h form high ch seen (by omega) hit lt
  exact ⟨p,s,form,high,by rwa [← id]⟩

end Googology.Y.One.Spine
