import GoogologyProofs.Y.One.SpineDepthMap

namespace Googology.Y.One.Spine
open RootSearch

variable {w p u s : Word} {j a k : ℕ} {t : Plan}

/-- The two coordinates come from the successful native search. -/
def Profile (w : Word) (j d r : ℕ) : Prop :=
  ∃ t : Plan, search (initial w) (w.length-1) = some t ∧ t.root (w.length-1) = j ∧
    t.depth = d ∧ terminalRow (w.length-1) t = r

variable {d r : ℕ}

theorem Profile.hit (g : Sequence.Legal w) (h : Profile w j d r) : RowScan.root w = some j := by
  obtain ⟨t,e,id,_,_⟩ := h
  rw [RowScan.root_eq g 0,RootSearch.root,e,Option.map_some,id]

theorem Node.profile (g : Node w) (hit : RowScan.root w = some j) :
    ∃ d r, Profile w j d r := by
  rw [RowScan.root_eq (legal g.std) 0,RootSearch.root] at hit
  obtain ⟨t,e,id⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨_,_,t,e,id,rfl,rfl⟩

theorem Profile.shorten (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y) (high : ∀ y ∈ s, a ≤ y)
    (pne : p ≠ []) (g : Node (p ++ u ++ a :: s)) (lt : j < p.length)
    (h : Profile (p ++ u ++ a :: s) j d r) :
    Sequence.Legal (p ++ a :: s) ∧ Profile (p ++ a :: s) j d r := by
  let w := p ++ a :: s
  let n := w.length-1
  have len : w.length = n+1 := by simp [n,w];omega
  have le : p.length ≤ n := by simp [n,w]
  have len' : (p ++ u ++ a :: s).length-1 = Insert.move p.length u.length n := by
    rw [Insert.after _ le]
    simp only [w,List.length_append,List.length_cons] at len ⊢
    omega
  have pair := Insert.weak_aligned p pos high ins
  have long := legal g.std
  have short : Sequence.Legal w := by
    refine ⟨fun y hy => long.1 y ?_,.inr ?_⟩
    · rcases List.mem_append.mp hy with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · have head := long.2.resolve_left (by simp)
      cases p with
      | nil => contradiction
      | cons b p => exact head
  have live := g.active
  rw [Active,len',pair.val] at live
  obtain ⟨q,e,_⟩ := RootSearch.active short len live
  obtain ⟨t,f,id,hd,hr⟩ := h
  rw [len'] at f id hr
  obtain ⟨root,depth,row⟩ := pair.plan e f
  have same : q.root n = j := (Insert.mono p.length u.length).injective
    (root.symm.trans (id.trans (Insert.before _ lt).symm))
  exact ⟨short,q,e,same,depth.symm.trans hd,row.symm.trans hr⟩

theorem Profile.next_bound (legal : Sequence.Legal w) (h : Profile w j d r)
    (lt : j+1 < w.length) (rise : (initial w).value j < (initial w).value (j+1)) :
    (initial w).value j + d + r + 1 ≤ (initial w).value (j+1) := by
  obtain ⟨t,e,id,rfl,rfl⟩ := h
  have anc := anchored legal (show w.length = w.length-1+1 by omega)
  have pos := anc.pos j (by omega)
  have edge : (initial w).parent (j+1) = some j := by
    have prior : (initial w).prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,prior,dite_eq_left (by omega),ite_eq_left ⟨pos,rise⟩]
  exact adjacent_budget (RowScan.initial_first w legal) anc e id edge

/-- Every column strictly to the right, even a column which is not
on the search chain, bounds the combined extraction and terminal cost. -/
theorem Node.profile_bound (g : Node w) (h : Profile w j d r)
    (lo : j < k) (hi : k < w.length) :
    (initial w).value j + d + r + 1 ≤ (initial w).value k := by
  let p := w.take (j+1)
  let v := w.drop (j+1)
  have len : p.length = j+1 := by simp [p,Nat.min_eq_left (by omega : j+1 ≤ w.length)]
  have eq : w = p ++ v := (List.take_append_drop (j+1) w).symm
  have mem : w[k] ∈ v := by
    have l : k-(j+1) < v.length := by simp [v];omega
    have h := List.getElem_mem (l := v) l
    simpa [v,List.getElem_drop,Nat.add_sub_of_le lo] using h
  obtain ⟨u,s,b,form,le,bound⟩ := suffix_minimum _ mem
  have full : w = p ++ u ++ b :: s := by rw [List.append_assoc,← form];exact eq
  have pos := (legal g.std).1 b (by rw [full];simp)
  rw [form,List.forall_mem_append,List.forall_mem_cons] at bound
  have lt : j < p.length := by omega
  have gt : (initial w).value j < b := by
    have ix : (p ++ u).length < w.length := by rw [full];simp
    have a := g.root_minimum (h.hit (legal g.std))
      (by simp [len];omega : j < (p ++ u).length) ix
    rw [full] at a ⊢
    simpa [initial] using a
  have long : Node (p ++ u ++ b :: s) := full ▸ g
  have hp : Profile (p ++ u ++ b :: s) j d r := full ▸ h
  obtain ⟨legal,short⟩ := hp.shorten pos bound.1 bound.2.2 (by intro z;rw [z] at lt;simp at lt)
    long lt
  have same : (initial (p ++ b :: s)).value j = (initial w).value j := by
    rw [prefix_value_eq (show p <+: p ++ b :: s from ⟨_,rfl⟩) lt,
      prefix_value_eq (show p <+: w from ⟨_,eq.symm⟩) lt]
  have val : (initial (p ++ b :: s)).value (j+1) = b := by rw [← len];simp [initial]
  have charge := short.next_bound legal (by simp [len]) (by rw [same,val];exact gt)
  rw [same,val] at charge
  simpa [initial,List.getElem?_eq_getElem hi] using charge.trans le

end Googology.Y.One.Spine
