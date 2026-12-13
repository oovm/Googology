import GoogologyProofs.Y.One.SpineHeadValue

namespace Googology.Y.One.Spine

variable {w v u : Word} {n d i : ℕ} {o : Output}

theorem Node.resolved_min (g : Node w) (len : w.length = n+1)
    (e : resolve (initial w) n d = some o) (lo : n < i) (hi : i < n+d*(n-o.root)) :
    tip w ≤ o.value i ∨ (Plain w ∧ tip w = o.value i + 1) := by
  let m := initial w
  have big : 1 < m.value n := by
    have t := g.active
    unfold Active at t
    rwa [len,Nat.add_sub_cancel] at t
  have hit : RowScan.root w = some o.root := by
    rw [RowScan.root_eq (legal g.std) d,len,Nat.add_sub_cancel,e];rfl
  have bot := g.root_bottom len hit
  have anc := anchored (legal g.std) len
  have ok := correct anc big e
  have last : tip w = m.value n := by rw [tip,len,Nat.add_sub_cancel]
  have down := ok.down (by by_contra! z;rw [Nat.eq_zero_of_le_zero z,zero_mul] at hi;omega)
  rcases bot.head_cases anc big e lo hi with gt|⟨ht,one,out⟩
  · left;rw [last,← down];exact gt
  have root : (m.col n).parent 0 = o.root := by
    rw [resolve,dite_eq_left (show 0 < (m.col n).height by rw [ht];decide),
      ite_eq_left one] at e
    obtain rfl := Option.some.inj e
    simp [One.terminal,m,ht]
  have split := m.split_value n 0 (by rw [ht];decide)
  rw [Nat.zero_add,← ht,m.cap,one,root] at split
  change m.value n = 1 + m.value o.root at split
  have eq : tip w = m.value o.root + 1 := by rw [last,split,Nat.add_comm]
  have ge : o.root ≤ origin n o.root i := by simp [origin,not_lt.mpr lo.le]
  rw [out]
  rcases ge.eq_or_lt with h|h
  · rw [← h]
    exact .inr ⟨g.plain_of_root hit (by rw [len,Nat.add_sub_cancel];exact ok.root) eq,eq⟩
  left
  rw [eq]
  exact g.root_minimum hit h (by rw [len];exact Nat.lt_succ_of_lt (origin_lt ok.root i))

theorem Node.output_min (g : Node w) (e : instruction w d = some v)
    (lo : w.length-1 < i) (hi : i < v.length) :
    tip w ≤ (initial v).value i ∨ (Plain w ∧ tip w = (initial v).value i + 1) := by
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  change (if (initial w).value (w.length-1) = 1 then _ else
    (resolve (initial w) (w.length-1) d).map _) = _ at e
  rw [ite_eq_right (ne_of_gt g.active)] at e
  obtain ⟨o,f,rfl⟩ := Option.map_eq_some_iff.mp e
  simp only [emit,List.length_map,List.length_range] at hi
  simp only [initial,emit,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  exact g.resolved_min len f lo hi

/-- The settled block starts at the old tip minus one. All its
other entries are at least the old tip, except periodic copies. -/
theorem Node.block_min (g : Node w) (step : machine.Step v w) :
    ∃ t : Word, w.dropLast ++ ((tip w-1) :: t) = v.dropLast ∧
      ∀ y ∈ t, tip w ≤ y ∨ (Plain w ∧ tip w = y+1) := by
  obtain ⟨t,e⟩ := g.settle step
  rw [List.append_assoc,List.singleton_append] at e
  refine ⟨t,e,?_⟩
  obtain ⟨⟨d,c⟩,_,_,_,rfl⟩ := step
  rw [List.dropLast_concat] at e
  obtain ⟨z,out,pre,_⟩ := observed g.std g.active d
  intro y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hy
  let k := w.dropLast.length+(a+1)
  have inside : k < (read w d).length := by rw [← e];simp [k,ha]
  have h := g.output_min out.2 (show w.length-1 < k by simp [k]) (inside.trans_le pre.length_le)
  rw [prefix_value_eq pre inside,← e] at h
  simpa [k,initial,List.getElem?_append_right,List.getElem?_eq_getElem ha] using h

theorem Node.block_floor (g : Node w) (step : machine.Step v w)
    (eq : w.dropLast ++ u = v.dropLast) :
    tip w-1 ∈ u ∧ ∀ y ∈ u, tip w-1 ≤ y := by
  obtain ⟨t,e,high⟩ := g.block_min step
  obtain rfl := List.append_cancel_left (eq.trans e.symm)
  refine ⟨by simp,List.forall_mem_cons.mpr ⟨le_rfl,fun y hy => ?_⟩⟩
  rcases high y hy with h|⟨_,h⟩ <;> omega

end Googology.Y.One.Spine
