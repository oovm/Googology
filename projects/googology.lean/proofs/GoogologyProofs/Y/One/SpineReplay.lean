import GoogologyProofs.Y.One.SpinePrune
import GoogologyProofs.Y.One.RowRoot

namespace Googology.Y.One.Spine.Insert

variable {p u s w : Word} {a i j n k d : ℕ} {m t : Layer}

theorem weak_aligned (p : Word) (pos : 0 < a) (h : ∀ x ∈ s, a ≤ x)
    (ins : ∀ x ∈ u, a ≤ x) :
    Pair p.length u.length (initial (p ++ a :: s)) (initial (p ++ u ++ a :: s)) := by
  refine ⟨value _ _ _,fun i => ?_⟩
  rw [Layer.parent,Layer.parent,value]
  rcases lt_trichotomy i p.length with l|eq|gt
  · rw [fixed l.le,before _ l,List.append_assoc,
      prefix_seek_eq (show p <+: p ++ (u ++ a :: s) from ⟨_,rfl⟩) l,
      prefix_seek_eq (show p <+: p ++ a :: s from ⟨_,rfl⟩) l]
  · subst i
    rw [fixed le_rfl,after _ le_rfl,show u.length+p.length = (p ++ u).length by simp [Nat.add_comm],
      show (initial (p ++ a :: s)).value p.length = a by simp [initial],skip ins]
  by_cases inside : i < (p ++ a :: s).length
  · let r := i-p.length
    have rid : p.length+r = i := Nat.add_sub_of_le gt.le
    have hi : r < (a :: s).length := by rw [List.length_append] at inside;omega
    have high := List.forall_mem_cons.mpr (And.intro (le_refl a) h)
    have ge : a ≤ (initial (p ++ a :: s)).value i := by
      simpa only [initial,List.getElem?_append_right gt.le,List.getElem?_eq_getElem hi,
        Option.getD_some,r] using (high _ (List.getElem_mem hi) : a ≤ (a :: s)[r])
    rcases ge.eq_or_lt with eq|lt
    · let v := (a :: s).take r
      let y := (a :: s).drop r
      have he : ∀ b ∈ v, a ≤ b := fun b hb => high b (List.mem_of_mem_take hb)
      have he' : ∀ b ∈ u ++ v, a ≤ b := List.forall_mem_append.mpr ⟨ins,he⟩
      have vs : v ++ y = a :: s := List.take_append_drop _ _
      have sl : (p ++ v).length = i := by
        rw [List.length_append,show v.length = r by unfold v;rw [List.length_take,min_eq_left hi.le],rid]
      have ll : (p ++ (u ++ v)).length = u.length+i := by
        rw [List.length_append] at sl
        simp only [List.length_append];omega
      have small := skip (p := p) he y
      have big := skip (p := p) he' y
      rw [sl,List.append_assoc,vs] at small
      rw [ll,← List.append_assoc p u v,List.append_assoc (p ++ u),vs] at big
      rw [← eq,after _ gt.le,big,small,fixed le_rfl]
    exact search p u s gt pos lt
  have sm : (initial (p ++ a :: s)).value i ≤ 1 := by
    simp [initial,List.getElem?_eq_none (not_lt.mp inside)]
  have sm' := (value p u (a :: s) i).trans_le sm
  rw [← Layer.parent,← value p u (a :: s) i,← Layer.parent,Layer.stop sm,Layer.stop sm']
  rfl

/-- The selected root commutes with insertion even when it lies
strictly to the left and the output itself need not commute. -/
theorem Pair.root_map {m t : Layer} {c : ℕ} {o q : Output} (pair : Pair c k m t) (le : c ≤ n)
    (e : resolve m n d = some o) (f : resolve t (k+n) d = some q) :
    q.root = move c k o.root := by
  have h := pair.summit n
  rw [after _ le] at h
  rw [resolve] at e f
  split at e
  next active =>
    rw [dite_eq_left (by rw [h.2.ht];exact active),h.1] at f
    split at e
    next one =>
      rw [ite_eq_left one] at f
      obtain rfl := Option.some.inj e
      obtain rfl := Option.some.inj f
      simp only [terminal,h.2.ht]
      exact h.2.par _ (by omega)
    next ne =>
      rw [ite_eq_right ne] at f
      obtain ⟨o',a,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨q',b,rfl⟩ := Option.map_eq_some_iff.mp f
      exact Pair.root_map (o := o') (q := q') (pair_extract pair) le a b
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

theorem replay (pos : 0 < a) (high : ∀ x ∈ s, a ≤ x) (ins : ∀ x ∈ u, a ≤ x)
    (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s)) (ne : s ≠ [])
    (safe : ∀ j, RowScan.root (p ++ u ++ a :: s) = some j → p.length ≤ j)
    (d : ℕ) :
    ∃ v : Word, read (p ++ a :: s) d = p ++ a :: v ∧
      read (p ++ u ++ a :: s) d = p ++ u ++ a :: v := by
  let w := p ++ a :: s
  let y := p ++ u ++ a :: s
  let n := w.length-1
  have len : w.length = n+1 := by simp [n,w];omega
  have lt : p.length < n := by
    have := List.length_pos_iff.mpr ne
    simp [n,w];omega
  have len' : y.length = u.length+n+1 := by
    simp only [w,y,List.length_append,List.length_cons] at len ⊢
    omega
  have live : 1 < (initial w).value n := g.active
  have live' : 1 < (initial y).value (u.length+n) := by
    have t : 1 < (initial y).value (y.length-1) := h.active
    rwa [len',Nat.add_sub_cancel] at t
  have anc := anchored (legal g.std) len
  obtain ⟨o,e,b⟩ := resolve_ok d anc live
  obtain ⟨q,f,_⟩ := resolve_ok d (anchored (legal h.std) len') live'
  have pair := weak_aligned p pos high ins
  have root := pair.root_map lt.le e f
  have lo : p.length ≤ o.root := by
    have hit : RowScan.root y = some q.root := by
      rw [RowScan.root_eq (legal h.std) d,len',Nat.add_sub_cancel,f,Option.map_some]
    have bound := safe _ hit
    by_contra! bad
    rw [root,before _ bad] at bound
    omega
  obtain ⟨q',f',r,vals⟩ := pair_resolve pair anc e lo b
  obtain rfl := Option.some.inj (f'.symm.trans f)
  have out : instruction w d = some (emit n d o) := by
    unfold instruction
    rw [len,Nat.add_sub_cancel,ite_eq_right (show w[n]?.getD 1 ≠ 1 from ne_of_gt live),e]
    rfl
  have out' : instruction y d = some (emit (u.length+n) d q') := by
    unfold instruction
    rw [len',Nat.add_sub_cancel,ite_eq_right (show y[u.length+n]?.getD 1 ≠ 1 from ne_of_gt live'),f']
    rfl
  have sub : p ++ [a] <+: read w d := by
    have keep := nested g.std g.active (Nat.zero_le d)
    rw [zero g.std g.active] at keep
    apply List.IsPrefix.trans _ keep
    have ss : s = s.dropLast ++ [s.getLast ne] := (List.dropLast_append_getLast ne).symm
    conv_rhs => rw [ss,← List.cons_append,← List.append_assoc,List.dropLast_concat]
    exact ⟨s.dropLast,by simp⟩
  obtain ⟨v,eq⟩ := sub
  have short : read w d = p ++ a :: v := by rw [← eq];simp
  refine ⟨v,short,?_⟩
  have lenV := length g.std g.active d
  rw [short] at lenV
  have long := length h.std h.active d
  change (read y d).length = y.length-1+d at long
  change (read y d) = _
  have old := (correct (anchored (legal h.std) len') live' f').before
  have width := enough g.std g.active out
  change w.length-1+d ≤ (emit n d o).length at width
  simp only [emit,List.length_map,List.length_range,len,Nat.add_sub_cancel] at width
  have part : read w d <+: emit n d o := by simp only [read,out,Option.getD_some];exact List.take_prefix _ _
  have part' : read y d <+: emit (u.length+n) d q' := by
    simp only [read,out',Option.getD_some];exact List.take_prefix _ _
  rw [short] at part
  rw [len',Nat.add_sub_cancel] at long
  change (p ++ a :: v).length = w.length-1+d at lenV
  rw [len,Nat.add_sub_cancel] at lenV
  apply List.ext_getElem
  · simp only [List.length_append,List.length_cons] at lenV ⊢;omega
  intro i hi hj
  have obs {l : Word} {z : Output} {m r : ℕ} (pre : l <+: emit m d z) (inL : r < l.length) :
      l[r] = z.value r := by
    have f := List.prefix_iff_getElem?.mp pre r inL
    rw [List.getElem?_eq_getElem (inL.trans_le pre.length_le)] at f
    simp only [emit,List.getElem_map,List.getElem_range] at f
    exact (Option.some.inj f).symm
  rw [obs part' hi]
  by_cases low : i < (p ++ u).length
  · rw [old i (by simp at low;omega),List.getElem_append_left low]
    simp only [initial,List.getElem?_append_left low,List.getElem?_eq_getElem low,Option.getD_some]
  have bound : p.length ≤ i-u.length := by simp at low;omega
  have k : i-u.length < (p ++ a :: v).length := by simp at low;omega
  have t := vals (i-u.length) (by omega)
  rw [after _ bound,show u.length+(i-u.length) = i by simp at low;omega] at t
  rw [t,← obs part k,List.getElem_append_right bound,List.getElem_append_right (le_of_not_gt low)]
  simp only [List.length_append]
  congr 1; omega

end Googology.Y.One.Spine.Insert
