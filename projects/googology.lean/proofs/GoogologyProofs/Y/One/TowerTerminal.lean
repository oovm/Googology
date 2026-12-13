import GoogologyProofs.Y.One.TowerRows

namespace Googology.Y.One.Tower
open Graft Prime
open BM4 (cell read_tab tab_length)

variable {x : State} {n : ℕ}

theorem terminal_eq (b : Frame) (ctx : Context b.n b.p) (hw : Sequence.Legal (b.p ++ pack b.n b.v (word x))) (l : word x < [1,3])
    (len : (word x).length = n+1) (big : 2 < (src x).value n) (d : ℕ) :
    let a := terminal (src x) n d
    let result := terminal (dst b x) (off b+n) d
    result.root = off b+a.root ∧
      ∀ i, i < n+d*(n-a.root) → result.value (atCol b i) = a.value i + (b.n+1) := by
  let k := off b
  let m := src x
  let t := dst b x
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have one : m.value 0 = 1 := first x
  have a : Anchored m n := anchored (legal x.val.property) len
  have u : 0 < (m.col n).height := a.active le_rfl (lt_trans (by decide : 1 < 2) big)
  have roof : m.roof n = 1 := Graft.roof l n (by omega)
  have lo : 0 < j := nonzero big one u roof
  have lt : j < n := m.backward n _ (by omega)
  have pos := lo.trans lt
  obtain ⟨top,colRef⟩ := summit b l pos (by omega)
  rw [(layout b).pos _ pos] at top colRef
  have par : (t.col (k+n)).parent ((t.col (k+n)).height-1) = k+j := by
    rw [colRef.ht,colRef.par _ (by change (m.col n).height-1 < (m.col n).height;omega),(layout b).pos _ lo]
  have h : Anchored t (k+n) := anchored hw (by rw [size_eq,len];unfold k;omega)
  have tr := terminal_correct (d := d) h (by rw [colRef.ht];exact u) top
  have mr := terminal_correct (d := d) a u roof
  let s := BM4.expand (m.diagram n) d
  let v := BM4.expand (t.diagram (k+n)) d
  let f := fun i => m.roof (origin n j i)
  let g := fun i => t.roof (origin (k+n) (k+j) i)
  have orig (i) : (terminal t (k+n) d).value i = integrate v g i 0 := by
    simp only [terminal,par];rfl
  have same : Layout.Maps (atCol b) (m.diagram n) (t.diagram (k+n)) (n+1) := by
    intro i pi hi
    have le := (layout b).le i
    unfold Layer.diagram
    rw [read_tab hi,read_tab (by omega)]
    exact (summit b l pi (by omega)).2
  have col : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have copy := (layout b).expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [col];omega) (by rw [col]) lo lt d
  have shape : (t.col b.p.length).height = 1 ∧ t.roof b.p.length = 1 := by
    unfold t dst
    unfold pack at hw ⊢
    rw [← List.append_assoc] at hw ⊢
    exact root_shape b.root ctx hw
  have root (i) : integrate v g (atCol b 0) i = integrate s f 0 i + (if i = 0 then b.n+1 else 0) := by
    have id : atCol b 0 = b.p.length := rfl
    rw [id]
    have pre : b.p.length < k+n := by have := nonempty b.root;unfold k off;rw [List.length_append];omega
    cases i with
    | zero =>
      change integrate v g b.p.length 0 = (terminal m n d).value 0 + (b.n+1)
      rw [← orig,tr.before _ pre,mr.before _ pos,one];exact (value b (show 0 < (word x).length by omega)).trans (by rw [show (src x).value 0 = 1 from first x])
    | succ i =>
      have z : (cell s 0).height = 0 := by
        unfold s
        rw [Panel.old pos,Layer.col,Layer.climb,Layer.stop one.le];rfl
      have y : (cell v b.p.length).height = 1 := by
        unfold v
        rw [Panel.old pre];exact (shape).1
      rw [integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega)]
      simp only [g,f,origin,ite_eq_left pre,ite_eq_left pos,Nat.succ_ne_zero,ite_false,Nat.add_zero]
      rw [show t.roof b.p.length = 1 from (shape).2]
      exact (Graft.roof l 0 (by omega)).symm
  have high (i) (pi : 0 < i) (hi : i < n+d*(n-j)) : 1 < integrate s f i 0 := by
    refine terminal_large (m := m) (n := n) a one ?_ big roof d pi hi
    intro w pw hw'
    have act := a.active hw' (x.property.2 _ pw (hw'.trans_lt (by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)))
    exact ⟨act,m.backward _ _ act⟩
  have caps (i) (pi : 0 < i) (_ : i < n+d*(n-j)) : g (atCol b i) = 1 ∧ f i = 1 := by
    have q := origin_lt lt i
    have o : 0 < origin n j i := by unfold origin;split <;> omega
    unfold g f
    have ep : atCol b i = k+i := (layout b).pos i pi
    rw [ep,Offset.source,← (layout b).pos _ o]
    exact ⟨(summit b l o (by omega)).1,Graft.roof l _ (by omega)⟩
  refine ⟨par,fun i hi => ?_⟩
  change (terminal t (k+n) d).value (atCol b i) = _
  rw [orig]
  exact read_eq b copy caps root high hi 0

end Googology.Y.One.Tower
