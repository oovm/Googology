import GoogologyProofs.Y.One.PanelFill

namespace Googology.Y.One.Panel
open Graft Prime
open BM4 (cell read_tab tab_length)

variable {x : State} {n : ℕ} {p : List ℕ}

theorem size_eq (p : List ℕ) (x : State) : (p ++ pack (word x)).length = off p + (word x).length := by
  have := size x
  simp [pack,off];omega

theorem root_shape (hw : Sequence.Legal (p ++ pack (word x))) :
    ((dst p x).col p.length).height = 1 ∧ (dst p x).roof p.length = 1 := by
  have a : Anchored (dst p x) (off p + gap x) :=
    anchored hw (by rw [size_eq,size x];omega)
  have v := at_root p x
  obtain ⟨j,e⟩ := seek_hit a (i := p.length) (z := 2) (by unfold off;omega) (by decide) v.ge
  have h := Layer.seek_spec e
  have g : (dst p x).parent p.length = some j := by rw [Layer.parent,v,e]
  have t := Period.tip g (by omega)
  exact ⟨t.1,t.2.2⟩

theorem terminal_eq (hw : Sequence.Legal (p ++ pack (word x))) (l : word x < [1,3])
    (len : (word x).length = n+1) (big : 2 < (src x).value n) (d : ℕ) :
    let a := terminal (src x) n d
    let b := terminal (dst p x) (off p+n) d
    b.root = off p+a.root ∧
      ∀ i, i < n+d*(n-a.root) → b.value (atCol (off p) i) = a.value i + 1 := by
  let k := off p
  let m := src x
  let t := dst p x
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have one : m.value 0 = 1 := first x
  have a : Anchored m n := anchored (legal x.val.property) len
  have u : 0 < (m.col n).height := a.active le_rfl (lt_trans (by decide : 1 < 2) big)
  have roof : m.roof n = 1 := Graft.roof l n (by omega)
  have lo : 0 < j := nonzero big one u roof
  have lt : j < n := m.backward n _ (by omega)
  have pos := lo.trans lt
  obtain ⟨top,b⟩ := summit p l pos (by omega)
  rw [(layout k).pos _ pos] at top b
  have par : (t.col (k+n)).parent ((t.col (k+n)).height-1) = k+j := by
    rw [b.ht,b.par _ (by change (m.col n).height-1 < (m.col n).height;omega),(layout k).pos _ lo]
  have h : Anchored t (k+n) := anchored hw (by rw [size_eq,len];unfold k;omega)
  have tr := terminal_correct (d := d) h (by rw [b.ht];exact u) top
  have mr := terminal_correct (d := d) a u roof
  let s := BM4.expand (m.diagram n) d
  let v := BM4.expand (t.diagram (k+n)) d
  let f := fun i => m.roof (origin n j i)
  let g := fun i => t.roof (origin (k+n) (k+j) i)
  have orig (i) : (terminal t (k+n) d).value i = integrate v g i 0 := by
    simp only [terminal,par];rfl
  have same : Layout.Maps (atCol k) (m.diagram n) (t.diagram (k+n)) (n+1) := by
    intro i pi hi
    have le := (layout k).le i
    unfold Layer.diagram
    rw [read_tab hi,read_tab (by omega)]
    exact (summit p l pi (by omega)).2
  have col : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have copy := (layout k).expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [col];omega) (by rw [col]) lo lt d
  have root (i) : integrate v g (atCol k 0) i = integrate s f 0 i + (if i = 0 then 1 else 0) := by
    have id : atCol k 0 = p.length := rfl
    rw [id]
    have pre : p.length < k+n := by unfold k off;omega
    cases i with
    | zero =>
      change integrate v g p.length 0 = (terminal m n d).value 0 + 1
      rw [← orig,tr.before _ pre,mr.before _ pos,one];exact at_root p x
    | succ i =>
      have z : (cell s 0).height = 0 := by
        unfold s
        rw [old pos,Layer.col,Layer.climb,Layer.stop one.le];rfl
      have y : (cell v p.length).height = 1 := by
        unfold v
        rw [old pre];exact (root_shape hw).1
      rw [integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega)]
      simp only [g,f,origin,ite_eq_left pre,ite_eq_left pos,Nat.succ_ne_zero,ite_false,Nat.add_zero]
      rw [show t.roof p.length = 1 from (root_shape hw).2]
      exact (Graft.roof l 0 (by omega)).symm
  have high (i) (pi : 0 < i) (hi : i < n+d*(n-j)) : 1 < integrate s f i 0 := by
    refine terminal_large (m := m) (n := n) a one ?_ big roof d pi hi
    intro w pw hw'
    have act := a.active hw' (x.property.2 _ pw (hw'.trans_lt (by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)))
    exact ⟨act,m.backward _ _ act⟩
  have caps (i) (pi : 0 < i) (_ : i < n+d*(n-j)) : g (atCol k i) = 1 ∧ f i = 1 := by
    have q := origin_lt lt i
    have o : 0 < origin n j i := by unfold origin;split <;> omega
    unfold g f
    rw [origin_at lo pi]
    exact ⟨(summit p l o (by omega)).1,Graft.roof l _ (by omega)⟩
  refine ⟨par,fun i hi => ?_⟩
  change (terminal t (k+n) d).value (atCol k i) = _
  rw [orig]
  exact read_eq copy caps root high hi 0

end Googology.Y.One.Panel
