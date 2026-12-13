import GoogologyProofs.Y.One.SpineSeamCell

namespace Googology.Y.One.Spine
open BM4

variable {w : Word} {q : ℕ}

/-- The second head uses the translated bottom parent of the tip.
In particular it translates the lowered digit, not the original tip. -/
theorem Node.second_head (g : Node w) (plan : Profile w q 0 1)
    (unit : (initial w).next.value q = 1) :
    digit w (w.length-1-q) + (initial w).value q = tip w - 1 + (tip w - 1) := by
  let n := w.length-1
  let m := initial w
  let W := n-q
  obtain ⟨p,left,edge,diff⟩ := plan.row_one unit
  have pn : p < n := (Layer.hit edge).1
  have qn : q < n := left.trans_lt pn
  obtain ⟨ht,root,one⟩ := plan.direct
  have qh : (m.col q).height = 1 := by
    have le := m.parent_height n 1 (by rw [ht];decide)
    rw [root] at le
    by_contra ne
    have e : m.next.parent q = some ((m.col q).parent 1) := m.edge q 1 (by omega)
    rw [Layer.stop unit.le] at e
    contradiction
  have cap : m.roof q = 1 := by rw [← m.cap,qh];exact unit
  have par : (m.col n).parent 0 = p :=
    Option.some.inj ((m.edge n 0 (by rw [ht];decide)).symm.trans edge)
  let s := m.diagram n
  have atCol (i) (hi : i ≤ n) : cell s i = m.col i := read_tab (by omega)
  obtain ⟨high,base⟩ := second_cell (s := s) (n := n) (p := p) (tab_length _ _) qn
    (by rw [atCol n le_rfl];exact ht) (by rw [atCol n le_rfl];exact root)
    (by rw [atCol q qn.le,qh]) (by rw [atCol n le_rfl,par]) left
  let out := One.terminal m n 2
  have run : resolve m n 2 = some out := by
    rw [resolve,dite_eq_left (by rw [ht];decide),ite_eq_left one]
  have addr : out.root = q := by simp [out,One.terminal,m,n,ht,root]
  have size : w.length = n+1 := by unfold n at *;omega
  have step : out.value (n+W) = 1 + out.value (p+W) := by
    let f := fun i => m.roof (origin n q i)
    have val (i) : out.value i = integrate (BM4.expand s 2) f i 0 := by
      change integrate _ (fun l => m.roof (origin n out.root l)) i 0 = _
      rw [addr]
    have start : f (n+W) = 1 := by simp [f,origin,W,cap]
    rw [val,val,integrate,dite_eq_left ⟨by rw [high];decide,by rw [base];omega⟩,
      base,integrate,dite_eq_right (by rw [high];omega),start]
  have earlier := g.translated_digit (i := p-q) plan unit (by change p-q < n-q;omega)
  rw [Nat.add_sub_of_le left,g.read_resolved size run (by rw [addr];omega),
    show n+(p-q) = p+W by unfold W;omega] at earlier
  change digit w W + _ = _
  rw [g.read_resolved size run (by rw [addr];unfold W;omega),step]
  omega

end Googology.Y.One.Spine
