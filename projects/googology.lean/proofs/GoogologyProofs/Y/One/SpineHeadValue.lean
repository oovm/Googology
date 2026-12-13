import GoogologyProofs.Y.One.SpineHeadEdge

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {o : Output} {n j r d i : ℕ}

theorem Bottom.splice_head (g : Bottom m j n) (anc : Anchored m n)
    (ht : (m.col n).height = r+1) (p : (m.col n).parent r = j) (up : 0 < r)
    (lo : n < i) (hi : i < n+d*(n-j)) :
    (One.terminal m n d).value n < (One.terminal m n d).value i := by
  let s := m.diagram n
  let f := fun k => m.roof (origin n j k)
  have lt : j < n := p ▸ m.backward n r (by omega)
  have c (a) (h : a ≤ n) : cell s a = m.col a := read_tab (by omega)
  have len : s.length = n+1 := tab_length _ _
  have z : (cell s n).height = r+1 := by rw [c n le_rfl,ht]
  have root : (cell s n).parent r = j := by rw [c n le_rfl,p]
  have length := copy_length len z root lt d
  have edge (a) (u : n < a) (h : a < (BM4.expand s d).length) :
      Within n (cell (BM4.expand s d) a) a :=
    after_splice len z root lt up (fun x hx ub => by rw [c x ub];exact g hx ub)
      u (by rwa [length] at h)
  have pos : ∀ a, a < (BM4.expand s d).length → 0 < f a :=
    fun a _ => (m.climb_le _).2.2 (anc.pos _ (origin_lt lt a).le)
  simp only [One.terminal,ht,Nat.add_sub_cancel,p]
  exact integrate_above pos edge lo (by rwa [length])

theorem Bottom.rebuilt_head (g : Bottom m o.root n) (ok : Correct m.extract n d o)
    (lo : n < i) (hi : i < n+d*(n-o.root)) :
    (One.rebuild m n d o).value n < (One.rebuild m n d o).value i := by
  let s := tab (n+d*(n-o.root)) (lifted m n o.root)
  have len : s.length = n+d*(n-o.root) := tab_length _ _
  have edge (a) (u : n < a) (h : a < s.length) : Within n (cell s a) a := by
    rw [len] at h
    unfold s
    rw [read_tab h]
    exact g.after_lift ok.root u
  have pos : ∀ a, a < s.length → 0 < o.value a :=
    fun a h => ok.pos a (by rwa [len] at h)
  exact integrate_above pos edge lo (by rwa [len])

theorem Bottom.head_cases (g : Bottom m o.root n) (anc : Anchored m n)
    (big : 1 < m.value n) (e : resolve m n d = some o)
    (lo : n < i) (hi : i < n+d*(n-o.root)) :
    o.value n < o.value i ∨
      (m.col n).height = 1 ∧ m.roof n = 1 ∧ o.value i = m.value (origin n o.root i) := by
  have z := anc.active le_rfl big
  rw [resolve,dite_eq_left z] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    let r := (m.col n).height-1
    have ht : (m.col n).height = r+1 := by unfold r;omega
    have p : (m.col n).parent r = (One.terminal m n d).root := rfl
    by_cases up : 0 < r
    · exact .inl (g.splice_head anc ht p up lo hi)
    have h : (m.col n).height = 1 := by omega
    rw [show r = 0 by omega] at p
    exact .inr ⟨h,one,Period.read (p ▸ m.backward n 0 z) h p d i hi⟩
  next =>
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
    have pos : 0 < m.roof n := (m.climb_le _).2.2 (anc.pos n le_rfl)
    exact .inl (Bottom.rebuilt_head (o := v) g (correct anc.extract (show 1 < m.roof n by omega) p) lo hi)

variable {w : Word}

theorem Node.root_bottom (g : Node w) (len : w.length = n+1)
    (hit : RowScan.root w = some j) : Bottom (initial w) j n := by
  have anc := anchored (legal g.std) len
  intro k l h
  have above := g.root_minimum hit l (by omega)
  have pos := anc.pos j (by omega)
  have z := anc.active h (by omega : 1 < (initial w).value k)
  exact ⟨z,seek_floor l pos above ((initial w).edge k 0 z),(initial w).backward _ _ z⟩

theorem Node.plain_of_root (g : Node w) (hit : RowScan.root w = some j)
    (lt : j < w.length-1) (eq : tip w = (initial w).value j + 1) : Plain w := by
  let p := w.dropLast.take j
  let t := w.dropLast.drop (j+1)
  have live : j < w.dropLast.length := by rwa [List.length_dropLast]
  have val : (initial w).value j = w.dropLast[j] := by
    rw [prefix_value_eq (List.dropLast_prefix _) live]
    simp [initial,List.getElem?_eq_getElem live]
  have pos := (legal g.std).1 _ (List.mem_of_mem_dropLast (List.getElem_mem live))
  refine ⟨p,(initial w).value j,t,by rwa [val],?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hy
    have bound : j+1+a < w.dropLast.length := by
      unfold t at ha
      rw [List.length_drop] at ha
      omega
    have high := g.root_minimum hit (by omega : j < j+1+a)
      (bound.trans_le (List.dropLast_prefix w).length_le)
    rw [prefix_value_eq (List.dropLast_prefix _) bound] at high
    simpa [initial,t,List.getElem?_eq_getElem bound,List.getElem_drop] using high
  rw [← eq,val]
  unfold p t
  rw [← List.drop_eq_getElem_cons live,List.take_append_drop]
  exact word_tip g

end Googology.Y.One.Spine
