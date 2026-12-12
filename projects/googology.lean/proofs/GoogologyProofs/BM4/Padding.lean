import GoogologyProofs.BM4

namespace Googology.BM4

/-- The old columns are a suffix of the new tape. On their active
rows links agree after translation. Higher rows are unconstrained. -/
structure Pads (s t : Tape) (o : ℕ) : Prop where
  len : t.length = o+s.length
  high : ∀ i, i < s.length → (cell s i).height ≤ (cell t (o+i)).height
  addr : ∀ i, i < s.length → ∀ r, r < (cell s i).height →
    (cell t (o+i)).parent r = o+(cell s i).parent r

namespace Pads
variable {s t : Tape} {o n k j : ℕ} (p : Pads s t o)
include p

theorem drop (live : s ≠ []) : Pads s.dropLast t.dropLast o := by
  have := List.length_pos_iff.mpr live
  have l := p.len
  have left (i) (hi : i < s.dropLast.length) : cell s.dropLast i = cell s i := by
    rw [List.length_dropLast] at hi
    simp only [cell,List.getElem?_dropLast,ite_eq_left hi]
  have right (i) (hi : i < s.dropLast.length) : cell t.dropLast (o+i) = cell t (o+i) := by
    rw [List.length_dropLast] at hi
    simp only [cell,List.getElem?_dropLast,ite_eq_left (show o+i < t.length-1 by omega)]
  refine ⟨?_,?_,?_⟩
  · rw [List.length_dropLast,List.length_dropLast];omega
  · intro i hi
    rw [left i hi,right i hi]
    exact p.high _ (by rw [List.length_dropLast] at hi;omega)
  · intro i hi r u
    rw [left i hi] at u ⊢
    rw [right i hi]
    exact p.addr i (by rw [List.length_dropLast] at hi;omega) _ u

private theorem insertPads (len : s.length = n+1) (z : (cell s n).height = k+1)
    (lt : j < n) :
    Pads (insert s n j k) (insert t (o+n) (o+j) k) o := by
  have width : o+n-(o+j) = n-j := by omega
  have old (i) (l : i < n) : cell (insert s n j k) i = cell s i ∧
      cell (insert t (o+n) (o+j) k) (o+i) = cell t (o+i) := by
    unfold insert
    rw [read_tab (by omega),read_tab (by omega),ite_eq_left l,ite_eq_left (by omega)]
    exact ⟨rfl,rfl⟩
  have root : cell (insert s n j k) n = splice k (cell s j) (cell s n) ∧
      cell (insert t (o+n) (o+j) k) (o+n) = splice k (cell t (o+j)) (cell t (o+n)) := by
    unfold insert
    rw [read_tab (by omega),read_tab (by omega)]
    simp
  have copy (i) (l : n < i) (u : i ≤ n+(n-j)) :
      cell (insert s n j k) i = shift j (n-j) (cell s (i-(n-j))) ∧
      cell (insert t (o+n) (o+j) k) (o+i) = shift (o+j) (n-j) (cell t (o+(i-(n-j)))) := by
    unfold insert
    rw [width,read_tab (by omega),read_tab (by omega)]
    simp only [ite_eq_right (show ¬ i < n by omega),ite_eq_right l.ne',
      ite_eq_right (show ¬ o+i < o+n by omega),ite_eq_right (show o+i ≠ o+n by omega),
      show o+i-(n-j) = o+(i-(n-j)) by omega]
    exact ⟨trivial,trivial⟩
  refine ⟨by simp only [insert,tab_length];omega,?_,?_⟩
  · intro i hi
    simp only [insert,tab_length] at hi
    rcases lt_trichotomy i n with l | rfl | g
    · rw [(old i l).1,(old i l).2];exact p.high _ (by omega)
    · rw [root.1,root.2];exact max_le_max le_rfl (p.high j (by omega))
    · obtain ⟨a,b⟩ := copy i g (by omega)
      rw [a,b];exact p.high _ (by omega)
  · intro i hi r u
    simp only [insert,tab_length] at hi
    rcases lt_trichotomy i n with l | rfl | g
    · rw [(old i l).1] at u ⊢
      rw [(old i l).2]
      exact p.addr i (by omega) _ u
    · rw [root.1] at u ⊢
      rw [root.2]
      simp only [splice] at u ⊢
      split
      · exact p.addr _ (by omega) r (by omega)
      · exact p.addr _ (by omega) r (by omega)
    · obtain ⟨a,b⟩ := copy i g (by omega)
      rw [a] at u ⊢
      rw [b]
      simp only [shift,bump] at u ⊢
      rw [p.addr _ (by omega) r u]
      split <;> split <;> omega

theorem sync {f} (m : Marked s f) (len : s.length = n+1)
    (z : (cell s n).height = k+1) (e : (cell t (o+n)).height = k+1) (d : ℕ) :
    Pads (expand s d) (expand t d) o := by
  induction d generalizing s t f n with
  | zero => exact p.drop (List.length_pos_iff.mp (by omega))
  | succ d ih =>
    let j := (cell s n).parent k
    have lt : j < n := (m.back n (by omega) k (by omega)).1
    have atTip := p.addr n (by omega) k (by omega)
    have l : t.length = o+n+1 := by rw [p.len,len,Nat.add_assoc]
    have g : grow s = insert s n j k := by simp [grow,len,z,j]
    have fwd : grow t = insert t (o+n) (o+j) k := by simp [grow,l,e,atTip,j]
    have next : Pads (grow s) (grow t) o := by
      rw [g,fwd]; exact p.insertPads len z lt
    have newlen : (grow s).length = n+(n-j)+1 := by simp [g,insert]
    have new : (cell (grow s) (n+(n-j))).height = k+1 := by
      rw [g]
      unfold insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [shift,Nat.add_sub_cancel,z]
    have other : (cell (grow t) (o+(n+(n-j)))).height = k+1 := by
      rw [fwd]
      unfold insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [shift, show o+(n+(n-j))-(o+n-(o+j)) = o+n by omega,e]
    obtain ⟨_,mg,_,_⟩ := grow_marked m (List.length_pos_iff.mp (by omega))
    simp only [expand,Function.iterate_succ_apply]
    exact ih next mg newlen new other

omit p in
theorem keep {t : Tape} (d : ℕ) : t.dropLast <+: expand t d := by
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    apply ih.trans
    unfold expand
    rw [Function.iterate_succ_apply']
    exact grow_prefix _

private theorem trim {f} (m : Marked t f) (len : s.length = n+1)
    (extra : (cell s n).height < (cell t (o+n)).height) :
    ∃ u, Relation.TransGen machine.Step u t ∧ t.dropLast <+: u ∧ Pads s u o := by
  let a := o+n
  let r := (cell t a).height-1
  let j := (cell t a).parent r
  have tl : t.length = a+1 := by rw [p.len,len]; unfold a;omega
  have z : (cell t a).height = r+1 := by change (cell s n).height < (cell t a).height at extra;omega
  have back : j < a := (m.back a (by omega) r (by omega)).1
  let u := (expand t 1).take (a+1)
  have live := List.length_pos_iff.mp (show 0 < t.length by omega)
  have pre : Reach u (expand t 1) := prefix_run (List.take_prefix _ _)
  have eq : grow t = insert t a j r := by simp [grow,tl,z,j]
  have l : (expand t 1).length = a+(a-j) := by simp [expand,eq,insert]
  have get (i) (le : i ≤ a) : cell u i = cell (insert t a j r) i := by
    change cell ((grow t).dropLast.take (a+1)) i = _
    rw [eq]
    have b : i < (insert t a j r).length-1 := by simp only [insert,tab_length];omega
    simp only [cell,List.getElem?_take,ite_eq_left (show i < a+1 by omega),
      List.getElem?_dropLast,ite_eq_left b]
  have old (i) (hi : i < n) : cell u (o+i) = cell t (o+i) := by
    have b : o+i < a := by omega
    rw [get _ b.le]
    unfold insert
    rw [read_tab (by omega),ite_eq_left b]
  have front : cell u a = splice r (cell t j) (cell t a) := by
    rw [get _ le_rfl]
    unfold insert
    rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  have bound : (cell s n).height ≤ r := by change (cell s n).height < (cell t a).height at extra;omega
  refine ⟨u,Relation.TransGen.tail' pre ⟨1,live,rfl⟩,?_,?_,?_,?_⟩
  · apply List.prefix_iff_getElem?.mpr
    intro i hi
    have b := hi
    rw [List.length_dropLast] at b
    unfold u
    rw [List.getElem?_take,ite_eq_left (by omega)]
    exact List.prefix_iff_getElem?.mp (keep 1) _ hi
  · simp only [u,List.length_take,l];omega
  · intro i hi
    rcases (show i < n ∨ i = n by omega) with g | e
    · rw [old i g];exact p.high i hi
    · subst i
      change _ ≤ (cell u a).height
      rw [front]
      exact bound.trans (le_max_left _ _)
  · intro i hi k hk
    rcases (show i < n ∨ i = n by omega) with g | e
    · rw [old i g];exact p.addr i hi k hk
    · subst i
      change (cell u a).parent k = _
      rw [front]
      exact (ite_eq_left (hk.trans_le bound)).trans (p.addr n hi k hk)

omit p in
theorem marks_on_path {t u : Tape} (m : ∃ f, Marked t f) (path : Reach u t) :
    ∃ g, Marked u g := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact m
  | head e _ ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,w,_⟩ := smaller h e
    exact ⟨_,w⟩

theorem expose_keep (m : ∃ f, Marked t f) (len : s.length = n+1) :
    ∃ u, Reach u t ∧ t.dropLast <+: u.dropLast ∧ Pads s u o ∧ (cell u (o+n)).height = (cell s n).height := by
  have acc : Acc (Relation.TransGen machine.Step) t := by
    obtain ⟨_,h⟩ := m
    exact (accessible h).transGen
  induction acc with
  | intro t _ ih =>
    rcases (p.high n (by omega)).eq_or_lt with e | lt
    · exact ⟨t,.refl,List.prefix_rfl,p,e.symm⟩
    obtain ⟨u,path,pre,pad⟩ := p.trim m.choose_spec len lt
    obtain ⟨v,q,pref,b,e⟩ := ih u path pad (marks_on_path m path.to_reflTransGen)
    have same : t.dropLast <+: u.dropLast := by
      have sameLen : t.length = u.length := p.len.trans pad.len.symm
      apply List.prefix_iff_getElem?.mpr
      intro i hi
      rw [List.getElem?_dropLast,ite_eq_left (by rw [List.length_dropLast,sameLen] at hi;exact hi)]
      exact List.prefix_iff_getElem?.mp pre _ hi
    exact ⟨v,q.trans path.to_reflTransGen,same.trans pref,b,e⟩

theorem expose (m : ∃ f, Marked t f) (len : s.length = n+1) :
    ∃ u, Reach u t ∧ Pads s u o ∧ (cell u (o+n)).height = (cell s n).height := by
  obtain ⟨u,q,_,b,h⟩ := p.expose_keep m len
  exact ⟨u,q,b,h⟩

theorem simulate_keep (m : ∃ f, Marked s f) (b : ∃ g, Marked t g) {x}
    (e : machine.Step x s) : ∃ y, Relation.TransGen machine.Step y t ∧ t.dropLast <+: y ∧ Pads x y o := by
  obtain ⟨d,live,rfl⟩ := e
  let n := s.length-1
  have := List.length_pos_iff.mpr live
  have len : s.length = n+1 := by omega
  obtain ⟨u,path,pre,pad,eq⟩ := p.expose_keep b len
  have l := pad.len
  have ne := List.length_pos_iff.mp (show 0 < u.length by omega)
  refine ⟨expand u d, Relation.TransGen.head' ⟨d,ne,rfl⟩ path,pre.trans (keep d),?_⟩
  cases z : (cell s n).height with
  | zero =>
    have g : grow s = s := by simp [grow,len,z]
    have f : grow u = u := by simp [grow,l,len,← Nat.add_assoc,eq,z]
    rw [expand,expand,Function.iterate_fixed g,Function.iterate_fixed f]
    exact pad.drop live
  | succ k => exact pad.sync m.choose_spec len z (eq.trans z) d

theorem simulate (m : ∃ f, Marked s f) (b : ∃ g, Marked t g) {x}
    (e : machine.Step x s) : ∃ y, Relation.TransGen machine.Step y t ∧ Pads x y o := by
  obtain ⟨y,q,_,pad⟩ := p.simulate_keep m b e
  exact ⟨y,q,pad⟩

end Pads
end Googology.BM4
