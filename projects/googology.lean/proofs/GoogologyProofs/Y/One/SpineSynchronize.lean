import GoogologyProofs.Y.One.SpineInsertBase

namespace Googology.Y.One.Spine.Insert

variable {p u s w : Word} {i j n a d : ℕ} {o : Output}

theorem root (h : Boundary w j) (legal : Sequence.Legal w) (len : w.length = n+1)
    (lt : j < n) (big : (initial w).value j + 1 < (initial w).value n)
    (e : resolve (initial w) n d = some o) : j ≤ o.root := by
  have wall := h.wall legal len
  have u := (wall.edge n lt le_rfl).1
  rw [resolve,dite_eq_left u] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    exact (wall.top lt (r := ((initial w).col n).height-1) (by omega) one big).1
  next =>
    obtain ⟨z,k,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (wall.extract (anchored legal len)).resolve (o := z) lt.le k

theorem left_part (p s : Word) (a : ℕ)
    (lt : p.length < n) (old : ∀ i, i < n → o.value i = (initial (p ++ a :: s)).value i) :
    emit n d o = p ++ a :: (emit n d o).drop (p.length+1) := by
  have h : (p ++ [a]) <+: emit n d o := by
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    have l : i < n := by simp at hi;omega
    have sub : p ++ [a] <+: p ++ a :: s := ⟨s,by simp⟩
    have v := prefix_value_eq sub hi
    simp only [emit,List.getElem?_map,List.getElem?_range (by omega : i < n+d*(n-o.root)),
      Option.map_some,old i l,v]
    simp only [initial,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨r,eq⟩ := h
  rw [← eq]
  rw [show p.length+1 = (p ++ [a]).length by simp,List.drop_left];simp

theorem synchronize_legal (pos : 0 < a) (high : ∀ x ∈ s, a < x)
    (unit : (initial (p ++ [a])).next.value p.length = 1)
    (g : Sequence.Legal (p ++ a :: s)) (big : a+1 < tip (p ++ a :: s)) (d : ℕ) :
    ∃ v : Word, (∀ x ∈ v, a < x) ∧ instruction (p ++ a :: s) d = some (p ++ a :: v) ∧
      ∀ u : Word, (∀ x ∈ u, a ≤ x) → Sequence.Legal (p ++ u ++ a :: s) →
        instruction (p ++ u ++ a :: s) d = some (p ++ u ++ a :: v) := by
  let w := p ++ a :: s
  let n := w.length-1
  let m := initial w
  have len : w.length = n+1 := by simp [n,w];omega
  have mark : m.value p.length = a := by simp [m,initial,w]
  change a+1 < m.value n at big
  have lt : p.length < n := by
    have le : p.length ≤ n := by simp [n,w]
    exact lt_of_le_of_ne le (by rintro eq;rw [← eq,mark] at big;omega)
  have b : Boundary w p.length := by
    refine ⟨by omega,?_,fun i l r => by rw [show (initial w).value p.length = a from mark];exact above high l r⟩
    rw [prefix_difference (show p ++ [a] <+: w from ⟨s,by simp [w]⟩) (by simp)]
    exact unit
  have anc := anchored g len
  obtain ⟨o,e,_⟩ := resolve_ok d anc (by omega : 1 < m.value n)
  have ok := correct anc (by omega : 1 < m.value n) e
  have lo := root b g len lt (by change m.value _ + 1 < m.value _;omega) e
  let v := (emit n d o).drop (p.length+1)
  have out : emit n d o = p ++ a :: v := left_part p s a lt ok.before
  have step : instruction w d = some (p ++ a :: v) := by
    simp only [instruction,len,Nat.add_sub_cancel]
    change (if m.value n = 1 then _ else (resolve m n d).map _) = _
    rw [ite_eq_right (by omega),e,Option.map_some,out]
  refine ⟨v,?_,step,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have z := b.output g len lt (by change m.value _ + 1 < m.value _;omega)
      step (by omega : p.length < p.length+(i+1)) (by simp;omega)
    rw [show (initial w).value p.length = a from mark] at z
    simpa [initial,List.getElem?_append_right,List.getElem?_eq_getElem hi] using z
  intro u ins std
  let t := initial (p ++ u ++ a :: s)
  have pair := aligned p pos high ins
  have last : t.value (u.length+n) = m.value n := by
    simpa only [after _ lt.le] using pair.val n
  have len' : (p ++ u ++ a :: s).length = u.length+n+1 := by
    simp only [w,List.length_append,List.length_cons] at len ⊢
    omega
  obtain ⟨q,eq,r,vals⟩ := pair_resolve pair anc e lo ok.root
  have old := (correct (anchored std len') (by omega : 1 < t.value (u.length+n)) eq).before
  simp only [instruction,len',Nat.add_sub_cancel]
  change (if t.value (u.length+n) = 1 then _ else (resolve t (u.length+n) d).map _) = _
  change resolve t (u.length+n) d = some q at eq
  rw [ite_eq_right (by omega),eq,Option.map_some]
  apply congrArg some
  change emit (u.length+n) d q = p ++ u ++ a :: (emit n d o).drop (p.length+1)
  rw [show p ++ u ++ a :: (emit n d o).drop (p.length+1) =
      (p ++ u ++ [a]) ++ (emit n d o).drop (p.length+1) by simp]
  simp only [emit,r,Nat.add_sub_add_left]
  apply List.ext_getElem
  · simp only [List.length_append,List.length_singleton,List.length_map,List.length_range,
      List.length_drop];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases sm : i < (p ++ u ++ [a]).length
  · have sub : p ++ u ++ [a] <+: p ++ u ++ a :: s := ⟨s,by simp⟩
    rw [old i (by simp at sm;omega),prefix_value_eq sub sm,List.getElem_append_left sm]
    simp only [initial,List.getElem?_eq_getElem sm,Option.getD_some]
  rw [List.getElem_append_right (by omega),List.getElem_drop,List.getElem_map,List.getElem_range]
  simp only [List.length_append,List.length_singleton,List.length_map,List.length_range] at sm hi ⊢
  have z := vals (i-u.length) (by omega)
  rw [after _ (by omega),show u.length+(i-u.length) = i by omega] at z
  convert z using 2
  omega

theorem synchronize (pos : 0 < a) (high : ∀ x ∈ s, a < x)
    (unit : (initial (p ++ [a])).next.value p.length = 1)
    (g : Standard (p ++ a :: s)) (big : a+1 < tip (p ++ a :: s)) (d : ℕ) :
    ∃ v : Word, (∀ x ∈ v, a < x) ∧ instruction (p ++ a :: s) d = some (p ++ a :: v) ∧
      ∀ u : Word, (∀ x ∈ u, a ≤ x) → Standard (p ++ u ++ a :: s) →
        instruction (p ++ u ++ a :: s) d = some (p ++ u ++ a :: v) := by
  obtain ⟨v,h,e,f⟩ := synchronize_legal pos high unit (legal g) big d
  exact ⟨v,h,e,fun u a b => f u a (legal b)⟩

end Googology.Y.One.Spine.Insert
