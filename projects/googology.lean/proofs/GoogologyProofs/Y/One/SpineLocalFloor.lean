import GoogologyProofs.Y.One.SpineRootTest

namespace Googology.Y.One.Spine

variable {m : Layer} {j n i d : ℕ} {o : Output}

/-- A local root suffices: the mark need not have unit first difference.
At a terminal layer the only exceptional splice would copy the mark
at row zero, forcing the pending value to be exactly its successor. -/
theorem Bottom.output (g : Bottom m j n) (anc : Anchored m n) (lt : j < n)
    (big : m.value j + 1 < m.value n) (e : resolve m n d = some o)
    (localRoot : j ≤ o.root) (low : j < i) (hi : i < n+d*(n-o.root)) :
    m.value j < o.value i := by
  have z := (g lt le_rfl).1
  rw [resolve,dite_eq_left z] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    let r := (m.col n).height-1
    have ht : (m.col n).height = r+1 := by unfold r;omega
    have l : j ≤ (m.col n).parent r := localRoot
    apply g.terminal anc lt ht one l _ low hi
    by_cases u : 0 < r
    · exact .inl u
    right
    apply lt_of_le_of_ne l
    intro eq
    have zero : r = 0 := by omega
    rw [zero] at ht eq
    have h := m.split_value n 0 z
    rw [← ht,m.cap,one,← eq] at h
    change m.value n = 1 + m.value j at h
    omega
  next =>
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
    have pos : 0 < m.roof n := (m.climb_le _).2.2 (anc.pos n le_rfl)
    exact g.rebuild anc lt p (show 1 < m.roof n by omega) localRoot low hi

variable {w v p s u : Word} {a : ℕ}

theorem Node.local_output (g : Node w) (lt : j < w.length-1)
    (high : ∀ k, j < k → k < w.length → (initial w).value j < (initial w).value k)
    (big : (initial w).value j + 1 < tip w)
    (root : ∀ q, RowScan.root w = some q → j ≤ q)
    (e : instruction w d = some v) (lo : j < i) (hi : i < v.length) :
    (initial w).value j < (initial v).value i := by
  have len : w.length = w.length-1+1 := by omega
  have anc := anchored (legal g.std) len
  have bot : Bottom (initial w) j (w.length-1) := by
    intro k l h
    have above := high k l (by omega)
    have pos := anc.pos j (by omega)
    have z := anc.active h (by omega : 1 < (initial w).value k)
    exact ⟨z,seek_floor l pos above ((initial w).edge k 0 z),(initial w).backward _ _ z⟩
  change (if (initial w).value (w.length-1) = 1 then _ else
    (resolve (initial w) (w.length-1) d).map _) = _ at e
  rw [ite_eq_right (ne_of_gt g.active)] at e
  obtain ⟨o,f,rfl⟩ := Option.map_eq_some_iff.mp e
  have bound := root o.root (by rw [RowScan.root_eq (legal g.std) d,f];rfl)
  simp only [emit,List.length_map,List.length_range] at hi
  simp only [initial,emit,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  exact bot.output anc lt big f bound lo hi

/-- Every newly settled digit, including those between selected positions,
stays strictly above the last minimum when the root does not cross it. -/
theorem Node.local_floor (g : Node w) (form : w.dropLast = p ++ a :: s)
    (high : ∀ y ∈ s, a < y) (big : a+1 < tip w)
    (root : ∀ q, RowScan.root w = some q → p.length ≤ q)
    (step : machine.Step v w) (eq : w.dropLast ++ u = v.dropLast) :
    ∀ y ∈ u, a < y := by
  have sub : p ++ a :: s <+: w := form ▸ List.dropLast_prefix w
  have val : (initial w).value p.length = a := by
    rw [prefix_value_eq sub (by simp)];simp [initial]
  have lt : p.length < w.length-1 := by rw [← List.length_dropLast,form];simp
  have tail (k : ℕ) (l : p.length < k) (h : k < w.length) :
      (initial w).value p.length < (initial w).value k := by
    rw [val]
    by_cases last : k = w.length-1
    · rw [last];exact lt_trans (Nat.lt_succ_self _) big
    have b : k < (p ++ a :: s).length := by rw [← form,List.length_dropLast];omega
    rw [prefix_value_eq sub b];exact Insert.above high l b
  obtain ⟨⟨d,c⟩,_,_,_,rfl⟩ := step
  rw [List.dropLast_concat] at eq
  obtain ⟨z,e,pre,_⟩ := observed g.std g.active d
  intro y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hy
  let b := w.dropLast.length+k
  have inside : b < (read w d).length := by rw [← eq];simp [b,hk]
  have lo : p.length < b := by simp [b];omega
  have v := g.local_output lt tail (by rw [val];exact big) root e.2 lo
    (inside.trans_le pre.length_le)
  rw [val,prefix_value_eq pre inside,← eq] at v
  simpa [b,initial,List.getElem?_append_right,List.getElem?_eq_getElem hk] using v

end Googology.Y.One.Spine
