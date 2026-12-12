import GoogologyProofs.Y.One.Native

namespace Googology.Y.One
open BM4 Sequence

/-- More copies preserve every earlier reconstructed entry, even when the
top boundary came from a recursive expansion. -/
private theorem integrate_agree {s t : Tape} {f g : ℕ → ℕ} {n}
    (cols : ∀ a, a < n → cell s a = cell t a)
    (top : ∀ a, a < n → f a = g a) {i} (hi : i < n) (r) :
    integrate s f i r = integrate t g i r := by
  rw [integrate,integrate.eq_1 t g i r,cols _ hi]
  split
  next h => rw [integrate_agree cols top hi (r+1),integrate_agree cols top (h.2.trans hi) r]
  · exact top _ hi
termination_by (i, (cell t i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

private theorem terminal_agree {m : Layer} {n d e} (le : d ≤ e)
    (u : 0 < (m.col n).height) (i) (hi : i < n+d*(n-(terminal m n d).root)) :
    (terminal m n d).value i = (terminal m n e).value i := by
  let k := (m.col n).height-1
  let j := (m.col n).parent k
  have base : cell (m.diagram n) n = m.col n := read_tab (Nat.lt_succ_self _)
  have len : (BM4.expand (m.diagram n) d).length = n+d*(n-j) := by
    apply copy_length (k := k) (by simp [Layer.diagram]) (by rw [base];omega)
      (by rw [base]) (m.backward n _ (by omega))
  have pre : BM4.expand (m.diagram n) d <+: BM4.expand (m.diagram n) e := by
    induction le with
    | refl => exact List.prefix_rfl
    | @step l _ ih =>
      apply ih.trans
      unfold BM4.expand
      rw [Function.iterate_succ_apply' grow l]
      exact grow_prefix _
  apply integrate_agree (n := n+d*(n-j)) _ (fun _ _ => rfl) hi 0
  intro a ha
  have b : a < (BM4.expand (m.diagram n) d).length := by omega
  simp only [cell,List.prefix_iff_getElem?.mp pre a b,List.getElem?_eq_getElem b]

theorem resolve_agree {m : Layer} {n d e} {x y : Output}
    (le : d ≤ e) (a : resolve m n d = some x) (b : resolve m n e = some y) :
    x.root = y.root ∧ ∀ i, i < n+d*(n-x.root) → x.value i = y.value i := by
  rw [resolve] at a b
  split at a
  next h =>
    rw [dite_eq_left h] at b
    split at a
    next one =>
      rw [ite_eq_left one] at b
      obtain rfl := Option.some.inj a
      obtain rfl := Option.some.inj b
      exact ⟨rfl,terminal_agree le h⟩
    next ne =>
      rw [ite_eq_right ne] at b
      obtain ⟨x',ax,rfl⟩ := Option.map_eq_some_iff.mp a
      obtain ⟨y',by',rfl⟩ := Option.map_eq_some_iff.mp b
      have dec := Layer.extract_lt (m := m) (i := n) h
      obtain ⟨root,top⟩ := resolve_agree le ax by'
      refine ⟨root,fun i hi => ?_⟩
      apply integrate_agree _ top hi 0
      intro l hl
      have len := Nat.mul_le_mul_right (n-x'.root) le
      rw [read_tab hl,read_tab (by rw [← root];omega),root]
  · contradiction
termination_by m.value n
decreasing_by assumption

theorem branches {w x y : List ℕ} {d e} (le : d ≤ e)
    (a : instruction w d = some x) (b : instruction w e = some y) : x <+: y := by
  unfold instruction at a b
  dsimp only at a b
  split at a
  next eq =>
    rw [ite_eq_left eq] at b
    rw [← Option.some.inj a,← Option.some.inj b]
  next ne =>
    rw [ite_eq_right ne] at b
    obtain ⟨u,ha,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨v,hb,rfl⟩ := Option.map_eq_some_iff.mp b
    obtain ⟨root,agree⟩ := resolve_agree le ha hb
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    simp only [emit,List.length_map,List.length_range] at hi
    have len := Nat.mul_le_mul_right (w.length-1-u.root) le
    rw [← List.getElem?_eq_getElem (by simpa [emit] using hi : i < (emit (w.length-1) d u).length)]
    simp only [emit,List.getElem?_map,List.getElem?_range hi,
      List.getElem?_range (by rw [← root];omega :
        i < w.length-1 + e*(w.length-1-v.root)),Option.map_some,agree i hi]

theorem unchanged {w v : List ℕ} (h : Legal w) (e : raw.Step v w) :
    w.dropLast <+: v := by
  obtain ⟨d,ne,b⟩ := e
  have := List.length_pos_iff.mpr ne
  have len : w.length = w.length-1+1 := by omega
  obtain ⟨_,_,same,_⟩ := shape h len b
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  rw [← List.getElem?_eq_getElem hi]
  rw [List.length_dropLast] at hi
  rw [List.getElem?_dropLast,ite_eq_left hi,same _ hi]

theorem zero {w : List ℕ} (h : Legal w) (ne : w ≠ []) :
    instruction w 0 = some w.dropLast := by
  obtain ⟨v,step⟩ := progress h ne 0
  have pre := unchanged h (v := v) ⟨0,step⟩
  have e : instruction w 0 = some v := step.2
  have len : v.length = w.dropLast.length := by
    unfold instruction at e
    dsimp only at e
    split at e
    · rw [← Option.some.inj e]
    · obtain ⟨o,_,rfl⟩ := Option.map_eq_some_iff.mp e
      simp [emit]
  exact e.trans (congrArg some (pre.eq_of_length len.symm).symm)

theorem seed_step (h : ℕ) : raw.Step [1,h+2] [1,h+3] := by
  let m := initial [1,h+3]
  have a : Anchored m 1 := anchored (w := [1,h+3]) (by simp [Legal]) rfl
  have lo : 1 < m.value 1 := show 1 < h+3 by omega
  obtain ⟨o,e,lt⟩ := resolve_ok 1 a lo
  have c := correct a lo e
  have j : o.root = 0 := by omega
  have one : o.value 0 = 1 := c.before 0 (by decide)
  have two : o.value 1 + 1 = h+3 := c.down (by decide)
  refine ⟨1,by simp,?_⟩
  change (if h+3 = 1 then _ else (resolve m 1 1).map (emit 1 1)) = _
  rw [ite_eq_right (by omega),e]
  change some ((List.range (1+1*(1-o.root))).map o.value) = _
  rw [j]
  change some [o.value 0,o.value 1] = _
  rw [one, show o.value 1 = h+2 by omega]

end Googology.Y.One
