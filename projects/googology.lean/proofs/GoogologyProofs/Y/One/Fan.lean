import GoogologyProofs.Y.One.TrackFixed

namespace Googology.Y.One.Fan
open BM4

/-- All entries after the root depend on it at every live row. -/
def Full (c : Column) (j h : ℕ) :=
  c.height = h ∧ ∀ r, r < h → c.parent r = j

structure Spliced (c old : Column) (j h : ℕ) : Prop where
  ht : c.height = old.height
  low : ∀ r, r < h → c.parent r = j
  high : ∀ r, h ≤ r → c.parent r = old.parent r

structure Stage (s : Tape) (j w h : ℕ) : Prop where
  len : s.length = j+w+1
  ht : h ≤ (cell s j).height
  inner : ∀ i, 0 < i → i ≤ w → Full (cell s (j+i)) j (h+1)

variable {s : Tape} {j w h : ℕ}

theorem advance (a : Stage s j w h) (p : 0 < w) :
    Stage (grow s) (j+w) w h ∧ Spliced (cell (grow s) (j+w)) (cell s j) j h := by
  obtain ⟨ht,par⟩ := a.inner w p le_rfl
  have eq : grow s = BM4.insert s (j+w) j h := by
    simp [grow,a.len,ht,par h (by omega)]
  have head : cell (grow s) (j+w) = splice h (cell s j) (cell s (j+w)) := by
    rw [eq]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have first : Spliced (cell (grow s) (j+w)) (cell s j) j h := by
    rw [head]
    exact ⟨max_eq_right a.ht,fun r l => by simp [splice,l,par r (by omega)],
      fun r l => by simp [splice,not_lt.mpr l]⟩
  refine ⟨⟨by rw [eq];simp [BM4.insert],by rw [first.ht];exact a.ht,?_⟩,first⟩
  intro i l u
  have move : cell (grow s) (j+w+i) = shift j w (cell s (j+i)) := by
    rw [eq]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel_left,show j+w+i-w = j+i by omega]
  obtain ⟨t,r⟩ := a.inner i l u
  rw [move]
  exact ⟨t,fun k b => by simp [shift,bump,r _ b]⟩

theorem stages (a : Stage s j w h) (p : 0 < w) (b) :
    Stage (grow^[b] s) (j+b*w) w h := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact (advance ih p).1

theorem inherited (a : Stage s j w h) (p : 0 < w) (b) :
    (cell (grow^[b] s) (j+b*w)).height = (cell s j).height ∧
    ∀ r, h ≤ r → (cell (grow^[b] s) (j+b*w)).parent r = (cell s j).parent r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    have e := (advance (stages a p b) p).2
    exact ⟨e.ht.trans ih.1,fun r l => (e.high r l).trans (ih.2 r l)⟩

theorem keep (a : Stage s j w h) (p : 0 < w) (d b) (le : b ≤ d)
    (i) (l : i < w) :
    cell (BM4.expand s d) (j+b*w+i) = cell (grow^[b] s) (j+b*w+i) := by
  have u := (stages a p b).len
  have pre : (grow^[b] s).dropLast <+: BM4.expand s d := by
    induction le with
    | refl => exact List.prefix_rfl
    | step _ ih =>
      unfold BM4.expand
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow_prefix _)
  unfold cell
  rw [List.prefix_iff_getElem?.mp pre _ (by simp;omega),List.getElem_dropLast,
    List.getElem?_eq_getElem (by omega)]

theorem refs (a : Stage s j w h) (p : 0 < w) (d b) (le : b ≤ d) :
    let u := BM4.expand s d
    let z := j+b*w
    (0 < b → Spliced (cell u z) (cell s j) (z-w) h) ∧
    ∀ i, 0 < i → i < w → Full (cell u (z+i)) z (h+1) := by
  refine ⟨fun l => ?_,fun i u v => ?_⟩
  · rw [← Nat.add_zero (j+b*w),keep a p _ _ le 0 p,Nat.add_zero]
    cases b with
    | zero => omega
    | succ b =>
      rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc,Nat.add_sub_cancel]
      have e := (advance (stages a p b) p).2
      have f := inherited a p b
      exact ⟨e.ht.trans f.1,e.low,fun r l => (e.high r l).trans (f.2 r l)⟩
  · rw [keep a p _ _ le i v]
    exact (stages a p b).inner i u v.le

end Googology.Y.One.Fan
