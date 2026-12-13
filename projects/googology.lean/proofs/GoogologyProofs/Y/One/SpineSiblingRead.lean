import GoogologyProofs.Y.One.SpineSiblings

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {i j q n r : ℕ} {s : Tape} {f : ℕ → ℕ}

theorem integrate_same (ij : i ≤ j) (col : cell s i = cell s j) (cap : f i = f j)
    (back : ∀ r < (cell s i).height, (cell s i).parent r < i) :
    integrate s f i 0 = integrate s f j 0 := by
  suffices ∀ r ≤ (cell s i).height, integrate s f i r = integrate s f j r from
    this 0 (Nat.zero_le _)
  intro r hr
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [integrate,integrate.eq_1 s f j,← col,dite_eq_right (by omega),
      dite_eq_right (by omega),cap]
  | of_succ r lt ih =>
    rw [integrate,integrate.eq_1 s f j,← col,dite_eq_left ⟨lt,back _ lt⟩,
      dite_eq_left ⟨lt,(back _ lt).trans_le ij⟩,ih]

theorem first_origin (left : q < i) (right : i < n) :
    origin n q (i+(n-q)) = i := by
  rw [origin,ite_eq_right (by omega),show i+(n-q)-n = i-q by omega,
    Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le left.le]

theorem first_lift (m : Layer) (left : q < i) (right : i < n) :
    lifted m n q (i+(n-q)) =
      stretch (m.col i) q (n-q) (m.col q).height
        (if ascends m (m.col q).height q i then (m.col n).height-(m.col q).height else 0) := by
  simp only [lifted,ite_eq_right (show ¬i+(n-q) < n by omega),first_origin left right,
    ite_eq_right left.ne',Nat.div_eq_of_lt (show i+(n-q)-n < n-q by omega),Nat.zero_add,Nat.one_mul]

theorem first_lift_back (m : Layer) (left : q < i) (right : i < n)
    (live : r < (lifted m n q (i+(n-q))).height) :
    (lifted m n q (i+(n-q))).parent r < i+(n-q) := by
  rw [first_lift m left right] at live ⊢
  let h := (m.col q).height
  let extra := if ascends m h q i then (m.col n).height-h else 0
  have cap : 0 < extra → h < (m.col i).height := by
    unfold extra
    split
    next hit =>
      rw [ascends,ite_eq_right left.not_ge] at hit
      by_contra! bad
      have eq : link m.col h i = i := by rw [link,ite_eq_right (by omega)]
      rw [eq,dite_eq_right (lt_irrefl _)] at hit
      contradiction
    · omega
  change r < (m.col i).height + extra at live
  have ok : (if r < h then r else max h (r-extra)) < (m.col i).height := by split <;> omega
  have edge := m.backward _ _ ok
  change bump q (n-q) ((m.col i).parent (if r < h then r else max h (r-extra))) < _
  generalize (m.col i).parent (if r < h then r else max h (r-extra)) = x at edge ⊢
  unfold bump
  split <;> omega

theorem Siblings.terminal (h : Siblings m i j) (ht : (m.col n).height = r+1)
    (par : (m.col n).parent r = q) (left : q < i) (ij : i ≤ j) (right : j < n) :
    (One.terminal m n 1).value (i+(n-q)) = (One.terminal m n 1).value (j+(n-q)) := by
  have eq (k) (l : q < k) (u : k < n) :
      cell (BM4.expand (m.diagram n) 1) (k+(n-q)) = shift q (n-q) (m.col k) := by
    rw [Insert.first_cell m ht par (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel]
  simp only [One.terminal,ht,Nat.add_sub_cancel,par]
  apply integrate_same (by omega)
  · rw [eq i left (by omega),eq j (by omega) right,h.column]
  · rw [first_origin left (by omega),first_origin (by omega) right,h.roof]
  rw [eq i left (by omega)]
  intro a ha
  have back := m.backward i a ha
  simp only [shift,bump]
  split <;> omega

theorem Siblings.rebuild (h : Siblings m i j) {o : Output}
    (left : o.root < i) (ij : i ≤ j) (right : j < n)
    (cap : o.value (i+(n-o.root)) = o.value (j+(n-o.root))) :
    (One.rebuild m n 1 o).value (i+(n-o.root)) = (One.rebuild m n 1 o).value (j+(n-o.root)) := by
  simp only [One.rebuild,Nat.one_mul]
  refine integrate_same (by omega) ?_ cap ?_
  · rw [read_tab (by omega),read_tab (by omega),first_lift m left (by omega),
      first_lift m (by omega) right,h.ascend left (by omega),h.column]
  rw [read_tab (by omega)]
  exact fun _ => first_lift_back m left (by omega)

theorem Siblings.resolve {m : Layer} {o : Output} (h : Siblings m i j)
    (run : One.resolve m n 1 = some o) (left : o.root < i) (ij : i ≤ j) (right : j < n) :
    o.value (i+(n-o.root)) = o.value (j+(n-o.root)) := by
  rw [One.resolve] at run
  split at run
  next active =>
    split at run
    · obtain rfl := Option.some.inj run
      exact h.terminal (r := (m.col n).height-1) (by omega) rfl left ij right
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp run
    exact h.rebuild (o := v) left ij right (resolve h.extract e left ij right)
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

end Googology.Y.One.Spine
