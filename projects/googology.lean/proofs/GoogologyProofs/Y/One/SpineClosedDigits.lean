import GoogologyProofs.Y.One.SpineSiblingEdge

namespace Googology.Y.One.Spine

variable {w : Word} {i j q n a : ℕ} {o : Output}

theorem same_seek (ij : i ≤ j)
    (above : ∀ k, i ≤ k → k < j → a ≤ (initial w).value k) :
    (initial w).seek j a = (initial w).seek i a := by
  induction ij with
  | refl => rfl
  | @step j ij ih =>
    have prev : (initial w).prior (j+1) = j := rfl
    have := above _ ij (Nat.lt_succ_self j)
    rw [Layer.seek,prev,dite_eq_left (by omega),ite_eq_right (by omega)]
    exact ih fun k ik kj => above k ik (by omega)

theorem siblings_between (ij : i ≤ j) (eq : (initial w).value i = (initial w).value j)
    (above : ∀ k, i < k → k < j → (initial w).value i < (initial w).value k) :
    Siblings (initial w) i j := by
  refine ⟨eq,?_⟩
  rw [Layer.parent,Layer.parent,← eq]
  refine (same_seek ij ?_).symm
  intro k ik kj
  rcases ik.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (above k lt kj).le

/-- The first occurrence of the minimum is on every interior bottom
chain. Each edge on the chain grows strictly after reconstruction. -/
theorem Node.inside_copy (g : Node w) (len : w.length = n+1)
    (run : resolve (initial w) n 1 = some o) (left : o.root < i) (mid : i < j)
    (right : j < n) (above : ∀ k, i < k → k ≤ j → (initial w).value i < (initial w).value k) :
    o.value (i+(n-o.root)) < o.value (j+(n-o.root)) := by
  have anc := anchored (legal g.std) len
  have active := g.active
  rw [Active,len,Nat.add_sub_cancel] at active
  have hit : RowScan.root w = some o.root := by
    rw [RowScan.root_eq (legal g.std) 1,len,Nat.add_sub_cancel,run];rfl
  have bot := g.root_bottom len hit
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have live := (bot (left.trans mid) right.le).1
    let p := ((initial w).col j).parent 0
    have edge : (initial w).parent j = some p := (initial w).edge j 0 live
    have back := (Layer.hit edge).1
    have keep := seek_floor mid (anc.pos i (by omega)) (above j mid le_rfl) edge
    have step := copy_edge anc active run (left.le.trans keep) right live rfl
    rcases keep.eq_or_lt with eq|lt
    · rwa [eq]
    exact (ih p back lt (by omega) (fun k ik kp => above k ik (by omega))).trans step

theorem Node.copy_digit (g : Node w) (len : w.length = n+1)
    (run : resolve (initial w) n 1 = some o) (left : o.root < i) (right : i < n) :
    digit w (i-o.root) = o.value (i+(n-o.root)) := by
  rw [g.digit_of_copy len run (by omega),show n+(i-o.root) = i+(n-o.root) by omega]

theorem Node.closed_digits (g : Node w) (root : RowScan.root w = some q)
    (left : q < i) (mid : i < j) (right : j < w.length-1)
    (eq : (initial w).value i = (initial w).value j)
    (above : ∀ k, i < k → k < j → (initial w).value i < (initial w).value k) :
    digit w (i-q) = digit w (j-q) ∧
      ∀ k, i < k → k < j → digit w (i-q) < digit w (k-q) := by
  have len : w.length = w.length-1+1 := by omega
  obtain ⟨o,run,_⟩ := resolve_ok 1 (anchored (legal g.std) len) g.active
  rw [RowScan.root_eq (legal g.std) 1,run,Option.map_some] at root
  obtain rfl := Option.some.inj root
  rw [g.copy_digit len run left (mid.trans right),g.copy_digit len run (left.trans mid) right]
  refine ⟨(siblings_between mid.le eq above).resolve run left mid.le right,?_⟩
  intro k ik kj
  rw [g.copy_digit len run (left.trans ik) (kj.trans right)]
  exact g.inside_copy len run left ik (kj.trans right) fun a ia ak => above a ia (ak.trans_lt kj)

end Googology.Y.One.Spine
