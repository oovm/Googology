import GoogologyProofs.Y.One.SpineSourcePrefix

namespace Googology.Y.One.Spine.Insert
open BM4

variable {m t : Layer} {c k n i j b r : ℕ} {p q : Output}

def SourceWindow (c k n b : ℕ) (p q : Output) :=
  q.root = p.root ∧ ∀ i, i < n+(b-p.root) → q.value (move c k i) = p.value i

theorem source_terminal (pair : Pair c k m t) (a : Fan.Agree m t b)
    (le : c ≤ n) (endAt : b ≤ n) (live : 0 < (m.col n).height)
    (lo : (terminal m n 1).root < c) :
    SourceWindow c k n b (terminal m n 1) (terminal t (k+n) 1) := by
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have left : j < c := lo
  have tip := (pair.summit n).2
  rw [after _ le] at tip
  have ht : (m.col n).height = r+1 := by unfold r;omega
  have root : (t.col (k+n)).parent r = j := by rw [tip.par _ (by omega),before _ left]
  have cols : Maps c k (BM4.expand (m.diagram n) 1) (BM4.expand (t.diagram (k+n)) 1)
      (n+(b-j)) := by
    intro i hi
    by_cases old : i < n+(c-j)
    · exact early_columns pair left le ht rfl i old
    have idx : i-(n-j) < b := by omega
    rw [after _ (by omega : c ≤ i),first_cell m ht (show (m.col n).parent r = j from rfl)
      (by omega),first_cell t (tip.ht.trans ht) root (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),show k+i-(k+n-j) = i-(n-j) by omega,same_col a idx]
    exact ⟨rfl,fun _ _ => copy_bump left le _ _⟩
  refine ⟨by change (t.col (k+n)).parent ((t.col (k+n)).height-1) = j;rw [tip.ht];exact root,
    fun i hi => ?_⟩
  have eq : (t.col (k+n)).parent ((t.col (k+n)).height-1) = j := by rw [tip.ht];exact root
  simp only [terminal,eq]
  apply read_eq cols _ hi
  intro x hx
  by_cases old : x < n+(c-j)
  · rw [early_source left le old]
    exact (pair.summit _).1
  have idx : x-(n-j) < b := by omega
  rw [after _ (by omega : c ≤ x)]
  have oldSrc : origin n j x = x-(n-j) := by
    simpa only [Nat.sub_add_cancel (show n-j ≤ x by omega)] using
      (first_origin (i := x-(n-j)) (n := n) (q := j) (by omega) (by omega))
  have newSrc : origin (k+n) j (k+x) = x-(n-j) := by
    rw [show k+x = x-(n-j)+(k+n-j) by omega,first_origin (by omega) (by omega)]
  change t.roof (origin (k+n) j (k+x)) = m.roof (origin n j x)
  rw [newSrc,oldSrc]
  exact congrArg Layer.Summit.top (same_climb a idx).symm

theorem source_lift (pair : Pair c k m t) (a : Fan.Agree m t b)
    (lo : j < c) (le : c ≤ n) (endAt : b ≤ n) (hi : i < n+(b-j)) :
    Match c k (lifted m n j i) (lifted t (k+n) j (move c k i)) := by
  by_cases old : i < n+(c-j)
  · exact early_lift pair lo le old
  let x := i-(n-j)
  have idx : x < b := by unfold x;omega
  have gt : j < x := by unfold x;omega
  have tip := (pair.summit n).2
  rw [after _ le] at tip
  rw [after _ (by omega : c ≤ i)]
  have first : lifted m n j i = lifted m n j (x+(n-j)) := by
    rw [show x+(n-j) = i by unfold x;omega]
  rw [first,show k+i = x+(k+n-j) by unfold x;omega,first_lift m gt (by omega),
    first_lift t gt (by omega),tip.ht,same_col a (lo.trans (by omega) : j < b),
    same_col a idx,same_ascends a idx]
  exact ⟨rfl,fun _ _ => copy_bump lo le _ _⟩

theorem source_rebuild (pair : Pair c k m t) (a : Fan.Agree m t b)
    (le : c ≤ n) (endAt : b ≤ n) (lo : p.root < c) (e : SourceWindow c k n b p q) :
    SourceWindow c k n b (rebuild m n 1 p) (rebuild t (k+n) 1 q) := by
  refine ⟨e.1,fun i hi => ?_⟩
  simp only [rebuild,e.1,Nat.one_mul]
  refine read_eq ?_ e.2 hi 0
  intro x hx
  have h := bound c k x
  rw [read_tab (by omega),read_tab (by omega)]
  exact source_lift pair a lo le endAt hx

theorem source_resolve {m t : Layer} {p q : Output} (pair : Pair c k m t)
    (a : Fan.Agree m t b) (le : c ≤ n) (endAt : b ≤ n)
    (e : resolve m n 1 = some p) (f : resolve t (k+n) 1 = some q) (lo : p.root < c) :
    SourceWindow c k n b p q := by
  have tip := pair.summit n
  rw [after _ le] at tip
  rw [resolve] at e f
  split at e
  next active =>
    rw [dite_eq_left (by rw [tip.2.ht];exact active),tip.1] at f
    split at e
    next one =>
      rw [ite_eq_left one] at f
      obtain rfl := Option.some.inj e
      obtain rfl := Option.some.inj f
      exact source_terminal pair a le endAt active lo
    next ne =>
      rw [ite_eq_right ne] at f
      obtain ⟨o,s,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨v,u,rfl⟩ := Option.map_eq_some_iff.mp f
      exact source_rebuild pair a le endAt lo
        (source_resolve (p := o) (q := v) (pair_extract pair) (same_extract a) le endAt s u lo)
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

end Googology.Y.One.Spine.Insert
