import GoogologyProofs.Y.One.SpineFrontier

namespace Googology.Y.One.Spine

variable {w v p s u : Word} {a n : ℕ}

/-- The suffix added to the settled prefix cannot fall below a
supported level strictly below the old pending value. -/
theorem Chain.floor (f : Chain w.dropLast a) (g : Node w) (e : machine.Step v w)
    (big : a < tip w) (eq : w.dropLast ++ u = v.dropLast) : ∀ x ∈ u, a ≤ x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  let k := w.dropLast.length+i
  have inside : k < v.dropLast.length := by rw [← eq];simp [k,hi]
  have value : (initial v).value k = u[i] := by
    rw [prefix_value_eq (List.dropLast_prefix v) inside,← eq]
    simp [k,initial,List.getElem?_append_right,List.getElem?_eq_getElem hi]
  have ne := List.length_pos_iff.mpr f.single.1
  have small : w.length-1 ≤ k := by simp [k]
  have high : k < v.length := inside.trans_le (List.dropLast_prefix v).length_le
  rw [← value]
  generalize form : w.dropLast = y at f
  cases f with
  | base =>
    exact (g.child e).single.2 k (by unfold k;omega) high
  | @step p b s f h =>
    have sub : p ++ b :: s <+: w := form ▸ List.dropLast_prefix w
    have mark : (initial w).value p.length = b := by
      rw [prefix_value_eq sub (by simp)];simp [initial]
    have live : p.length < w.length-1 := by
      rw [← List.length_dropLast,form];simp
    have boundary : Boundary w p.length := by
      have pre : p ++ [b] <+: w := List.IsPrefix.trans (show p ++ [b] <+: p ++ b :: s from
        ⟨s,by simp⟩) sub
      refine ⟨by omega,?_,?_⟩
      · rw [prefix_difference pre (by simp)]
        exact f.unit (prefix_standard g.std pre)
      intro j l r
      rw [mark]
      by_cases last : j = w.length-1
      · rw [last];exact lt_trans (Nat.lt_succ_self _) big
      have inside' : j < (p ++ b :: s).length := by rw [← form,List.length_dropLast];omega
      rw [prefix_value_eq sub inside']
      exact Insert.above h l inside'
    obtain ⟨⟨d,c⟩,_,_,_,rfl⟩ := e
    rw [List.dropLast_concat] at inside
    rw [prefix_value_eq (show read w d <+: read w d ++ [c] from ⟨_,rfl⟩) inside]
    have r := boundary.read_above g live (by rw [mark];exact big) d (live.trans_le small) inside
    rwa [mark] at r

theorem frontier_step (g : Node w) (e : machine.Step v w) (h : Prime.Single w.dropLast)
    (gap : frontier w.dropLast < tip w) :
    frontier w.dropLast ≤ frontier v.dropLast ∧
      (tip w = frontier w.dropLast + 1 → frontier w.dropLast < frontier v.dropLast) := by
  obtain ⟨u,eq⟩ := g.settle e
  rw [List.append_assoc] at eq
  have high := (frontier_chain h).floor g e gap eq
  rw [← eq,frontier_append h.1]
  refine ⟨fold_floor le_rfl (fun x m => Nat.le_succ_of_le (high x m)),?_⟩
  intro one
  rw [one,Nat.add_sub_cancel,List.singleton_append,List.foldl_cons,advance,ite_eq_left le_rfl]
  exact fold_floor le_rfl fun x m => Nat.succ_le_succ (high x (List.mem_append_right _ m))

variable {x : ℕ → Word} {i b : ℕ → ℕ}

theorem Trace.frontier_progress (t : Trace x i b) (z : x 0 = [1,n+3])
    (gate : ∀ k, frontier (x (k+1)).dropLast < b k) (k : ℕ) :
    frontier (x k).dropLast ≤ frontier (x (k+1)).dropLast ∧
    (tip (x k) = frontier (x k).dropLast + 1 →
       frontier (x k).dropLast < frontier (x (k+1)).dropLast) := by
  apply frontier_step (t.node z k) (t.step k)
  · cases k with
    | zero => rw [z];change Prime.Single [1];exact ⟨by decide,by intro j l h;simp at h;omega⟩
    | succ k =>
      rw [(t k).2.2.2,List.dropLast_concat]
      exact (t.node z k).single_read (t k).1
  · cases k with
    | zero => rw [z];change 2 < n+3;omega
    | succ k =>
      have r := gate k
      rw [(t k).2.2.2] at r ⊢
      rwa [tip_end]

theorem Trace.frontier_mono (t : Trace x i b) (z : x 0 = [1,n+3])
    (gate : ∀ k, frontier (x (k+1)).dropLast < b k) :
    Monotone (fun k => frontier (x k).dropLast) :=
  monotone_nat_of_le_succ fun k => (t.frontier_progress z gate k).1

end Googology.Y.One.Spine
