import GoogologyProofs.Y.One.SpineDepthAnchor

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {n m l j p a : ℕ} {w : Word}

/-- A strict suffix minimum stays below every new settled column
while the pending digits exceed its successor. -/
theorem Trace.keep_minimum (t : Trace x i r) (z : x 0 = [1,n+3])
    (le : m ≤ l) (high : ∀ k, m ≤ k → k < l → a+1 < tip (x k))
    (start : ∀ q, p < q → q < (x m).length-1 → a < (initial (x m)).value q) :
    ∀ q, p < q → q < (x l).length-1 → a < (initial (x l)).value q := by
  induction le with
  | refl => exact start
  | @step k mk ih =>
    intro q pq ql
    by_cases old : q < (x k).length-1
    · rw [t.column z (Nat.le_succ k) old]
      exact ih (fun u hu lt => high u hu (by omega)) q pq old
    obtain ⟨v,e⟩ := t.prefix z k
    have bound := ((t.node z k).block_floor (t.step k) e).2
    have large := high k mk (Nat.lt_succ_self _)
    rw [← List.length_dropLast] at old ql
    rw [prefix_value_eq (List.dropLast_prefix _) ql,← e]
    rw [← e,List.length_append] at ql
    have ix : q-(x k).dropLast.length < v.length := by omega
    have floor := bound _ (List.getElem_mem ix)
    simp only [initial,List.getElem?_append_right (le_of_not_gt old),
      List.getElem?_eq_getElem ix,Option.getD_some]
    omega

/-- A jump of two leaves a unit edge at the old tip. To select a root
at or before its parent again, a strictly lower tip must intervene. -/
theorem Trace.drop_after_two (t : Trace x i r) (z : x 0 = [1,n+3]) (lt : m < l)
    (edge : (initial (x m)).parent ((x m).length-1) = some p)
    (diff : tip (x m) = (initial (x m)).value p + 2)
    (left : j ≤ p) (hit : RowScan.root (x l) = some j) :
    ∃ k, m < k ∧ k ≤ l ∧ tip (x k) < tip (x m) := by
  by_contra! avoid
  have high (k) (mk : m ≤ k) (kl : k ≤ l) : (initial (x m)).value p+1 < tip (x k) := by
    rcases mk.eq_or_lt with rfl|u
    · omega
    have := avoid k u kl
    omega
  have live := (Layer.hit edge).1
  have start (q) (pq : p < q) (qn : q < (x m).length-1) :
      (initial (x m)).value p < (initial (x m)).value q := by
    have pos := (anchored (legal (t.node z m).std)
      (show (x m).length = (x m).length-1+1 by omega)).pos q qn.le
    by_contra! small
    have bound : (initial (x m)).value q < tip (x m) := by omega
    exact pq.not_ge (seek_floor qn pos bound edge)
  have eq := t.column z lt.le live
  have keep := t.keep_minimum z lt.le (fun k mk kl => high k mk kl.le) start
  have endHigh := high l lt.le le_rfl
  have last : (x m).length < (x l).length := t.grows z lt
  have minimum (q) (pq : p < q) (ql : q < (x l).length) :
      (initial (x l)).value p < (initial (x l)).value q := by
    rw [eq]
    by_cases u : q < (x l).length-1
    · exact keep q pq u
    rw [show q = (x l).length-1 by omega]
    exact (Nat.lt_succ_self _).trans endHigh
  have gap := (t.node z l).suffix_separation hit left minimum (by rwa [eq]) live (by omega)
  have fixed := t.fixed_tip z lt
  omega

theorem Profile.row_one (h : Profile w j 0 1) (unit : (initial w).next.value j = 1) :
    ∃ p ≥ j, (initial w).parent (w.length-1) = some p ∧ tip w = (initial w).value p + 2 := by
  obtain ⟨ht,par,roof⟩ := h.direct
  let v := initial w
  let n := w.length-1
  have one : 1 < (v.col n).height := by rw [ht];decide
  have upper := v.split_value n 1 one
  rw [← ht,v.cap,roof,par] at upper
  change v.next.value n = 1 + v.next.value j at upper
  have p := v.edge n 0 (Nat.zero_lt_of_lt one)
  have e : v.next.parent n = some j := by rw [← par];exact v.edge n 1 one
  have le : j ≤ (v.col n).parent 0 := by
    rw [Layer.parent,Layer.seek] at e
    split at e
    next =>
      have addr : v.next.prior n = (v.col n).parent 0 := by
        change v.parent n = _ at p
        simp [Layer.next,p]
      rw [addr] at e
      split at e
      · exact (Option.some.inj e).symm.le
      · exact (Layer.seek_spec e).1.le
    · contradiction
  have lower := v.split_value n 0 (Nat.zero_lt_of_lt one)
  change tip w = v.next.value n + v.value ((v.col n).parent 0) at lower
  change v.next.value j = 1 at unit
  exact ⟨_,le,p,by rw [lower,upper,unit,Nat.add_comm]⟩

end Googology.Y.One.Spine
