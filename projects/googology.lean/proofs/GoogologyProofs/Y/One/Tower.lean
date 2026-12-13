import GoogologyProofs.Y.One.LadderLimit

noncomputable section
namespace Googology.Y.One.Tower
open Batch Prime Graft Triangle Ordinal Double

def Context : ℕ → List ℕ → Prop
  | 0, _ => True
  | n+1, p => ∃ w v, p = w ++ v ∧ Rooted v (n+2)

/-- Each level acts on the factor produced one level below. -/
def Acts : ℕ → List ℕ → Ordinal.{0} → Prop
  | 0, v, α => Factor v α
  | n+1, v, α => ∀ {w β}, Rooted w (n+2) → 1 < β → Acts n w β → Acts n (w ++ v) (β ^ α)

variable {n k j : ℕ} {w v : List ℕ} {α β : Ordinal.{0}}

theorem extend (r : Rooted w k) (h : ∀ i, i < v.length → k < v[i]?.getD 1) : Rooted (w ++ v) k := by
  have l : 0 < w.length := List.length_pos_iff.mpr (by intro e;have := r.2.1;simp [e] at this)
  refine ⟨r.1,?_,fun i a b => ?_⟩
  · rw [List.head?_eq_getElem?,List.getElem?_append_left l,← List.head?_eq_getElem?];exact r.2.1
  · by_cases u : i < w.length
    · rw [List.getElem?_append_left u];exact r.2.2 _ a u
    rw [List.getElem?_append_right (by omega)]
    rw [List.length_append] at b
    exact h _ (by omega)

theorem all_gt (r : Rooted v (k+1)) (i) (h : i < v.length) : k < v[i]?.getD 1 := by
  cases i with
  | zero => rw [← List.head?_eq_getElem?,r.2.1];exact Nat.lt_succ_self _
  | succ i => exact lt_trans (Nat.lt_succ_self _) (r.2.2 _ (by omega) h)

theorem extend_copies (a : Rooted w k) (r : Rooted v (k+1)) (d) : Rooted (w ++ copies v d) k := by
  induction d with
  | zero => exact extend a (all_gt r)
  | succ d ih => rw [copies_succ,← List.append_assoc];exact extend ih (all_gt r)

theorem Acts.finite (f : Acts n v α) (h : 1 < α) (r : Rooted v (n+2)) (d : ℕ) :
    Acts n (copies v d) (α ^ (d+1)) := by
  cases n with
  | zero => exact Factor.finite f d
  | succ n =>
    rw [Acts] at f
    induction d with
    | zero => rw [pow_one];exact f
    | succ d ih =>
      rw [Acts] at ih ⊢
      intro w β a b c
      rw [copies_succ,← List.append_assoc,pow_succ α (d+1),opow_mul]
      exact f (extend_copies a r d) (one_lt_opow.mpr ⟨b,(pow_pos (zero_lt_one.trans h) _).ne'⟩) (ih a b c)

theorem Acts.limit (len : v.length = j+1) (big : 2 < (initial v).value j)
    (f : ℕ → List ℕ) (r : ℕ → Ordinal.{0})
    (run : ∀ p, Context n p → Sequence.Legal (p ++ v) → ∀ d,
      instruction (p ++ v) d = some (p ++ f d))
    (ih : ∀ d, Acts n (f d) (r d)) : Acts n v (⨆ d, r d) := by
  induction n generalizing v j r f with
  | zero =>
    rw [Acts]
    intro p z a e
    have sz : (word z).length = (word p).length+j+1 := by rw [e,List.length_append,len,Nat.add_assoc]
    have high : 2 < (initial (word z)).value ((word p).length+j) := by
      rw [e]
      simpa [initial,List.getElem?_append_right] using big
    rw [Ordinal.mul_iSup]
    apply evaluate sz high
    intro d
    have hw : Sequence.Legal (word p ++ v) := e ▸ legal z.val.property
    have b : raw.exec (word z) d (word p ++ f d) := ⟨z.property.1,by rw [e];exact run _ trivial hw d⟩
    let y : State := ⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property sz high b⟩
    have g : Factor (f d) (r d) := ih d
    exact ⟨y,b,g a (z := y) rfl⟩
  | succ n rec =>
    rw [Acts]
    intro w β a b c
    have eq : β ^ (⨆ d, r d) = ⨆ d, β ^ r d :=
      (isNormal_opow b).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [eq]
    refine rec (j := w.length+j) (by simp [len,Nat.add_assoc])
      (by simpa [initial,List.getElem?_append_right] using big) (fun d => w ++ f d) _ ?_ ?_
    · intro p _ hw d
      rw [← List.append_assoc] at hw
      rw [← List.append_assoc,run _ ⟨p,w,rfl,a⟩ hw,List.append_assoc]
    · intro d
      exact ih d a b c

theorem Acts.iterate (f : Acts n v α) (h : 1 < α) (r : Rooted v (n+2)) :
    Acts n (v ++ [n+2+1]) (α ^ ω) := by
  rw [← omega_sup (zero_lt_one.trans h)]
  refine Acts.limit (j := v.length) (by simp) (by simp [initial]) (copies v) _ ?_ (f.finite h r)
  intro p _ _ d
  rw [← List.append_assoc];exact repeat_eq r p d

end Googology.Y.One.Tower
