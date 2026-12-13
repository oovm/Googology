import GoogologyProofs.Z2.EpsilonLower

noncomputable section
namespace Googology.Z2.EpsilonOrder
open Ordinal Digits
open Seeded (Base)

/-- A marker contributes one copy of itself. Ordinary coefficients are
doubled so the first use of a marker is already strictly above it. -/
def vector (x i : ℕ) := if Base x then (if i = x then 1 else 0) else 2 * digit x i

theorem vector_support (x) : FiniteDigits (vector x) := by
  refine ⟨x+1, fun i l => ?_⟩
  simp [vector,show i ≠ x by omega,Hereditary.outside (show x ≤ x from le_rfl)
    (show ¬i < x by omega)]

variable (Q : Presentation) (u : Unbounded Q)

theorem below_marker {x y} (b : Base y) (e : (presentation Q u).earlier x y) :
    Less (presentation Q u) (vector x) (vector y) := by
  let P := presentation Q u
  have low (i) (h : vector x i ≠ 0) : P.earlier i y := by
    by_cases a : Base x
    · have g : i = x := by by_contra t;simp [vector,a,t] at h
      exact g.symm ▸ e
    · have l : 0 < digit x i := Nat.pos_of_ne_zero (fun t => by simp [vector,a,t] at h)
      have w : Cut Q y.unpair.2 x := (rank_cut Q u).mp
        ((typein_lt_typein _).mpr (by rw [← as_mark b];exact e))
      have k := (rank_cut Q u).mpr ((cut_digit Q _ a).mp w i l)
      have t := (typein_lt_typein _).mp k
      rwa [← as_mark b] at t
  refine ⟨y,?_,fun i h => ?_⟩
  · have z : vector x y = 0 :=
      Classical.byContradiction fun n => P.wf.irrefl.irrefl _ (low _ n)
    rw [z];simp [vector,b]
  · have ne : i ≠ y := by rintro rfl;exact P.wf.irrefl.irrefl _ h
    have z : vector x i = 0 :=
      Classical.byContradiction fun n => P.wf.irrefl.irrefl _ (P.trans h (low _ n))
    rw [z];simp [vector,b,ne]

theorem above_marker {x y} (a : Base x) (b : ¬Base y) (e : (presentation Q u).earlier x y) :
    Less (presentation Q u) (vector x) (vector y) := by
  let P := presentation Q u
  have n := (from_mark Q a b).mp (by rw [← order_eq Q u];exact e)
  rw [cut_digit Q _ b] at n
  push Not at n
  obtain ⟨k,l,d⟩ := n
  obtain ⟨i,_,p,m⟩ := Radix.max_pos (Radix.Axis.ofPresentation P) y (fun _ => True)
    ⟨k,trivial,l⟩
  have t : ¬P.earlier i x := by
    intro h
    have z : P.earlier k x := by
      rcases P.linear k i with g|rfl|g
      · exact P.trans g h
      · exact h
      · exact (m k trivial l g).elim
    apply d
    apply (to_mark Q _ _).mp
    rw [← as_mark a,← order_eq Q u]
    exact z
  refine ⟨i,?_,fun j h => ?_⟩
  · simp only [vector,ite_eq_left a,ite_eq_right b];split <;> omega
  · have ne : j ≠ x := by rintro rfl;exact t h
    have z := Nat.eq_zero_of_not_pos (fun g => m j trivial g h)
    simp [vector,a,b,ne,z]

theorem decompose {x y} (h : (presentation Q u).earlier x y) :
    Less (presentation Q u) (vector x) (vector y) ∨ (vector x = vector y ∧ x < y) := by
  by_cases b : Base y
  · exact .inl (below_marker Q u b h)
  by_cases a : Base x
  · exact .inl (above_marker Q u a b h)
  rw [order_eq,ordinary Q a b,← order_eq Q u] at h
  rcases h with ⟨i,l,e⟩|⟨e,l⟩
  · exact .inl ⟨i,by simp [vector,a,b,l],fun j g => by simp [vector,a,b,e j g]⟩
  · exact .inr ⟨funext fun i => by simp [vector,a,b,e],l⟩

theorem restrict_rank {x : ℕ} {b : O} (l : b ≤ (presentation Q u).height)
    (h : Below (presentation Q u) b (vector x)) :
    typein (presentation Q u).earlier x ≤ ω * ω ^ b := by
  let P := presentation Q u
  obtain ⟨w,e⟩ := measure P b l
  let _ := w
  let A := {y // P.earlier y x}
  let L := Subrel P.earlier (fun y => P.earlier y x)
  let B := Digits.Earlier P b
  let D := Prod.Lex B (fun i j : ℕ => i < j)
  have keep (y : A) : Below P b (vector y.val) := by
    rcases decompose Q u y.property with t | ⟨v,_⟩
    · exact bounded_left h t
    · rwa [v]
  let f := fun y : A => (⟨vector y.val,vector_support _,keep y⟩ : Slice P b)
  have mono : ∀ y z : A, L y z → D (f y,y.val) (f z,z.val) := by
    intro y z g
    rcases decompose Q u (x := y.val) (y := z.val) g with t | ⟨v,k⟩
    · exact .left _ _ t
    · have eq : f y = f z := Subtype.ext v
      rw [eq]
      exact .right _ k
  let emb : L ↪r D := RelEmbedding.ofMonotone (fun y => (f y,y.val)) mono
  have bound := emb.ordinal_type_le
  unfold L D B at bound
  rw [type_subrel,type_prod_lex,type_nat_lt,e] at bound
  exact bound

end Googology.Z2.EpsilonOrder
