module

public import GoogologyProofs.GrahamCube.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-! The nine-dimensional construction: arbitrary colour on odd distances;
on even distances flip the weight parity exactly at distances four and six. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube
variable {n : Nat}

def weight (x : Vertex n) : Nat := ∑ i, (x i).toNat

def distance (x y : Vertex n) : Nat := ∑ i, (x i ^^ y i).toNat

private theorem parity (x y : Vertex n) :
    (weight x + weight y) % 2 = distance x y % 2 := by
  have h : weight x + weight y = distance x y +
      ((∑ i, (x i && y i).toNat) + (∑ i, (x i && y i).toNat)) := by
    unfold weight distance
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> rfl
  omega

private theorem distance_pos {x y : Vertex n} (h : x ≠ y) : 0 < distance x y := by
  apply Nat.pos_of_ne_zero
  intro e
  apply h; funext i
  have he := Finset.sum_eq_zero_iff.mp e i (Finset.mem_univ _)
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at he ⊢

private theorem distance_le (x y : Vertex n) : distance x y ≤ n := by
  unfold distance
  calc
    _ ≤ ∑ _i : Fin n, (1 : Nat) := Finset.sum_le_sum fun i _ => by cases x i ^^ y i <;> decide
    _ = n := by simp

theorem Box.distances {x y z w : Vertex n} (h : Box x y z w) :
    distance z w = distance x y ∧ distance y w = distance x z ∧
    distance x w = distance x y + distance x z ∧ distance y z = distance x y + distance x z := by
  unfold distance
  simp only [← Finset.sum_add_distrib]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    rcases h.2.2 i with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;>
    simp [Bool.xor_comm]

def band (d : Nat) : Bool := d == 4 || d == 6

def shade (u d : Nat) : Bool :=
  if d % 2 = 0 then (u % 2 == 1) ^^ band d else false

def nineColor (x y : Vertex n) : Bool := shade (weight x) (distance x y)

theorem nine_undirected : Undirected (nineColor (n := n)) := by
  intro x y
  have h : distance y x = distance x y := by simp [distance, Bool.xor_comm]
  unfold nineColor shade
  rw [h]
  split
  · rw [show weight x % 2 = weight y % 2 by have := parity x y; omega]
  · rfl

theorem nine_invariant (σ : Equiv.Perm (Fin n)) : Invariant nineColor σ := by
  intro x y
  unfold nineColor weight distance
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i).toNat), Equiv.sum_comp σ (fun i => (x i ^^ y i).toNat)]

private theorem same_parity {u v d : Nat} (e : d % 2 = 0) (h : shade u d = shade v d) :
    u % 2 = v % 2 := by
  simp [shade,e] at h
  omega

/-- The even lengths 2,4,6,8 have band values 0,1,1,0 (Schur colouring). -/
theorem schur_four {p q : Nat} (hp : 0 < p) (hq : 0 < q) (lim : p + q ≤ 9)
    (ep : p % 2 = 0) (eq : q % 2 = 0) (a : band p = band q) (b : band p = band (p+q)) : False := by
  have ap : (p = 4 ∨ p = 6) ↔ (q = 4 ∨ q = 6) := by simp [← show ∀ d, band d = true ↔ d = 4 ∨ d = 6 by intro d; simp [band], a]
  have bp : (p = 4 ∨ p = 6) ↔ (p+q = 4 ∨ p+q = 6) := by simp [← show ∀ d, band d = true ↔ d = 4 ∨ d = 6 by intro d; simp [band], b]
  omega

theorem nine_avoids (hn : n ≤ 9) : ¬ HasPlane (nineColor (n := n)) := by
  rw [hasPlane_iff_boxes nine_undirected]
  rintro ⟨x,y,z,w,b,h,xy,xz,xw,yz,yw,zw⟩
  obtain ⟨a,d,e,f⟩ := h.distances
  unfold nineColor at *
  rw [a] at zw
  rw [d] at yw
  rw [e] at xw
  rw [f] at yz
  have px := parity x y
  have qx := parity x z
  have pq : distance x y % 2 = 0 → distance x z % 2 = 0 := by
    intro ep
    have := same_parity ep (xy.trans zw.symm)
    omega
  have qp : distance x z % 2 = 0 → distance x y % 2 = 0 := by
    intro eq
    have := same_parity eq (xz.trans yw.symm)
    omega
  have ep : distance x y % 2 = 0 := by
    by_contra ne
    have ed : (distance x y + distance x z) % 2 = 0 := by omega
    have := same_parity ed (xw.trans yz.symm)
    omega
  have eq := pq ep
  have ed : (distance x y + distance x z) % 2 = 0 := by omega
  apply schur_four (distance_pos h.1) (distance_pos h.2.1) (by have := distance_le x w; omega) ep eq
  · simpa [shade,ep,eq] using xy.trans xz.symm
  · simpa [shade,ep,ed] using xy.trans xw.symm

end GoogologyProofs.GrahamCube
