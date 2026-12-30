module

public import GoogologyProofs.GrahamCube.Geometry
import Mathlib.Data.Fintype.EquivFin

/-! A certificate-free alternative for the fully permutation-invariant case.
Only five boxes on nine vertices are needed. The local lemma also works for
arbitrary embeddings and assumes no global symmetry. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Schur

/-- The five sums used in the two-colour Schur argument. -/
theorem five (a b c d e : Bool) :
    a = b ∨ b = d ∨ (a = c ∧ c = d) ∨ (a = d ∧ d = e) ∨ (b = c ∧ c = e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

variable {n : Nat}

/-- A single box, with the colours of its two side pairs and its diagonals. -/
def Tile (f : Coloring n) (x y z w : Vertex n) (p q r : Bool) : Prop :=
  Box x y z w ∧ f x y = p ∧ f x z = q ∧ f x w = r ∧ f y z = r ∧ f y w = q ∧ f z w = p

private theorem tile_plane {f : Coloring n} {x y z w : Vertex n} {p q r : Bool}
    (t : Tile f x y z w p q r) (a : p = q) (b : q = r) : HasPlane f := by
  subst p; subst q
  exact ⟨x,y,z,w,r,t.1.distinct,t.1.coplanar,t.2⟩

/-- The labels are five-bit masks. These five tiles use just 23 unordered
edges. Their colour requirements are local, with no condition on other edges. -/
theorem nine_vertices {f : Coloring n} (u : Nat → Vertex n) (a b c d e : Bool)
    (t11 : Tile f (u 0) (u 1) (u 2) (u 3) a a b)
    (t22 : Tile f (u 0) (u 3) (u 20) (u 23) b b d)
    (t13 : Tile f (u 0) (u 1) (u 28) (u 29) a c d)
    (t14 : Tile f (u 1) (u 3) (u 28) (u 30) a d e)
    (t23 : Tile f (u 1) (u 2) (u 29) (u 30) b c e) : HasPlane f := by
  rcases five a b c d e with h|h|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · exact tile_plane t11 rfl h
  · exact tile_plane t22 rfl h
  · exact tile_plane t13 h g
  · exact tile_plane t14 h g
  · exact tile_plane t23 h g

/-- Pair each of the five bits with its complement; all vertices weigh five. -/
def point (k : Nat) : Vertex 10 := fun i =>
  if i.val < 5 then k.testBit i.val else !(k.testBit (i.val - 5))

private def histogram (x y : Vertex 10) (t : Bool × Bool) : Nat :=
  Fintype.card {i : Fin 10 // (x i, y i) = t}

private theorem match_edges {f : Coloring 10} (h : ∀ σ, Invariant f σ)
    {x y z w : Vertex 10} (same : ∀ t, histogram x y t = histogram z w t) : f x y = f z w := by
  let a := fun i => (x i, y i)
  let b := fun i => (z i, w i)
  let g (t : Bool × Bool) : {i // a i = t} ≃ {i // b i = t} := Fintype.equivOfCardEq (same t)
  let σ := (Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv b))
  have p (i : Fin 10) : (z (σ i), w (σ i)) = (x i, y i) := (g (a i) ⟨i,rfl⟩).property
  have l : z ∘ σ = x := funext fun i => congrArg Prod.fst (p i)
  have r : w ∘ σ = y := funext fun i => congrArg Prod.snd (p i)
  simpa only [l,r] using h σ z w

private instance (x y z w : Vertex 10) : Decidable (Box x y z w) := by
  unfold Box Pattern
  infer_instance

set_option maxHeartbeats 2000000 in
/-- A second ten-dimensional proof, without the resolution trace. The
five colours are represented by masks of weights one through five. -/
theorem symmetric_ten {f : Coloring 10} (h : ∀ σ, Invariant f σ) : HasPlane f := by
  let col := fun k => f (point 0) (point k)
  apply nine_vertices point (col 1) (col 3) (col 28) (col 23) (col 31) <;>
    refine ⟨by decide +kernel,?_,?_,?_,?_,?_,?_⟩ <;>
    first | rfl | apply match_edges h; rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel


end GoogologyProofs.GrahamCube.Schur
