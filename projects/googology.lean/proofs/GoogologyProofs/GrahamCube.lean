import GoogologyProofs.GrahamCube.Lower
import GoogologyProofs.GrahamCube.Schur
import GoogologyProofs.GrahamCube.Direction

/-! Exact thresholds for three symmetry classes in Graham's hypercube problem.
A colouring means an undirected complete graph, including both diagonals of a box.
The value on a loop is ignored (it may always be set to a constant). -/

namespace GoogologyProofs.GrahamCube

/-- All permutations of the coordinates preserve the colouring. -/
def ForcesPerm (n : Nat) : Prop :=
  ∀ c : Coloring n, Undirected c → (∀ σ, Invariant c σ) → HasPlane c

/-- The six images in order form pairs (0,3), (1,4), (2,5). -/
def PreservesPairs {n : Nat} (c : Coloring n) (s : Fin 6 → Fin n) : Prop :=
  ∀ i : Fin 3, Invariant c (Equiv.swap (s (i.castAdd 3)) (s (i.addNat 3)))

/-- A specified triple of disjoint coordinate transpositions. -/
theorem threshold {n : Nat} {s : Fin 6 → Fin n} (inj : Function.Injective s) :
    (∀ c : Coloring n, Undirected c → PreservesPairs c s → HasPlane c) ↔ 10 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact nine_avoids (by omega : n ≤ 9) (h nineColor nine_undirected (fun _ => nine_invariant _))
  · intro hn c sym h
    let inc : Fin 10 → Fin n := fun j => ⟨j.val,by omega⟩
    have hi : Function.Injective inc := fun _ _ e => Fin.ext (congrArg (fun j : Fin n => j.val) e)
    let ix : Fin 6 → Fin 10 := fun j => ⟨if j.val < 3 then j.val else j.val + 4,by split <;> omega⟩
    have hx : Function.Injective ix := by
      intro i j e
      have := congrArg Fin.val e
      simp only [ix] at this
      exact Fin.ext (by split_ifs at this <;> omega)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (inc ∘ ix) s (hi.comp hx) inj
    apply three_swaps sym (σ.injective.comp hi)
    intro i
    have l : ix (i.castAdd 3) = left i := by
      apply Fin.ext; simp [ix,left,i.isLt]
    have r : ix (i.addNat 3) = right i := by
      apply Fin.ext; simp [ix,right,Fin.addNat]
    simpa only [Function.comp_apply,l,r] using
      (show Invariant c (Equiv.swap (σ ((inc ∘ ix) (i.castAdd 3))) (σ ((inc ∘ ix) (i.addNat 3)))) by
        rw [hσ,hσ]; exact h i)

theorem perm_threshold (n : Nat) : ForcesPerm n ↔ 10 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact nine_avoids (by omega : n ≤ 9) (h nineColor nine_undirected nine_invariant)
  · intro hn c sym h
    let inc : Fin 10 → Fin n := fun j => ⟨j.val,by omega⟩
    have hi : Function.Injective inc := fun _ _ e => Fin.ext (congrArg (fun j : Fin n => j.val) e)
    exact three_swaps sym hi (fun _ => h _)

end GoogologyProofs.GrahamCube
