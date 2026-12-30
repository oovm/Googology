import GoogologyProofs.GrahamCube.Translations

/-! Why signed-direction homogenization alone does not give the seven-cube
hypothesis. This is a separation of colour constraints, not a lower bound. -/

namespace GoogologyProofs.GrahamCube
variable {n : Nat}

def Directional (c : Coloring n) : Prop := ∀ x y z w,
  (∀ i, ((x i).toNat : ℤ) - (y i).toNat = ((z i).toNat : ℤ) - (w i).toNat) →
  c x y = c z w

/-- True exactly on comparable vertex pairs in the Boolean lattice. -/
def comparable (x y : Vertex n) : Bool :=
  decide ((∀ i, (x i).toNat ≤ (y i).toNat) ∨ (∀ i, (y i).toNat ≤ (x i).toNat))

theorem direction_gap {s : Fin 3 → Fin n} (inj : Function.Injective s) :
    Undirected (comparable (n := n)) ∧ Directional (comparable (n := n)) ∧
    ¬ Translations comparable s := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp [comparable,or_comm]
  · intro x y z w h
    have f (i : Fin n) : (x i).toNat ≤ (y i).toNat ↔ (z i).toNat ≤ (w i).toNat := by
      have := h i; omega
    have g (i : Fin n) : (y i).toNat ≤ (x i).toNat ↔ (w i).toNat ≤ (z i).toNat := by
      have := h i; omega
    simp only [comparable,f,g]
  · intro tr
    have h := tr 0 (fun _ => false) (fun _ => true)
    simp only [comparable,Bool.toNat_false,Bool.toNat_true,Nat.zero_le,implies_true,true_or,
      decide_true,decide_eq_true_eq] at h
    rcases h with h|h
    · simpa [toggle] using h (s 0)
    · have e : s 1 ≠ s 0 := inj.ne (by decide)
      simpa [toggle,e] using h (s 1)

end GoogologyProofs.GrahamCube
