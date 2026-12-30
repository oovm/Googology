module
public import GoogologyProofs.GrahamCube.Tail191

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid.Tail

theorem reset {n : Nat} (f : Coloring n) (sym : Undirected f)
    (h : ∀ c : Coloring n, Undirected c → (∀ x, c x x = false) → HasPlane c) : HasPlane f := by
  classical
  let g : Coloring n := fun x y => if x = y then false else f x y
  have sg : Undirected g := by
    intro x y
    by_cases e : x = y
    · subst y; rfl
    · simp only [g,ite_eq_right e,ite_eq_right (Ne.symm e),sym x y]
  obtain ⟨x,y,z,w,b,d,p,m⟩ := h g sg (fun x => ite_eq_left rfl)
  refine ⟨x,y,z,w,b,d,p,?_⟩
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := d
  simpa only [Six,g,ite_eq_right xy,ite_eq_right xz,ite_eq_right xw,ite_eq_right yz,ite_eq_right yw,ite_eq_right zw] using m

theorem force191 (lemma6 : NineOne) : Forces (B 191) := by
  intro f sym
  apply reset f sym
  intro c sc loops
  obtain ⟨s⟩ := four (l := 191) c sc loops
  exact transfer191 s lemma6 sc loops

private theorem step_le {k l m : Nat} (e : l ≤ m) : step k l ≤ Grid.step k m := by
  have bound : H k l ≤ 2 ^ (k+m) * 2 ^ (k+m) := by
    rw [← Nat.mul_pow, show 2 * 2 = 4 by decide, Nat.pow_add]
    exact le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) e)))
  exact Nat.add_le_add (Nat.add_le_add_right bound _) e

theorem B_lt {l : Nat} (small : 10 ≤ l) (big : 4*l < 65536) : B l < tower 8 := by
  refine lt_of_le_of_lt ?_ (budget_lt small big)
  exact step_le (step_le (step_le (step_le le_rfl)))

theorem minimum191 (lemma6 : NineOne) :
    ∃ d, Forces d ∧ (∀ k, Forces k → d ≤ k) ∧ d ≤ B 191 ∧ B 191 < tower 8 := by
  classical
  have ex : ∃ d, Forces d := ⟨_,force191 lemma6⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h,
    Nat.find_min' ex (force191 lemma6),B_lt (by decide) (by decide)⟩

end GoogologyProofs.GrahamCube.Grid.Tail
