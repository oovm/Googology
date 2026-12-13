import GoogologyProofs.Y.One.FanClimb

namespace Googology.Y.One.Fan
open Nest

abbrev level (k n d : ℕ) := Cascade.entry (k+n) d
abbrev wordAt (k n d : ℕ) := Cascade.branch k n d
abbrev startAt (k n d : ℕ) := k*2+n+d

theorem length (k n d) : (wordAt k n d).length = startAt k n d+1 := by
  simp [wordAt,Cascade.branch,Cascade.length,startAt];omega

theorem last (k n d) (tail : Word) :
    (initial (wordAt k n (d+1) ++ tail)).value (startAt k n d+1) = level k n (d+1) := by
  rw [← length,show wordAt k n (d+1) = wordAt k n d ++ [level k n (d+1)] from Cascade.next _ _ _]
  simp only [List.append_assoc,initial,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem profile (k n d) (tail : Word) (r) (hr : r ≤ k+n) :
    ((initial (wordAt k n d ++ tail)).atRow r).value (startAt k n d) =
      Cascade.entry (k+n-r) d := by
  induction d generalizing r tail with
  | zero =>
    rw [show wordAt k n 0 = Ray.branch k n by simp [wordAt,Cascade.branch],
      prefix_row _ _ _ (by rw [Cascade.length];exact Nat.lt_succ_self _),Cascade.start]
    exact (Cascade.profile k n n le_rfl).2.2 r hr
  | succ d ih =>
    have prev (s) (l : s ≤ k+n) :
        ((initial (wordAt k n (d+1) ++ tail)).atRow s).value (startAt k n d) =
          Cascade.entry (k+n-s) d := by
      rw [show wordAt k n (d+1) = wordAt k n d ++ [level k n (d+1)] from Cascade.next _ _ _,
        List.append_assoc]
      exact ih _ _ l
    exact (climb (j := startAt k n d) rfl prev (last k n d tail)).2.2 _ hr

theorem column (k n d) (tail : Word) :
    let m := initial (wordAt k n (d+1) ++ tail)
    let j := startAt k n d
    Full (m.col (j+1)) j (k+n) ∧ m.roof (j+1) = 1 := by
  have prev (s) (l : s ≤ k+n) :
      ((initial (wordAt k n (d+1) ++ tail)).atRow s).value (startAt k n d) =
        Cascade.entry (k+n-s) d := by
    rw [show wordAt k n (d+1) = wordAt k n d ++ [level k n (d+1)] from Cascade.next _ _ _,
      List.append_assoc]
    exact profile _ _ _ _ _ l
  obtain ⟨b,c,_⟩ := climb (j := startAt k n d) rfl prev (last k n d tail)
  exact ⟨b,c⟩

/-- The top row of this seed is the old first positive difference, not necessarily one. -/
def seedAt (d r : ℕ) := Cascade.entry (r+1) (d+1)

theorem cascade_shape (k n d) (l : 0 < k+n) :
    Shape (initial (wordAt k n (d+2))) (wordAt k n d).length 1 (k+n-1) (seedAt d) := by
  have b := column k n d [level k n (d+2)]
  have c := column k n (d+1) []
  have e : wordAt k n (d+1) ++ [level k n (d+2)] = wordAt k n (d+2) :=
    (Cascade.next k n (d+1)).symm
  simp only [e,List.append_nil] at b c
  rw [length]
  refine ⟨by decide,(Nat.sub_le _ _).trans b.1.1.ge,?_,?_⟩
  · intro r u
    have a := profile k n (d+1) [level k n (d+2)] r (by omega)
    rw [e,show k+n-r = (k+n-1-r)+1 by omega] at a
    exact a
  · intro i p q
    rw [show i = 1 by omega,show k+n-1+1 = k+n by omega]
    exact c

def lowerRow (k n d r : ℕ) := groups (seedAt d) (k+n-1) 0 r

theorem expand (k n d r) (l : 0 < k+n) :
    instruction (wordAt k n (d+2)) r = some (wordAt k n d ++ lowerRow k n d r) := by
  have h := cascade_shape k n d l
  have hw : Sequence.Legal (wordAt k n (d+2)) := legal (Cascade.node k n (d+2)).property
  have e : wordAt k n (d+2) =
      wordAt k n d ++ [level k n (d+1)] ++ [level k n (d+2)] := by
    rw [wordAt,Cascade.next,Cascade.next]
  rw [e] at h hw ⊢
  have pos : 1 < level k n (d+2) := by
    unfold level
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,Nat.add_comm 1 j]
    exact lt_of_le_of_lt (positive _ _) (entry_rise _ _)
  exact instruction_eq (n := 0) rfl h pos hw r

end Googology.Y.One.Fan
