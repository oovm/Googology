import GoogologyProofs.Y.One.SpineForkTest

namespace Googology.Y.One.Spine

variable {tail : ℕ → Word} {p w z t : Word} {j q b : ℕ}

/-- The next head is at most one width away. All entries strictly
after that head are greater than it, including those in other blocks. -/
theorem Node.minimum_of_window (g : Node w) (hard : ¬Plain w)
    (root : RowScan.root w = some q) (lt : q < w.length-1)
    (window : ∀ i, j < i → i ≤ j + (w.length-1-q) → digit w j < digit w i) :
    ∀ i > j, digit w j < digit w i := by
  let W := w.length-1-q
  let h := j / W + 1
  have bounds : j < h*W ∧ h*W ≤ j+W := by
    have eq := Nat.mod_add_div j W
    have rem := Nat.mod_lt j (show 0 < W by unfold W;omega)
    unfold h
    rw [Nat.succ_mul,Nat.mul_comm (j/W)]
    omega
  intro i ji
  rcases le_or_gt i (h*W) with le|gt
  · exact window i ji (le.trans bounds.2)
  exact (window _ bounds.1 bounds.2).trans (g.head_strict hard root gt)

/-- The finite comparison is made on the same stable prefix, not
on a possibly different visit for each of the following positions. -/
theorem FollowsStream.window (f : FollowsStream p tail w) (g : Node w)
    (st : StablePrefix tail (z ++ b :: t)) (high : ∀ y ∈ t, b < y)
    (size : w.length ≤ (p ++ z).length) (len : w.length-1+j = (p ++ z).length) :
    ∀ i, j < i → i ≤ j+t.length → b < digit w i := by
  intro i ji endAt
  let n := i-j-1
  have ix : n < t.length := by unfold n;omega
  let u := z ++ b :: t.take n
  have pre : u ++ [t[n]] <+: z ++ b :: t := by
    refine ⟨t.drop (n+1),?_⟩
    simp only [u,List.append_assoc,List.cons_append,List.nil_append]
    rw [← List.drop_eq_getElem_cons ix,List.take_append_drop]
  have lengthU : (p ++ u).length = (p ++ z).length + (n+1) := by
    simp only [u,List.length_append,List.length_cons,List.length_take,Nat.min_eq_left ix.le]
    omega
  obtain ⟨l,_,_,eq,val⟩ := f.digit_at g.std g.active (st.sub pre) (by omega)
  have id : l = i := by unfold n at lengthU;omega
  rw [← id,val]
  exact high _ (List.getElem_mem ix)

def Permanent (tail : ℕ → Word) (z : Word) (b : ℕ) : Prop :=
  ∀ v, StablePrefix tail (z ++ b :: v) → ∀ y ∈ v, b < y

theorem FollowsStream.permanent (f : FollowsStream p tail w) (g : Node w)
    (hard : ¬Plain w) (root : RowScan.root w = some q) (lt : q < w.length-1)
    (st : StablePrefix tail (z ++ b :: t)) (high : ∀ y ∈ t, b < y)
    (size : w.length ≤ (p ++ z).length) (wide : w.length-1-q ≤ t.length) :
    Permanent tail z b := by
  have stage := st.sub (show z ++ [b] <+: z ++ b :: t from ⟨t,by simp⟩)
  obtain ⟨j,_,eq,len,rfl⟩ := f.digit_at g.std g.active stage size
  have window := f.window g st high size len
  have min := g.minimum_of_window (j := j) hard root lt (fun i l h => window i l (by omega))
  exact fun _ stable => f.after_minimum g eq min stable

end Googology.Y.One.Spine
