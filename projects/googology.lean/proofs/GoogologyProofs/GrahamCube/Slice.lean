module

public import GoogologyProofs.GrahamCube.Geometry

/-! A seven-dimensional slice. Coordinates 0,1,2 are paired with 7,8,9.
Swapping each pair separately acts as a simultaneous low-bit translation. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube

def left (i : Fin 3) : Fin 10 := ⟨i.val, by omega⟩
def right (i : Fin 3) : Fin 10 := ⟨i.val + 7, by omega⟩

def ThreeSwaps {n : Nat} (c : Coloring n) (slot : Fin 10 → Fin n) : Prop :=
  ∀ i : Fin 3, Invariant c (Equiv.swap (slot (left i)) (slot (right i)))

namespace Slice

def embed (x : Nat) : Vertex 10 := fun i =>
  if i.val < 7 then x.testBit i.val else !(x.testBit (i.val - 7))

private theorem embed_inj {x y : Nat} (hx : x < 128) (hy : y < 128)
    (h : embed x = embed y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · simpa [embed, hi] using congrFun h ⟨i, by omega⟩
  · have bound : 128 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) (show 7 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le bound),Nat.testBit_lt_two_pow (hy.trans_le bound)]

theorem valid_box {x y z w : Nat} (ok : Valid x y z w) :
    Box (embed x) (embed y) (embed z) (embed w) := by
  obtain ⟨hx,hy,hz,_,xy,xz,dis,diag⟩ := ok
  refine ⟨fun h => xy (embed_inj hx hy h),fun h => xz (embed_inj hx hz h),fun i => ?_⟩
  have pat (j : Nat) : Pattern (x.testBit j) (y.testBit j) (z.testBit j) (w.testBit j) := by
    have d := congrArg (fun a : Nat => a.testBit j) dis
    have e := congrArg (fun a : Nat => a.testBit j) diag
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at d e
    rw [← e]
    revert d
    cases x.testBit j <;> cases y.testBit j <;> cases z.testBit j <;> simp [Pattern]
  unfold embed
  split
  · exact pat _
  · rcases pat (i.val - 7) with ⟨a,b⟩|⟨a,b⟩ <;> simp [Pattern,a,b]

theorem flip (x : Nat) (i : Fin 3) : embed (x ^^^ 2^i.val) =
    embed x ∘ Equiv.swap (left i) (right i) := by
  funext j
  simp only [Function.comp_apply,Equiv.swap_apply_def,left,right,Fin.ext_iff]
  split
  · next h => simp [embed, h, Nat.testBit_xor, show i.val < 7 by omega]
  · split
    · next h => simp [embed, h, Nat.testBit_xor, show i.val < 7 by omega]
    · unfold embed
      split
      · simp [Nat.testBit_xor, show i.val ≠ j.val by omega]
      · simp [Nat.testBit_xor, show i.val ≠ j.val - 7 by omega]

variable {c : Coloring 10}

/-- Only the edges inside the 128-vertex slice are constrained. -/
def Local (c : Coloring 10) : Prop := ∀ (i : Fin 3) (x y : Nat),
  c (embed (x ^^^ 2^i.val)) (embed (y ^^^ 2^i.val)) = c (embed x) (embed y)

theorem of_swaps (h : ThreeSwaps c id) : Local c := by
  intro i x y
  rw [flip,flip]; exact h i _ _

private theorem translate (h : Local c) (x y t : Nat) (ht : t < 8) :
    c (embed (x ^^^ t)) (embed (y ^^^ t)) = c (embed x) (embed y) := by
  have add (u v a b : Nat)
      (ha : ∀ r s, c (embed (r ^^^ a)) (embed (s ^^^ a)) = c (embed r) (embed s))
      (hb : ∀ r s, c (embed (r ^^^ b)) (embed (s ^^^ b)) = c (embed r) (embed s)) :
      c (embed (u ^^^ (a ^^^ b))) (embed (v ^^^ (a ^^^ b))) = c (embed u) (embed v) := by
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, hb, ha]
  have a : ∀ u v, c (embed (u ^^^ 1)) (embed (v ^^^ 1)) = c (embed u) (embed v) := h 0
  have b : ∀ u v, c (embed (u ^^^ 2)) (embed (v ^^^ 2)) = c (embed u) (embed v) := h 1
  have d : ∀ u v, c (embed (u ^^^ 4)) (embed (v ^^^ 4)) = c (embed u) (embed v) := h 2
  have ts : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · exact a x y
  · exact b x y
  · exact add x y 1 2 a b
  · exact d x y
  · exact add x y 1 4 a d
  · exact add x y 2 4 b d
  · exact add x y 3 4 (fun u v => add u v 1 2 a b) d

private theorem high_low (x y : Nat) :
    y ^^^ (x % 8) = y / 8 * 8 + (x ^^^ y) % 8 := by
  have d : (y ^^^ (x % 8)) / 8 = y / 8 := by
    rw [show 8 = 2^3 by rfl,Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.xor_zero]
  have m : (y ^^^ (x % 8)) % 8 = (x ^^^ y) % 8 := by
    rw [show 8 = 2^3 by rfl,Nat.xor_mod_two_pow, Nat.mod_mod, Nat.xor_mod_two_pow,Nat.xor_comm]
  omega

def raw (c : Coloring 10) (k : Nat) :=
  c (embed (k / 128 * 8)) (embed ((k / 8) % 16 * 8 + k % 8))

private theorem ordered (h : Local c) {x y : Nat} (le : x / 8 ≤ y / 8) (hy : y < 128) :
    raw c (orbit x y) = c (embed x) (embed y) := by
  have e := translate h x y (x % 8) (Nat.mod_lt _ (by decide))
  rw [high_low, Nat.xor_self, Nat.zero_mod, Nat.add_zero, high_low] at e
  unfold raw orbit
  rw [min_eq_left le, max_eq_right le]
  convert e using 2 <;> congr 1 <;> omega

theorem factor (sym : Undirected c) (h : Local c) {x y : Nat} (hx : x < 128) (hy : y < 128) :
    raw c (orbit x y) = c (embed x) (embed y) := by
  rcases le_total (x/8) (y/8) with le|le
  · exact ordered h le hy
  · rw [show orbit x y = orbit y x by unfold orbit; rw [min_comm,max_comm,Nat.xor_comm],sym (embed x)]
    exact ordered h le hx

end Slice
end GoogologyProofs.GrahamCube
