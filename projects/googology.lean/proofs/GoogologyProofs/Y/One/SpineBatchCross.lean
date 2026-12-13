import GoogologyProofs.Y.One.SpineBatchRun

namespace Googology.Y.One.Spine.Batch

variable {p q z s : Word} {n y : ℕ}

theorem finish_head (n : ℕ) (hi : ∀ a ∈ z, 5 ≤ a) :
    ∃ t : Word, finish n z = 3 :: ((z ++ [2*n+6]) ++ t ++ [5]) ∧
      ∀ a ∈ t, 3 ≤ a := by
  induction n generalizing z with
  | zero => exact ⟨[],by simp [finish,block],by simp⟩
  | succ n ih =>
    let a := z ++ [2*n+7+1]
    have high : ∀ x ∈ a, 5 ≤ x := List.forall_mem_append.mpr ⟨hi,by simp⟩
    obtain ⟨t,e,lo⟩ := ih high
    refine ⟨[2*n+7] ++ (3 :: (a ++ [2*n+6] ++ t)),?_,?_⟩
    · rw [finish]
      change block a _ ++ finish n a = _
      rw [e,show 2*(n+1)+6 = 2*n+7+1 by omega]
      simp [block,a]
    simp only [List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨by omega,by simp⟩,by decide,⟨fun _ hx => by have := high _ hx;omega,by simp⟩,lo⟩

theorem finish_plan (n : ℕ) (hi : ∀ a ∈ z, 5 ≤ a) (left : ∀ a ∈ q, 3 ≤ a)
    (g : Node ([1] ++ q ++ finish n z)) : Profile ([1] ++ q ++ finish n z) 0 1 0 := by
  induction n generalizing z q with
  | zero =>
    exact five (s := z ++ [6]) g left (List.forall_mem_append.mpr ⟨hi,by simp⟩)
  | succ n ih =>
    let a := z ++ [2*n+7+1]
    have high : ∀ x ∈ a, 5 ≤ x := List.forall_mem_append.mpr ⟨hi,by simp⟩
    have grow : ∀ x ∈ q ++ block a (2*n+7), 3 ≤ x := by
      refine List.forall_mem_append.mpr ⟨left,List.forall_mem_cons.mpr ⟨by decide,?_⟩⟩
      exact List.forall_mem_append.mpr ⟨fun _ hx => by have := high _ hx;omega,by simp⟩
    rw [finish] at g ⊢
    simpa only [List.append_assoc] using ih high grow (by simpa only [List.append_assoc] using g)

/-- One erased block, with successful replay of every subsequent step
up to the very same final instruction on the full word W. -/
def Crossing (W p z : Word) (y n : ℕ) : Prop :=
  let c := 2*n+7
  let u := block z y
  let R := z.length+1
  let J := p.length+R
  machine.exec (p ++ visit z y) (R,c) (p ++ u ++ block z c) ∧
  R % u.length = R ∧
  Run p (block z c) (script n z) (finish n z) ∧
  Run (p ++ u) (block z c) (script n z) (finish n z) ∧
  W = p ++ u ++ finish n z ∧
  ∃ v t : Word, finish n z = 3 :: v ∧
    Mismatch p u 3 v t W.length 4 J ∧ J < W.length ∧
    digit (p ++ finish n z) J + y ≤ digit W J + (c-1)

theorem crossing (hi : ∀ a ∈ z, 5 ≤ a) (left : ∀ a ∈ q, 3 ≤ a)
    (g : Node ([1] ++ q ++ visit z y)) (cap : 2*n+7 ≤ y) :
    Crossing ([1] ++ q ++ block z y ++ finish n z) ([1] ++ q) z y n := by
  let p := [1] ++ q
  let u := block z y
  let J := p.length+(z.length+1)
  have ins : ∀ a ∈ u, 3 ≤ a := List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩⟩
  obtain ⟨step,small⟩ := copy g hi (by omega) cap
  obtain ⟨run,short⟩ := play n hi small
  obtain ⟨longRun,long⟩ := play n hi (g.child ⟨_,step⟩)
  have plan := finish_plan n hi left short
  have other : Profile (p ++ u ++ finish n z) 0 1 0 := by
    have more := List.forall_mem_append.mpr (And.intro left ins)
    simpa only [p,List.append_assoc] using
      finish_plan n hi more (by simpa only [p,List.append_assoc] using long)
  obtain ⟨s,eq,lo⟩ := finish_head n hi
  let v := z ++ [2*n+6] ++ s ++ [5]
  have form : finish n z = 3 :: v := eq
  have high : ∀ a ∈ v, 3 ≤ a := List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨fun _ h => by have := hi _ h;omega,by simp⟩,lo⟩,by simp⟩
  refine ⟨step,Nat.mod_eq_of_lt (by simp [block]),run,longRun,rfl,v,?_⟩
  rw [form] at short long plan other ⊢
  have old : (3 :: z) ++ [y] <+: u := List.prefix_refl _
  have low : (3 :: z) ++ [2*n+6] <+: (3 :: (z ++ [2*n+6] ++ s)) ++ [4] :=
    ⟨s ++ [4],by simp⟩
  obtain ⟨common,gap⟩ := short.lift_bounds long plan other (by decide) ins high
    (b := 4) (s := z ++ [2*n+6] ++ s) rfl old low (by omega) (by simp)
  let w := p ++ u ++ 3 :: v
  have used : J < w.length := by simp [J,w,u,block]
  have diff : digit (p ++ 3 :: v) J ≠ digit w J := by
    change digit (p ++ 3 :: v) J + y ≤ digit w J + (2*n+6) at gap
    omega
  have ne : v ≠ [] := by simp [v]
  have bound := long.digit_floor w.length
  have top : tip w = 5 := by
    have hw : w = (p ++ u ++ (3 :: (z ++ [2*n+6] ++ s))) ++ [5] := by simp [w,v]
    rw [hw,tip_end]
  change tip w - 1 ≤ digit w w.length at bound
  rw [top] at bound
  have pre : p ++ u ++ [3] <+: read w w.length := by
    have sub : p ++ u ++ [3] <+: w.dropLast := by
      simp only [w,List.dropLast_append_of_ne_nil (by simp : 3 :: v ≠ []),
        List.dropLast_cons_of_ne_nil ne]
      exact ⟨v.dropLast,by simp⟩
    rw [← zero long.std long.active] at sub
    exact sub.trans (nested long.std long.active (Nat.zero_le _))
  obtain ⟨b,eb⟩ := pre
  have final : machine.exec w (w.length,4) (p ++ u ++ 3 :: (b ++ [4])) :=
    ⟨by exact lt_of_le_of_lt (Nat.zero_le _) used,show 2 < 4 by decide,bound,by
      change _ = read w w.length ++ [4]
      rw [← eb];simp⟩
  have fail : ¬machine.exec (p ++ 3 :: v) (w.length,4) (p ++ 3 :: (b ++ [4])) :=
    fun ok => diff ((Matched.of_steps short ne ok final).before short long ne used)
  exact ⟨b ++ [4],rfl,⟨Matched.run short long ne common,common,diff,.inl used,final,fail⟩,used,gap⟩

end Googology.Y.One.Spine.Batch
