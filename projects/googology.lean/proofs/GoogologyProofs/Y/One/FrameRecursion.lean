import GoogologyProofs.Y.One.FrameDescent

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Nest (up)
variable {n : ℕ} {s : Word}

theorem unfold_iff (h : Above (n+2) s) :
    Acc (vm (n+1)).Step (s ++ [n+4]) ↔
      Acc (vm (n+1)).Step s ∧ Acc (vm (n+2)).Step (up 1 s ++ [n+5]) := by
  have v : Above (n+1+2) (up 1 s) := h.raise 1
  rw [promotion h,promotion v]
  constructor
  · intro f
    refine ⟨by simpa [up] using f 0,fun i => ?_⟩
    rw [shift,show n+1+1+i = n+1+(i+1) by omega]
    exact f (i+1)
  · rintro ⟨b,f⟩ i
    cases i with
    | zero => simpa [up] using b
    | succ i =>
      have a := f i
      rw [shift,show n+1+1+i = n+1+(i+1) by omega] at a
      exact a

/-- Unfold the infinite family of branches once. The shifted call
need not be strictly smaller, so this is not a termination argument. -/
theorem unfold_rank (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4]))
    (b : Acc (vm (n+1)).Step s) (c : Acc (vm (n+2)).Step (up 1 s ++ [n+5])) :
    a.rank = b.rank + ω ^ c.rank := by
  have v : Above (n+1+2) (up 1 s) := h.raise 1
  let x d := (a.inv (show (vm (n+1)).Step (tower n s d) _ from ⟨d,launch h d⟩)).rank
  let y d := (c.inv (show (vm (n+2)).Step (tower (n+1) (up 1 s) d) _ from
    ⟨d,launch v d⟩)).rank
  have eq (d) : x (d+1) = b.rank + ω ^ y d :=
    height h.down (tower_high v d) (a.inv ⟨d+1,launch h (d+1)⟩) b (c.inv ⟨d,launch v d⟩)
  have all : (⨆ d, x d) = ⨆ d, x (d+1) := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro d
      cases d with
      | zero =>
        have le : x 0 ≤ x 1 := by rw [eq 0];exact le_self_add
        exact le.trans (Ordinal.le_iSup (fun i => x (i+1)) 0)
      | succ d => exact Ordinal.le_iSup (fun i => x (i+1)) d
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup x (d+1)
  have cont : ω ^ (⨆ d, y d) = ⨆ d, ω ^ y d :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [show a.rank = ⨆ d, x d from tower_rank h a,all,
    show c.rank = ⨆ d, y d from tower_rank v c,cont,Ordinal.add_iSup]
  exact iSup_congr eq

/-- Each further suspension costs at most the current one. If the
heights agree then their common value is already an epsilon number. -/
theorem compare (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4]))
    (c : Acc (vm (n+2)).Step (up 1 s ++ [n+5])) :
    c.rank ≤ a.rank ∧ (c.rank = a.rank → ω ^ a.rank = a.rank) := by
  have bound : ω ^ c.rank ≤ a.rank := by
    rw [unfold_rank h a ((unfold_iff h).mp a).1 c]
    exact le_add_self
  have norm := (isNormal_opow (a := (ω : O)) one_lt_omega0).strictMono
  refine ⟨norm.le_apply.trans bound,fun eq => ?_⟩
  rw [eq] at bound
  exact le_antisymm bound norm.le_apply

/-- A minimal accessible shifted height exists. All subsequent
shifts have that height and satisfy the omega-power fixed point law. -/
theorem stabilized (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) :
    ∃ r : O, ω ^ r = r ∧ ∃ i : ℕ, ∀ j ≥ i,
      ∃ b : Acc (vm (n+j+1)).Step (up j s ++ [n+j+4]), b.rank = r := by
  let P := fun r : O => ∃ i : ℕ, ∃ b : Acc (vm (n+i+1)).Step (up i s ++ [n+i+4]), b.rank = r
  have init : P a.rank := by
    refine ⟨0,?_⟩
    rw [show up 0 s = s by simp [up]]
    exact ⟨a,rfl⟩
  obtain ⟨r,⟨i,b,eq⟩,least⟩ := (wellFounded_lt (α := O)).has_min {x | P x} ⟨_,init⟩
  have next (j) (c : Acc (vm (n+j+1)).Step (up j s ++ [n+j+4])) (e : c.rank = r) :
      (ω ^ r = r) ∧ ∃ v : Acc (vm (n+(j+1)+1)).Step (up (j+1) s ++ [n+(j+1)+4]), v.rank = r := by
    have g : Above (n+j+2) (up j s) := by
      rw [show n+j+2 = n+2+j by omega];exact h.raise j
    have move : up (j+1) s = up 1 (up j s) := by simp [up,Function.comp_def,Nat.add_assoc]
    have u := ((unfold_iff g).mp c).2
    have l := compare g c u
    have mem : P u.rank := by
      refine ⟨j+1,?_⟩
      rw [move];exact ⟨u,rfl⟩
    have same : u.rank = c.rank :=
      le_antisymm l.1 (e.le.trans (le_of_not_gt (least _ mem)))
    refine ⟨by rw [← e];exact l.2 same,?_⟩
    rw [move]
    exact ⟨u,same.trans e⟩
  refine ⟨r,(next i b eq).1,i,?_⟩
  intro j l
  induction l with
  | refl => exact ⟨b,eq⟩
  | step _ ih =>
    obtain ⟨c,g⟩ := ih
    exact (next _ c g).2

end Googology.Y.One.Level
end
