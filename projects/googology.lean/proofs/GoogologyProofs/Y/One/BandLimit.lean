import GoogologyProofs.Y.One.BandRank

noncomputable section
namespace Googology.Y.One.Band
open Ordinal Prime Graft Triangle Batch Tower Double

def edge (k : ℕ) := [k+2,k+5,k+4,k+5]

theorem repeat_step (k d : ℕ) (p : List ℕ) :
    instruction (p ++ edge k) d = some (p ++ block k (d+1)) := by
  have a : Rooted [k+4] (k+4) := ⟨by omega,rfl,fun _ l h => by change _ < 1 at h;omega⟩
  have c : copies [k+4] d = List.replicate (d+1) (k+4) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [copies,ih,List.replicate_succ];rfl
  have g := Batch.repeat_eq a (p ++ [k+2,k+5]) d
  rw [c] at g
  simpa [edge,block] using g

theorem sup : (⨆ d : ℕ, epsilon (zeroIndex+↑(d+1 : ℕ))) = epsilon (zeroIndex+ω) := by
  have cofinal : (⨆ d : ℕ, (↑(d+1 : ℕ) : Ordinal)) = ω := by
    rw [← iSup_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => (i : Ordinal)) (d+1)
    · exact Ordinal.iSup_le fun d => (show (d : Ordinal) ≤ ↑(d+1 : ℕ) by
        rw [Nat.cast_succ];exact le_self_add).trans
          (Ordinal.le_iSup (fun i : ℕ => (↑(i+1 : ℕ) : Ordinal)) d)
  rw [← cofinal,Ordinal.add_iSup]
  exact (normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small).symm

theorem edge_factor (k : ℕ) : Acts k (edge k) (epsilon (zeroIndex+ω)) := by
  rw [← sup]
  refine Acts.limit (j := 3) rfl (by change 2 < k+5;omega)
    (fun d => block k (d+1)) _ (fun p _ _ d => repeat_step k d p) (fun d => factor (d+1) k)

theorem standard : Standard [1,3,2,5,4,5] := by
  have h : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have down (k) (a : Standard [1,3,2,5,4,k+2]) : Standard [1,3,2,5,4,k+1] :=
    lower_last (w := [1,3,2,5,4]) a
  exact down 4 (down 5 (down 6 (down 7 h)))

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem exec (d) : raw.exec [1,3,2,5,4,5] d ([1,3] ++ block 0 (d+1)) :=
  ⟨by decide,repeat_step 0 d [1,3]⟩

def child (d : ℕ) : State := ⟨⟨_,.next standard ⟨d,exec d⟩⟩,
  large (legal standard) endpoint.property (n := 5) rfl (by decide) (exec d)⟩

theorem absorb {α : Ordinal.{0}} (l : zeroIndex < α) : H * epsilon α = epsilon α := by
  have b : H < epsilon α := (show H = epsilon zeroIndex from epsilon_zero_type.symm).trans_lt
    (normal_epsilon.strictMono l)
  simpa only [omega0_opow_epsilon] using
    (mul_omega0_opow_opow (b := epsilon α) Double.positive (by simpa only [omega0_opow_epsilon] using b))

theorem apply_factor {z : State} {v : List ℕ} {α : Ordinal.{0}} (a : Acts 0 v (epsilon α))
    (l : zeroIndex < α) (e : word z = [1,3] ++ v) :
    ∃ b : Acc program.Step z.val, before b = epsilon α := by
  obtain ⟨b,f⟩ := a (p := Prime.seed 1) (z := z) three_accessible e
  exact ⟨b,f.trans ((congrArg (· * epsilon α) First.initial_type).trans (absorb l))⟩

theorem ranks (d : ℕ) : ∃ a : Acc program.Step (child d).val,
    before a = epsilon (zeroIndex + ↑(d+1 : ℕ)) :=
  apply_factor (factor (d+1) 0) (by rw [Nat.cast_succ,← add_assoc];exact
    (show zeroIndex ≤ zeroIndex + ↑d from le_self_add).trans_lt (by rw [← Order.succ_eq_add_one];exact Order.lt_succ _)) rfl

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = epsilon (zeroIndex+ω) :=
  apply_factor (edge_factor 0) (lt_add_of_pos_right _ omega0_pos) rfl

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = epsilon (zeroIndex+ω) := rank.choose_spec

theorem exact_index : index endpoint accessible = epsilon (zeroIndex+ω) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index endpoint accessible = ω ^ epsilon (zeroIndex+ω)
  rw [← power endpoint accessible,exact_rank,omega0_opow_epsilon]

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,5]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

end Googology.Y.One.Band
