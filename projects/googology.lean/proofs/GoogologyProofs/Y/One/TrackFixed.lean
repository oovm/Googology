import GoogologyProofs.Y.One.TrackLimit

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Prime Graft Triangle Ordinal Double
open Slope (term quad digit)

def tail (d) := [4] ++ (List.range d).map (fun j => digit (j+1))

theorem split (d) : quad d = [1,3,2,5] ++ tail d := by
  rw [form]
  have h := translate_row 0 d
  rw [show digit 0 = 4 by rw [digit,Cascade.start];rfl] at h
  simp only [Nat.zero_add] at h
  change [1,3] ++ ([2,5] ++ up 3 (row 0 d)) = _
  rw [show up 3 (row 0 d) = _ from h];rfl

theorem next (d) : quad (d+1) = quad d ++ [digit (d+1)] := Cascade.next 2 0 d

theorem greater (d) : 4 < digit (d+1) := by
  rw [Slope.increment];have := Slope.start d;omega

theorem duplicate (d) : Standard (quad d ++ tail d) := by
  have h : Standard (quad d ++ [digit (d+1)]) := by rw [← next];exact (term (d+1)).property
  have a : Standard (quad d ++ [5]) := by
    have reduce (n) (u : Standard (quad d ++ [5+n])) : Standard (quad d ++ [5]) := by
      induction n with
      | zero => exact u
      | succ n ih =>
        apply ih
        rw [show 5+n = 4+n+1 by omega]
        exact lower_last (w := quad d) (k := 4+n) (by rw [show 4+n+2 = 5+(n+1) by omega];exact u)
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (greater d)
    exact reduce n (by rw [e] at h;exact h)
  have r : Batch.Rooted (tail d) 4 := by
    refine ⟨by decide,rfl,fun i l hi => ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      simp [tail] at hi
      simp [tail,List.getElem?_range hi,greater]
  refine .next a ⟨1,by simp,?_⟩
  rw [split]
  simpa only [copies,List.append_assoc] using Batch.repeat_eq r [1,3,2,5] 1

theorem between_standard (d) : Standard (quad (d+1) ++ [4,6]) := by
  have a : Standard (quad (d+1) ++ [4] ++ [7]) := by
    apply prefix_standard (duplicate (d+1))
    have sub : [4,7] <+: tail (d+1) := by
      rw [tail,List.range_succ_eq_map,List.map_cons,show digit (0+1) = 7 by
        rw [Slope.increment,digit,Cascade.start];rfl]
      exact ⟨_,rfl⟩
    obtain ⟨v,e⟩ := sub
    exact ⟨v,by rw [← e];simp [List.append_assoc]⟩
  simpa [List.append_assoc] using lower_last (w := quad (d+1) ++ [4]) (k := 5) a

def between (d : ℕ) : State := ⟨⟨_,between_standard d⟩,by
  refine ⟨by simp [quad,Cascade.branch],fun i l h => ?_⟩
  change i < (quad (d+1) ++ [4,6]).length at h
  change 1 < (quad (d+1) ++ [4,6])[i]?.getD 1
  by_cases e : i < (quad (d+1)).length
  · rw [List.getElem?_append_left e];exact (node (d+1)).property.2 _ l e
  rw [List.getElem?_append_right (le_of_not_gt e)]
  rw [List.length_append] at h
  change i < (quad (d+1)).length+2 at h
  rcases (show i-(quad (d+1)).length = 0 ∨ i-(quad (d+1)).length = 1 by omega) with u | u <;>
    rw [u] <;> decide⟩

theorem lt_next (d) : WordLt (between d).val (term (d+2)) := by
  change quad (d+1) ++ [4,6] < quad (d+1+1)
  rw [next (d+1)]
  induction quad (d+1) with
  | nil => exact List.Lex.rel (greater (d+1))
  | cons _ _ ih => exact List.Lex.cons ih

theorem between_rank (d) : ∃ a : Acc program.Step (between d).val,
    before a = Zeta.bound (mark (d+1)) := by
  have g : Batch.Factor (block 0 (row 0 (d+1) ++ [1,3])) (weight (Zeta.bound (mark (d+1)))) :=
    (Zeta.advance (holds (d+1)) native).2 0
  have e : word (between d) = [1,3] ++ block 0 (row 0 (d+1) ++ [1,3]) := by
    change quad (d+1) ++ [4,6] = _
    rw [form]
    rw [Ribbon.join,List.append_assoc];rfl
  rw [weight,Nest.absorb (Zeta.above _) (by
    have h := omega0_opow_epsilon (Zeta.bound (mark (d+1)));rwa [Zeta.fixed] at h)] at g
  simpa only [Zeta.fixed] using Band.apply_factor (z := between d) g (Nest.index_le.trans_lt (Zeta.above _)) e

theorem interleave (d : ℕ) :
    weight (mark (d+1)) ≤ Zeta.bound (mark (d+1)) ∧
      Zeta.bound (mark (d+1)) < weight (mark (d+2)) := by
  refine ⟨(Zeta.mono (Zeta.greater _).le).trans_eq (Zeta.weight_eq _),?_⟩
  obtain ⟨a,e⟩ := between_rank d
  exact e.symm.trans_lt ((Offset.rank_lt a (child_acc (d+2)) (lt_next d)).trans_eq (rank_child (d+1)))

theorem cofinal : height = ⨆ d, Zeta.bound (mark (d+1)) := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (interleave d).1.trans
      (Ordinal.le_iSup (fun i => Zeta.bound (mark (i+1))) d)
  · exact Ordinal.iSup_le fun d => (interleave d).2.le.trans
      (Ordinal.le_iSup (fun i => weight (mark (i+1))) (d+1))

theorem fixed : epsilon height = height := by
  rw [cofinal]
  have h : epsilon (⨆ d, Zeta.bound (mark (d+1))) = ⨆ d, epsilon (Zeta.bound (mark (d+1))) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [Zeta.fixed] using h

theorem strict : Slope.height < height := by
  have h : WordLt Slope.top top := by
    change [1,3,2,5,4,7,8] < [1,3,2,5,4,8]
    decide
  exact Slope.exact_rank.symm.trans_lt ((Offset.rank_lt _ accessible h).trans_eq exact_rank)

theorem lower_bound (wf : program.Terminates) : epsilon (height+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf top = height := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon height < One.limit wf := by
    rw [fixed,← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

theorem remaining : Acc program.Step (Cross.child 2) ↔
    ∀ d, Acc program.Step (Ray.node 2 (d+2)) := by
  rw [Ray.first_iff]
  refine ⟨fun a d => a (d+1),fun a d => ?_⟩
  cases d with
  | zero => exact accessible
  | succ d => exact a d

end Googology.Y.One.Track
