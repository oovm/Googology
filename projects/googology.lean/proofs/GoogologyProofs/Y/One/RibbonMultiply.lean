import GoogologyProofs.Y.One.StrideLimit

noncomputable section
namespace Googology.Y.One.Ribbon
open Prime Graft Triangle Tower Ordinal Double

variable {w : List ℕ} {β : Ordinal.{0}}

theorem pair_root (r : Root w) : Root (w ++ [2,5]) := by
  intro k
  rw [moved,List.map_append]
  apply Tower.extend (r k)
  intro i h
  change i < 2 at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> omega

theorem mult_height (r : Root w) (f : Adds w β) : Adds (w ++ [2,5]) (β * H) := by
  intro v α c
  have a : Positive [2,5] := by
    intro i l;change i < 2 at l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  have pv := append_positive c.1 (append_positive (by simpa using (f empty).1) a)
  refine ⟨pv,fun k => ?_⟩
  let j := v.length+w.length+3
  have sz : (block k (v ++ (w ++ [2,5]))).length = j+1 := by simp [size,j];omega
  have big : 2 < (initial (block k (v ++ (w ++ [2,5])))).value j :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k pv _ (by unfold j;omega) (by omega))
  rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType,Ordinal.mul_iSup,Ordinal.add_iSup,continuous]
  refine Acts.limit sz big (fun d => block k (v ++ (w ++ (word (peak d)).tail))) _ ?_ ?_
  · intro p _ hw d
    have e : moved k (w ++ [2,5]) = moved k w ++ [k+2+3,k+2+6] := by
      simp [moved];omega
    rw [join,e,← List.append_assoc] at hw ⊢
    have step := double_step (r k) (p ++ block k v) hw d
    rw [join,moved_tail]
    simpa only [List.append_assoc] using step
  · intro d
    rw [← First.power_type d]
    exact (mult_word r f (Return.below d) (First.power_acc (d+1)) c).2 k

theorem powers (d : ℕ) :
    Root ([1] ++ copies [2,5] d) ∧ Adds ([1] ++ copies [2,5] d) (H ^ (d+1)) := by
  induction d with
  | zero =>
    rw [pow_one]
    exact ⟨pair_root unit_root,add_height⟩
  | succ d ih =>
    rw [copies_succ,← List.append_assoc,pow_succ]
    exact ⟨pair_root ih.1,mult_height ih.1 ih.2⟩

theorem add_power : Adds [1,2,5,3] (H ^ ω) := by
  intro v α c
  have a : Positive [1,2,5,3] := by
    intro i l;change i < 4 at l
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have pv := append_positive c.1 a
  refine ⟨pv,fun k => ?_⟩
  have sz : (block k (v ++ [1,2,5,3])).length = v.length+5+1 := by simp [size]
  have big : 2 < (initial (block k (v ++ [1,2,5,3]))).value (v.length+5) :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k pv _ (by omega) (by omega))
  rw [← Batch.omega_sup Double.positive,Ordinal.add_iSup,continuous]
  refine Acts.limit sz big (fun d => block k (v ++ ([1] ++ copies [2,5] d))) _ ?_
    (fun d => ((powers d).2 c).2 k)
  intro p _ _ d
  have r : Batch.Rooted (moved k [2,5]) (k+5) := by
    refine ⟨by omega,?_,fun i l u => ?_⟩
    · simp [moved];omega
    · change i < 2 at u;rw [show i = 1 by omega];simp [moved];omega
  have e := Batch.repeat_eq r (p ++ block k v ++ moved k [1]) d
  rw [join,join k v ([1] ++ copies [2,5] d)]
  have tailEq : moved k [1,2,5,3] = moved k [1] ++ moved k [2,5] ++ [k+5+1] := by
    simp [moved];omega
  have f : moved k ([1] ++ copies [2,5] d) = moved k [1] ++ copies (moved k [2,5]) d := by
    rw [← repeat_move];exact List.map_append
  rw [tailEq,f]
  simpa only [List.append_assoc] using e

end Googology.Y.One.Ribbon
