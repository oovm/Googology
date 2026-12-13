import GoogologyProofs.Y.One.FanCascade

noncomputable section
namespace Googology.Y.One.Fan
open Nest Triangle Ordinal

theorem emitted (k n d r) (l : 0 < k+n) :
    raw.exec (wordAt k n (d+2)) r (wordAt k n d ++ lowerRow k n d r) :=
  ⟨List.length_pos_iff.mp (by rw [length];omega),expand k n d r l⟩

def point (k n d r : ℕ) (l : 0 < k+n) : Term :=
  ⟨_,.next (Cascade.node k n (d+2)).property ⟨r,emitted k n d r l⟩⟩

theorem initial_value (k n d) (l : 0 < k+n) :
    lowerRow k n d 0 = [level k n (d+1)] := by
  have e : ∀ j, sum (seedAt d) j 0 = seedAt d j := by
    intro j;cases j <;> rw [sum]
  rw [lowerRow,groups,group,e,seedAt,Nat.sub_add_cancel l];rfl

theorem above (k n d r) (l : 0 < k+n) :
    (Cascade.node k n (d+1)).val ≤ (point k n d r l).val := by
  change wordAt k n (d+1) ≤ wordAt k n d ++ lowerRow k n d r
  induction r with
  | zero => rw [initial_value _ _ _ l];exact le_of_eq (Cascade.next k n d)
  | succ r ih =>
    apply ih.trans
    rw [lowerRow,lowerRow,groups,← List.append_assoc]
    apply le_of_lt
    induction wordAt k n d ++ groups (seedAt d) (k+n-1) 0 r with
    | nil => exact List.Lex.nil
    | cons _ _ g => exact List.Lex.cons g

theorem sampled (k n) (l : 0 < k+n) (f : ℕ → ℕ) :
    Acc program.Step (Ray.node k (n+1)) ↔ ∀ d, Acc program.Step (point k n d (f d) l) := by
  refine ⟨fun a d => (a.inv ⟨_,Cascade.step k n (d+2)⟩).inv ⟨_,emitted k n d (f d) l⟩,?_⟩
  intro g
  refine (Cascade.criterion k n).mpr (fun d => ?_)
  have e := lt_of_lt_of_le (Cascade.rising k n (d+1)) (above k n (d+1) (f (d+1)) l)
  exact accessible_of_path (by rw [paths];exact e) (g (d+1))

theorem envelope (k n) (l : 0 < k+n) (f : ℕ → ℕ) (a : Acc program.Step (Ray.node k (n+1))) :
    before a = ⨆ d, before ((sampled k n l f).mp a d) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (Cascade.step k n d)
    exact (Offset.rank_lt _ ((sampled k n l f).mp a d)
      (lt_of_lt_of_le (Cascade.rising k n d) (above k n d (f d) l))).trans_le
        (Ordinal.le_iSup (fun i => before ((sampled k n l f).mp a i)) d)
  · refine Ordinal.iSup_le fun d => (Offset.rank_lt _ a ?_).le
    exact lt_trans (One.sound (show program.Step (point k n d (f d) l) (Cascade.node k n (d+2)) from
      ⟨_,emitted k n d (f d) l⟩)) (One.sound ⟨_,Cascade.step k n (d+2)⟩)

theorem remaining (f : ℕ → ℕ → ℕ) : Acc program.Step (Cross.child 2) ↔
    ∀ n d, Acc program.Step (point 2 (n+1) d (f n d) (by omega)) := by
  rw [Track.remaining]
  exact forall_congr' fun n => sampled 2 (n+1) (by omega) (f n)

end Googology.Y.One.Fan
