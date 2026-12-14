import GoogologyProofs.Z.Response

namespace Googology.Z.Table.Chart
open Z2 Formula Extend Induct

variable {p : Formula} (C : Chart p)
theorem short_arith {n k x} (a : Term.scopedAt n k) (b : Term.scopedAt n x) :
    arithmetic n (C.shortF k x) := by
  have t := Radix.scoped_shift b
  have r := Radix.scoped_shift a
  simp only [shortF,wins,inheritF,both,neg,arithmetic,and_true]
  repeat' first | apply read_arith C.a | apply Product.pair_arith C.h |
    refine And.intro ?_ ?_
  all_goals repeat' first | assumption | apply Radix.scoped_shift | exact Nat.zero_lt_succ _

theorem game_arith (r) {n k x} (a : Term.scopedAt n k) (b : Term.scopedAt n x) :
    arithmetic n (C.game r k x) := by
  induction r generalizing n k x with
  | zero => exact ⟨trivial,trivial⟩
  | succ r ih =>
    simp only [game,someN,reply,wins,both,neg,arithmetic,and_true]
    repeat' first | apply read_arith C.a | apply C.short_arith | apply ih |
      refine And.intro ?_ ?_
    all_goals try simp only [Term.scopedAt]
    all_goals repeat' first | assumption | apply Radix.scoped_shift
    all_goals simp

theorem full_of_game {r env S k x} (h : holds env S (C.game (r+1) k x)) :
    ∀ i < k.eval env, Has p (x.eval env) i := by
  rw [game] at h
  obtain ⟨y,t⟩ := (holds_someN ..).mp (h 0)
  have e := ((holds_both ..).mp t).1
  simp only [reply,wins,holds_both,holds_neg,read_iff C.a,C.beats,C.short_iff,Term.eval,
    Radix.eval_shift,push] at e
  have g := agree_of_neither (by omega) e.1 e.2.1
  exact fun i l => (g i l).1.mpr (complete e.2.2 i (by omega))

/-- A single numerical implication, universally closed below. It relates
    two finite tables and their readings. No predicate X occurs. -/
def forceF :=
  imp (C.game (Trial.depth p+1) (.succ (.succ (v 3))) (v 1))
    (imp (neg (wins C.u (.succ (v 3)) (v 1) (v 2)))
      (imp (neg (wins C.u (.succ (.succ (v 3))) (v 2) (v 1)))
        (imp (readF C.w (v 3) (v 2) (v 4))
          (imp (readF C.w (.succ (v 3)) (v 1) (v 0)) (pair p (v 0) (v 4))))))

def checkF := all (all (all (all (all C.forceF))))

theorem force_arith (a : arithmetic 2 p) : arithmetic 5 C.forceF := by
  simp only [forceF,wins,arithmetic,neg,and_true]
  repeat' first | apply C.game_arith | apply read_arith C.a | apply read_arith C.c |
    apply Product.pair_arith a | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt]

theorem check_arith (a : arithmetic 2 p) {n} : arithmetic n C.checkF := by
  have f := C.force_arith a
  unfold checkF
  change arithmetic (n+5) C.forceF
  rw [← Formula.sub_id C.forceF]
  apply Formula.arith_sub f
  intro i h
  change i < n+5
  omega

theorem force_true (a : arithmetic 2 p) (env S) : holds env S C.forceF := by
  simp only [forceF,holds,holds_neg,wins,read_iff C.a,C.beats,readF_iff C.c C.reads,
    Product.pair_holds a,Term.eval]
  intro h l r readX readY
  have b := C.game_sound _ _ _ _ _ h
  have f := C.full_of_game h
  simp only [Term.eval] at b f
  have step := force_edge a (i := env 3) (Nat.lt_succ_self _) b
  have m := agree_of_neither (by omega) l r
  have u := m (env 3) (Nat.lt_succ_self _)
  rw [← readX,← readY]
  unfold pos at step ⊢
  rw [u.2 (u.1.mpr (f _ (by omega)))]
  exact step

theorem check_true (a : arithmetic 2 p) (env S) : holds env S C.checkF := by
  intro x i t y z
  exact C.force_true a _ _

end Googology.Z.Table.Chart
