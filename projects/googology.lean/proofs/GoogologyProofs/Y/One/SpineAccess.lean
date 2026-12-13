import GoogologyProofs.Y.One.SpineMachine

namespace Googology.Y.One.Spine
open Prime (Single)

variable {w v : Word} {b n : ℕ}

theorem ready_one (h : Ready w) : Ready (w ++ [1]) := by
  obtain ⟨g,a⟩ := h
  exact ⟨append_one g,(successor_acc _).mpr a⟩

theorem ready_two (s : Single w) (a : Ready w) (h : Standard (w ++ [2])) :
    Ready (w ++ [2]) := by
  obtain ⟨g,k⟩ := a
  let x : Term := ⟨_,g⟩
  apply (ready_iff h).mpr
  constructor
  rintro y ⟨d,_,e⟩
  have l : (w ++ [2]).length = w.length+1 := by simp
  have t : (initial (w ++ [2])).value w.length = 2 := by simp [initial]
  have u := Prime.two (legal h) (single_append s (by decide : 1 < 2)) l t d
  rw [List.dropLast_concat] at u
  exact Prime.copies_acc (x := x) k d (Option.some.inj (e.symm.trans u))

theorem Node.extend (g : Node w)
    (ih : ∀ v, machine.Step v w → Ready (read v 1) → Ready v)
    (l : 0 < n) (a : Ready (read w n)) (p : 0 < b) (e : b ≤ digit w n) :
    Ready (read w n ++ [b]) := by
  induction b with
  | zero => omega
  | succ b sub =>
    have std := contains g.std g.active p e
    rcases b with _|⟨_|b⟩
    · exact ready_one a
    · exact ready_two (g.single_read l) a std
    · apply ih _ ⟨(n,b+3),l,by change 2 < b+3;omega,e,rfl⟩
      rw [one std (by omega)]
      exact sub (by omega) (by omega)

theorem restore (g : Node w) (a : Acc machine.Step w) (k : Ready (read w 1)) :
    Ready w := by
  induction a with
  | intro w _ ih =>
    have ready (n) : Ready (read w (n+1)) := by
      induction n with
      | zero => exact k
      | succ n prev =>
        rw [next g.std g.active (n+1)]
        exact g.extend (fun v e => ih v e (g.child e)) (by omega) prev
          (positive g.std g.active _) le_rfl
    apply (ready_iff g.std).mpr
    constructor
    rintro y ⟨d,_,e⟩
    have t := original g.std g.active e
    let i := y.val.length - (w.length-1)
    have smaller : y.val < read w (i+1) :=
      lt_of_eq_of_lt t.symm (rise g.std g.active (Nat.lt_succ_self i))
    exact (ready_iff y.property).mp (ready_down (ready i) y.property smaller)

theorem divide (g : Node w) :
    Ready w ↔ Ready (read w 1) ∧ Acc machine.Step w :=
  ⟨fun a => ⟨ready_down a (standard g.std g.active 1) (descends g.std g.active 1),
    of_ready g a⟩,fun h => restore g h.2 h.1⟩

theorem seed_node (n : ℕ) : Node [1,n+3] :=
  ⟨(One.seed (n+1)).property,(Prime.seed (n+1)).property,by simp [High,initial]⟩

theorem seed_equiv (n : ℕ) :
    Acc program.Step (One.seed (n+1)) ↔
      Acc program.Step (One.seed n) ∧ Acc machine.Step [1,n+3] := by
  have t := divide (seed_node n)
  have s : Standard ([1] ++ [n+2+1]) := (seed_node n).std
  have k : read [1,n+3] 1 = [1,n+2] := one s (by omega)
  rw [k] at t
  exact (ready_iff (One.seed (n+1)).property).symm.trans
    (t.trans (and_congr (ready_iff (One.seed n).property) Iff.rfl))

theorem global : program.Terminates ↔ ∀ n : ℕ, Acc machine.Step [1,n+3] := by
  refine ⟨fun h n => ((seed_equiv n).mp (h.apply _)).2,fun h => seed_test.mpr ?_⟩
  intro n
  induction n with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ n ih => exact (seed_equiv n).mpr ⟨ih,h n⟩

end Googology.Y.One.Spine
