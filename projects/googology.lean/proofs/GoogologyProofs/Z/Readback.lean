import GoogologyProofs.Z.Window

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2 Formula
open scoped Ordinal

/-- On the numerical part of a comparison, truth does not depend on the
    threshold assigned to the open predicate. -/
theorem bad_arith {p : Formula} {k} (a : arithmetic k p) (v : Env)
    (r : Nat → Height) (w : Window) :
    (¬holds v (fun _ _ => False) p → Bad r w (read v p)) ∧
    (holds v (fun _ _ => False) p → Bad r w (read v p).dual) := by
  induction p generalizing k v with
  | bot => exact ⟨fun _ => rfl, fun h => False.elim h⟩
  | eq | lt => simp [read,dual,Bad,holds]
  | mem | sets => cases a
  | imp p q l h =>
    obtain ⟨pl,pr⟩ := l a.1 v
    obtain ⟨ql,qr⟩ := h a.2 v
    rw [read,dual_arrow,holds]
    constructor
    · intro no
      exact Bad.either (pr (Classical.byContradiction fun n => no fun x => (n x).elim))
        (ql fun y => no fun _ => y)
    · intro f
      by_cases x : holds v (fun _ _ => False) p
      · exact Bad.right (qr (f x))
      · exact Bad.left (pl x)
  | all p ih =>
    constructor
    · intro h
      obtain ⟨i,t⟩ := Classical.not_forall.mp (show ¬∀ i, holds (push i v) _ p from h)
      exact Bad.one (f := fun i => read (push i v) p) i ((ih a _).1 t)
    · exact fun h i => (ih a _).2 (h i)

variable (P : Presentation)
abbrev ranks := typein P.earlier

private theorem excluded_bad (v : Env) (w : Window) (x : Nat) (l : w.top ≤ ranks P x) :
    Bad (ranks P) w (read (push x v) excluded) :=
  Bad.either (a := lit 0 x false) (b := const false) l rfl

/-- A challenge at x either has room for a predecessor, or we can move
    the whole remaining window to the right of x. The two branches need
    not have the same proof height. -/
theorem progress_bad (v : Env) (w : Window) :
    Bad (ranks P) w (read v (progressive P.code)).dual := by
  intro x
  change Bad _ _ (read (push x v) (.imp (smaller P.code) excluded)).dual
  rw [read,dual_arrow]
  intro u _ b l
  let t := Window.mk u.start (b 0)
  by_cases hx : t.top < ranks P x
  · obtain ⟨y,e⟩ := typein_surj P.earlier (hx.trans (typein_lt_type _ _))
    have edge := (typein_lt_typein P.earlier).mp (e.trans_lt hx)
    have h := (bad_arith P.arith (push y (push x v)) (ranks P) t).2
      ((rel_iff P.arith v _ y x).mpr edge)
    refine ⟨0,t,Window.left (l 0),rfl,?_⟩
    change Bad _ _ (conj fun y => read (push y (push x v)) (.imp P.code excluded))
    apply Bad.one y
    exact Bad.either h (excluded_bad P (push x v) t y e.ge)
  · let s := Window.mk (t.top + 1) (b 1)
    have inside : s.Inside u := by
      refine ⟨t.room.le.trans le_self_add,?_⟩
      have f := (isNormal_opow one_lt_omega0).strictMono
      have pos : (1 : Height) < ω ^ u.size := by
        simpa only [opow_zero] using f (zero_le.trans_lt (l 0))
      have c := isPrincipal_add_omega0_opow u.size
      change u.start + ω ^ b 0 + 1 + ω ^ b 1 ≤ u.start + ω ^ u.size
      rw [add_assoc,add_assoc]
      exact (add_lt_add_of_le_of_lt le_rfl (c (f (l 0)) (c pos (f (l 1))))).le
    refine ⟨1,s,inside,rfl,?_⟩
    change Bad _ _ (read (push x v) (.imp (.mem (.var 0) 0) .bot)).dual
    rw [read,dual_arrow]
    exact Bad.left (show ranks P x < t.top + 1 from (le_of_not_gt hx).trans_lt (lt_add_one _))

theorem readback {α : Height} (v : Env)
    (d : Der 0 α {read v (Arithmetic.inductionOn P.code)}) : P.height ≤ ω ^ α := by
  apply le_of_not_gt
  intro l
  obtain ⟨x,h⟩ := typein_surj P.earlier l
  let w := Window.mk 0 α
  have u : w.top ≤ ranks P x := by
    change 0 + ω ^ α ≤ typein P.earlier x
    rw [zero_add,h]
  apply impossible (r := ranks P) (w := w) d rfl
  intro a m
  obtain rfl := Set.mem_singleton_iff.mp m
  exact Bad.either (progress_bad P v w)
    (Bad.one (f := fun i => read (push i v) excluded) x (excluded_bad P v w x u))

end Googology.Z.First.Omega
