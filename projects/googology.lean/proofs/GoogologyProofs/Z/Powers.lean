import GoogologyProofs.Z.Pairs
import GoogologyProofs.Z2.Exponent

namespace Googology.Z.First.Powers
open Z2 Formula Extend Induct Z2.Radix

variable {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {i d x y j : Term}

theorem keys_ti : TI keys.code :=
  Pairs.product_ti Natural.presentation.arith Natural.presentation.arith
    Number.natural_ti Number.natural_ti

include a

theorem read_cell (h : Ctx Γ (cell p i d)) (k : Ctx Γ (key i y d)) : Ctx Γ (safe p i y) := by
  have u := h.specialize y
  simp only [inst,sub,key_sub,safe_sub a,Term.cancel] at u
  exact .mp u k

theorem read_level (h : Ctx Γ (level p i)) (x : Term) : Ctx Γ (safe p i x) := by
  have u := h.specialize x
  simp only [inst,safe_sub a,Term.cancel] at u
  exact u

omit a in
theorem clear_below (h : Ctx Γ (clear p i x)) (t : Ctx Γ (inherits p i y x)) :
    Ctx Γ (clear p i y) := by
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) h
  apply Ctx.mp (Ctx.discharge (p := inherits p i y x) ?_) t.add
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := far p i.shift (v 0) y.shift :: (inherits p i y x).shift :: (clear p i x).shift ::
    Γ.map Formula.shift
  have g : Ctx Δ (inherits p i y x).shift := .hyp (by simp [Δ])
  have b : Ctx Δ (clear p i x).shift := .hyp (by simp [Δ])
  exact .mp (Ctx.openAll b) (.mp (Ctx.openAll g) (.hyp List.mem_cons_self))

theorem read_key (h : Ctx Γ (smallerKeys p i d)) (k : Ctx Γ (dropKey i d y)) :
    Ctx Γ (safe p i y) := by
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.useN k.add
  let w := both (pair keys.code (v 0) d.shift) (key i.shift y.shift (v 0))
  let Δ := w :: (smallerKeys p i d).shift :: Γ.map Formula.shift
  have g : Ctx Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have e : Ctx Δ w := .hyp List.mem_cons_self
  have c : Ctx Δ (cell p i.shift (v 0)) := .mp (Ctx.openAll g) (Ctx.left e)
  rw [Formula.shift,safe_sub a]
  exact read_cell a c (Ctx.right e)

theorem rule_out_move (h : Ctx Γ (smallerKeys p i d)) (c : Ctx Γ (clear p i x))
    (m : Ctx Γ (move p i d y x)) : Ctx Γ (neg (mem y 0)) := by
  apply Ctx.byCases (f := far p i y x)
  · have t := c.specialize y
    simp only [inst,sub,far_sub a,Term.cancel] at t
    exact .mp t.add (.hyp List.mem_cons_self)
  · have t := Ctx.mp m.add (.hyp List.mem_cons_self)
    exact .mp (read_key a h.add (Ctx.left t)) (clear_below c.add (Ctx.right t))

theorem use_progressive (h : Ctx Γ (progressive (Radix.code p))) (x : Term) :
    Ctx Γ (imp (all (imp (both (guardF p) (raw p (v 0) x.shift)) excluded)) (neg (mem x 0))) := by
  have t := h.specialize x
  simp only [inst,smaller,Radix.code,both,neg,sub,guardF_sub a,raw_sub a] at t
  exact t

theorem direct_step (g : Ctx Γ (progressive (Radix.code p))) (h : Ctx Γ (smallerKeys p i d))
    (c : Ctx Γ (clear p i x)) (t : Ctx Γ (direct p i d x)) : Ctx Γ (neg (mem x 0)) := by
  apply Ctx.mp (use_progressive a g x)
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add
  apply Ctx.mp (Ctx.discharge (p := direct p i d x) ?_) t.add.add
  apply Ctx.gen
  apply Ctx.discharge
  let b := both (guardF p) (raw p (v 0) x.shift)
  let Δ := b :: (direct p i d x).shift :: (clear p i x).shift ::
    (smallerKeys p i d).shift :: Γ.map Formula.shift
  have r : Ctx Δ (direct p i d x).shift := .hyp (by simp [Δ])
  have m : Ctx Δ (move p i.shift d.shift (v 0) x.shift) :=
    .mp (Ctx.openAll r) (Ctx.right (.hyp (p := b) List.mem_cons_self))
  have k : Ctx Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have u : Ctx Δ (clear p i x).shift := .hyp (by simp [Δ])
  rw [Formula.shift,smallerKeys_sub a] at k
  rw [Formula.shift,clear_sub a] at u
  exact rule_out_move a k u m

theorem via_step (r : Ctx Γ (lower p i)) (h : Ctx Γ (smallerKeys p i d))
    (c : Ctx Γ (clear p i x)) (t : Ctx Γ (via p i d x j)) : Ctx Γ (neg (mem x 0)) := by
  have g := r.specialize j
  simp only [inst,sub,pair_sub a,level_sub a,Term.cancel] at g
  have l : Ctx Γ (level p j) := .mp g (Ctx.left t)
  apply Ctx.mp (read_level a l x)
  let B := all (imp (far p j.shift (v 0) x.shift) (move p i.shift d.shift (v 0) x.shift))
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add
  apply Ctx.mp (Ctx.discharge (p := B) ?_) (Ctx.right t).add.add
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := far p j.shift (v 0) x.shift :: B.shift :: (clear p i x).shift ::
    (smallerKeys p i d).shift :: Γ.map Formula.shift
  have z : Ctx Δ B.shift := .hyp (by simp [Δ])
  have m : Ctx Δ (move p i.shift d.shift (v 0) x.shift) :=
    .mp (Ctx.openAll z) (.hyp List.mem_cons_self)
  have k : Ctx Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have u : Ctx Δ (clear p i x).shift := .hyp (by simp [Δ])
  rw [Formula.shift,smallerKeys_sub a] at k
  rw [Formula.shift,clear_sub a] at u
  exact rule_out_move a k u m

theorem select_move (g : Ctx Γ (guardF p)) (k : Ctx Γ (key i x d)) :
    Ctx Γ (choiceF p i d x) := by
  have t := ((((Ctx.right (Ctx.right g)).specialize i).specialize d).specialize x)
  have up_succ (σ : ℕ → Term) (n) : Term.up σ (n+1) = (σ n).shift := rfl
  have up_zero (σ : ℕ → Term) : Term.up σ 0 = v 0 := rfl
  simp only [inst,sub,choiceF_sub a,key_sub,v,Term.sub,up_succ,up_zero,Term.shift_sub,
    Term.cancel,push] at t
  exact .mp t k

theorem step_at_digit (g : Ctx Γ (progressive (Radix.code p))) (b : Ctx Γ (guardF p))
    (l : Ctx Γ (lower p i)) (h : Ctx Γ (smallerKeys p i d))
    (k : Ctx Γ (key i x d)) (c : Ctx Γ (clear p i x)) : Ctx Γ (neg (mem x 0)) := by
  apply Ctx.byCases (f := direct p i d x)
  · exact direct_step a g.add h.add c.add (.hyp List.mem_cons_self)
  · have w := Ctx.mp (select_move a b k).add (.hyp List.mem_cons_self)
    apply Ctx.mp (Ctx.discharge (p := lower p i) ?_) l.add
    apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h.add.add
    apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add.add.add
    apply Ctx.useN w.add.add.add
    let Δ := via p i.shift d.shift x.shift (v 0) :: (clear p i x).shift ::
      (smallerKeys p i d).shift :: (lower p i).shift :: (neg (direct p i d x)).shift ::
      Γ.map Formula.shift
    have r : Ctx Δ (lower p i).shift := .hyp (by simp [Δ])
    have t : Ctx Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
    have u : Ctx Δ (clear p i x).shift := .hyp (by simp [Δ])
    rw [Formula.shift,lower_sub a] at r
    rw [Formula.shift,smallerKeys_sub a] at t
    rw [Formula.shift,clear_sub a] at u
    exact via_step a (j := v 0) r t u (.hyp List.mem_cons_self)

theorem all_cells :
    Ctx [lower p (v 0),guardF p,progressive (Radix.code p)] (all (cell p (v 1) (v 0))) := by
  apply Ctx.mp (.known (along keys.arith keys_ti (cell p (v 1) (v 0))))
  apply Ctx.gen
  apply Ctx.discharge
  have eq : prevF keys.code (cell p (v 1) (v 0)) = smallerKeys p (v 1) (v 0) := by
    unfold prevF smallerKeys
    rw [show (v 0).shift = v 1 from rfl,pair_id keys.arith,cell_sub a];rfl
  rw [eq]
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  simp only [List.map_cons,List.map_nil,Formula.shift,smallerKeys_sub a,lower_sub a,
    guardF_sub a,prog_sub a,Term.sub,v]
  exact step_at_digit a (i := v 2) (d := v 1) (x := v 0) (.hyp (by simp))
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp))
    (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self)

theorem advance_level :
    Ctx [guardF p,progressive (Radix.code p)] (stepF p (level p (v 0))) := by
  apply Ctx.gen
  apply Ctx.discharge
  have eq : prevF p (level p (v 0)) = lower p (v 0) := by
    unfold prevF lower
    rw [show (v 0).shift = v 1 from rfl,pair_id a,level_sub a];rfl
  simp only [List.map_cons,List.map_nil,Formula.shift,guardF_sub a,prog_sub a,eq]
  apply Ctx.mp (Ctx.discharge (p := all (cell p (v 1) (v 0))) ?_) (all_cells a)
  apply Ctx.gen
  let B := all (cell p (v 1) (v 0))
  let Δ := [B.shift,(lower p (v 0)).shift,guardF p,progressive (Radix.code p)]
  simp only [List.map_cons,List.map_nil,show (guardF p).shift = guardF p from guardF_sub a _,
    show (progressive (Radix.code p)).shift = progressive (Radix.code p) from prog_sub a _]
  have g : Ctx Δ (guardF p) := .hyp (by simp [Δ])
  have k : Ctx Δ (someN (key (v 2) (v 1) (v 0))) :=
    ((Ctx.left (Ctx.right g)).specialize (v 1)).specialize (v 0)
  apply Ctx.useN k
  let Γ := key (v 2) (v 1) (v 0) :: Δ.map Formula.shift
  have f : Ctx Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have u : Ctx Γ (cell p (v 2) (v 0)) := by
    have r := f.specialize (v 0)
    simp only [inst,cell_sub a] at r
    exact r
  rw [Formula.shift,safe_sub a]
  exact read_cell a u (.hyp List.mem_cons_self)

theorem all_levels (d : TI p) :
    Ctx [guardF p,progressive (Radix.code p)] (all (level p (v 0))) :=
  .mp (.known (along a d (level p (v 0)))) (advance_level a)

theorem under_guard (d : TI p) :
    Ctx [guardF p,progressive (Radix.code p)] (all excluded) := by
  let B := all (level p (v 0))
  apply Ctx.mp (Ctx.discharge (p := B) ?_) (all_levels a d)
  apply Ctx.gen
  let Δ := [B.shift,(guardF p).shift,(progressive (Radix.code p)).shift]
  have g : Ctx Δ (guardF p).shift := .hyp (by simp [Δ])
  rw [Formula.shift,guardF_sub a] at g
  have u : Ctx Δ (someN (ceilingF p (v 0) (v 1))) := by
    have t := (Ctx.left g).specialize (v 0)
    simp only [inst,someN,neg,sub,ceilingF_sub a] at t
    exact t
  apply Ctx.useN u
  let Γ := ceilingF p (v 0) (v 1) :: Δ.map Formula.shift
  have h : Ctx Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have l : Ctx Γ (level p (v 0)) := by
    have t := h.specialize (v 0)
    simp only [inst,level_sub a] at t
    exact t
  apply Ctx.mp (read_level a l (v 1))
  apply Ctx.gen
  apply Ctx.discharge
  let ctx := far p (v 1) (v 0) (v 2) :: Γ.map Formula.shift
  have c : Ctx ctx (ceilingF p (v 0) (v 1)).shift := .hyp (by simp [ctx,Γ])
  exact Ctx.absurd (.mp (Ctx.openAll c) (.hyp List.mem_cons_self))

theorem power_ti (d : TI p) : TI (Radix.code p) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.byCases (f := guardF p)
  · exact under_guard a d
  · apply Ctx.gen
    have g : Ctx [(neg (guardF p)).shift,(progressive (Radix.code p)).shift]
        (progressive (Radix.code p)).shift := .hyp (by simp)
    conv at g => rhs; rw [Formula.shift,prog_sub a]
    apply Ctx.mp (use_progressive a g (v 0))
    apply Ctx.gen
    apply Ctx.discharge
    let E := both (guardF p) (raw p (v 0) (v 1))
    have e : Ctx [E,(neg (guardF p)).shift.shift,(progressive (Radix.code p)).shift.shift] E :=
      .hyp List.mem_cons_self
    have n : Ctx [E,(neg (guardF p)).shift.shift,(progressive (Radix.code p)).shift.shift]
        (neg (guardF p)).shift.shift := .hyp (by simp)
    conv at n => rhs; simp only [Formula.shift,neg,sub,guardF_sub a]
    exact Ctx.absurd (.mp n (Ctx.left e))


end Googology.Z.First.Powers
