import GoogologyProofs.Z.Substitute
import GoogologyProofs.Z2.ProductStep

namespace Googology.Z.First.Pairs
open Z2 Formula Extend Induct Z2.Product

variable {p q : Formula} {Γ : List Formula}
variable {a b y x : Term}

theorem use_comparison (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (e : Ctx Γ (Product.edge p q y x)) (h : Ctx Γ (addr x a b)) :
    Ctx Γ (neg (both (outer p y a) (inner q y a b))) := by
  have t := ((Ctx.right e).specialize a).specialize b
  simp only [inst,sub,outer_sub hp,inner_sub hq,Term.shift_sub,Term.cancel,Term.sub,
    v,addr,both,neg] at t
  simp only [Term.up,push,Term.sub,Term.cancel] at t
  exact .mp t h

theorem outer_case (hp : arithmetic 2 p) :
    Ctx Γ (imp (rows p a) (imp (mem y 0) (outer p y a))) := by
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := addr y.shift.shift (v 1) (v 0) :: (pair p (v 0) a.shift).shift ::
    mem y.shift.shift 0 :: (rows p a).shift.shift :: (Γ.map Formula.shift).map Formula.shift
  have g : Ctx Δ (rows p a).shift.shift := .hyp (by simp [Δ])
  have u : Ctx Δ (pair p (v 0) a.shift).shift := .hyp (by simp [Δ])
  have use : Ctx Δ (imp (pair p (v 0) a.shift).shift (fullRow (v 0)).shift) := by
    have t : Ctx Δ (rows p a).shift.shift := g
    have r := t.specialize (v 1)
    simp only [Formula.shift,inst,sub,pair_sub hp,Term.shift_sub,Term.cancel] at r ⊢
    exact r
  have cell : Ctx Δ (clearAt (v 1) (v 0)) := Ctx.openAll (.mp use u)
  have adr : Ctx Δ (addr y.shift.shift (v 1) (v 0)) := .hyp List.mem_cons_self
  have m : Ctx Δ (mem y.shift.shift 0) := .hyp (by simp [Δ])
  exact .mp (.mp (cell.specialize y.shift.shift) adr) m

theorem inner_case :
    Ctx Γ (imp (cells q a b) (imp (mem y 0) (inner q y a b))) := by
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := addr y.shift a.shift (v 0) :: pair q (v 0) b.shift ::
    mem y.shift 0 :: (cells q a b).shift :: Γ.map Formula.shift
  have c : Ctx Δ (cells q a b).shift := .hyp (by simp [Δ])
  have r : Ctx Δ (imp (pair q (v 0) b.shift) (clearAt a.shift (v 0))) := Ctx.openAll c
  have u := Ctx.mp r (.hyp (by simp [Δ]))
  have m : Ctx Δ (mem y.shift 0) := .hyp (by simp [Δ])
  have t := u.specialize y.shift
  simp only [inst,sub,addr,both,neg,Term.sub,Term.cancel] at t
  exact .mp (.mp t (.hyp List.mem_cons_self)) m

theorem dismiss (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (r : Ctx Γ (rows p a)) (c : Ctx Γ (cells q a b))
    (h : Ctx Γ (addr x a b)) (e : Ctx Γ (Product.edge p q y x)) :
    Ctx Γ (neg (mem y 0)) := by
  apply Ctx.discharge
  have m : Ctx (mem y 0 :: Γ) (mem y 0) := .hyp List.mem_cons_self
  exact .mp (use_comparison hp hq e h).add
    (Ctx.join (.mp (.mp (outer_case hp) r.add) m) (.mp (.mp inner_case c.add) m))

theorem use_progressive (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (g : Ctx Γ (progressive (Product.code p q))) (x : Term) :
    Ctx Γ (imp (all (imp (Product.edge p q (v 0) x.shift) excluded)) (neg (mem x 0))) := by
  have t := g.specialize x
  simp only [inst,smaller,sub,Product.code,edge_sub hp hq] at t
  exact t

theorem step_at_cell (hp : arithmetic 2 p) (hq : arithmetic 2 q) :
    Ctx [cells q (v 1) (v 0),rows p (v 1),progressive (Product.code p q)]
      (clearAt (v 1) (v 0)) := by
  have rs (i) : (rows p (v i)).shift = rows p (v (i+1)) := rows_sub hp _ _
  have cs (i j) : (cells q (v i) (v j)).shift = cells q (v (i+1)) (v (j+1)) :=
    cells_sub hq _ _ _
  apply Ctx.gen
  apply Ctx.discharge
  simp only [List.map_cons,List.map_nil,cs,rs,prog_shift hp hq]
  let Δ := [addr (v 0) (v 2) (v 1),cells q (v 2) (v 1),rows p (v 2),progressive (Product.code p q)]
  have g : Ctx Δ (progressive (Product.code p q)) := .hyp (by simp [Δ])
  apply Ctx.mp (use_progressive hp hq g (v 0))
  apply Ctx.gen
  apply Ctx.discharge
  simp only [Δ,List.map_cons,List.map_nil,cs,rs,prog_shift hp hq]
  exact dismiss (a := v 3) (b := v 2) (x := v 1) (y := v 0) hp hq
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    (.hyp List.mem_cons_self)

theorem rows_done (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (dp : TI p) (dq : TI q) :
    Ctx [progressive (Product.code p q)] (all (fullRow (v 0))) := by
  apply Ctx.mp (.known (along hp dp (fullRow (v 0))))
  apply Ctx.gen
  apply Ctx.discharge
  have r : prevF p (fullRow (v 0)) = rows p (v 0) := by
    unfold prevF rows
    rw [show (v 0).shift = v 1 from rfl,pair_id hp];rfl
  simp only [List.map_cons,List.map_nil,prog_shift hp hq,r]
  apply Ctx.mp (.known (along hq dq (clearAt (v 1) (v 0))))
  apply Ctx.gen
  apply Ctx.discharge
  have c : prevF q (clearAt (v 1) (v 0)) = cells q (v 1) (v 0) := by
    unfold prevF cells
    rw [show (v 0).shift = v 1 from rfl,pair_id hq];rfl
  simp only [List.map_cons,List.map_nil,prog_shift hp hq,c,
    show (rows p (v 0)).shift = rows p (v 1) from rows_sub hp _ _]
  exact step_at_cell hp hq

theorem product_ti (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (dp : TI p) (dq : TI q) : TI (Product.code p q) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.mp (Ctx.discharge (p := all (fullRow (v 0))) ?_) (rows_done hp hq dp dq)
  apply Ctx.gen
  let G := progressive (Product.code p q)
  let F := all (fullRow (v 0))
  have g : Ctx [F,G] G := .hyp (by simp)
  have hg : G.shift = G := prog_shift hp hq
  change Ctx [F,G.shift] excluded
  rw [hg]
  apply Ctx.mp (use_progressive hp hq g (v 0))
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let E := Product.edge p q (v 0) (v 1)
  have e : Ctx [mem (v 0) 0,E,F,G.shift] E := .hyp (by simp)
  apply Ctx.mp (Ctx.left e)
  apply Ctx.gen
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := [addr (v 2) (v 1) (v 0),mem (v 2) 0,E.shift.shift,F,G.shift.shift.shift]
  have f : Ctx Δ F := .hyp (by simp [Δ])
  have one : Ctx Δ (fullRow (v 1)) := f.specialize (v 1)
  have cell : Ctx Δ (clearAt (v 1) (v 0)) := one.specialize (v 0)
  have m : Ctx Δ (mem (v 2) 0) := .hyp (by simp [Δ])
  exact .mp (.mp (cell.specialize (v 2)) (.hyp List.mem_cons_self)) m


end Googology.Z.First.Pairs
