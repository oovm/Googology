import GoogologyProofs.Z2.Product
import GoogologyProofs.Z2.FragmentRules

namespace Googology.Z2.Product
open Formula Extend Induct Fragment
variable {n : Nat}

def clearAt (a b : Term) := all (imp (addr (v 0) a.shift b.shift) excluded)
def fullRow (a : Term) := all (clearAt a.shift (v 0))
def rows (p : Formula) (a : Term) := all (imp (pair p (v 0) a.shift) (fullRow (v 0)))
def cells (q : Formula) (a b : Term) :=
  all (imp (pair q (v 0) b.shift) (clearAt a.shift (v 0)))

variable {p q : Formula} {Γ : List Formula}
variable {a b y x : Term}

theorem outer_sub (hp : arithmetic 2 p) (y a : Term) (σ : Nat → Term) :
    (outer p y a).sub σ = outer p (y.sub σ) (a.sub σ) := by
  simp only [outer,addr,both,neg,sub,Term.sub,Term.shift_sub,pair_sub hp];rfl

theorem inner_sub (hq : arithmetic 2 q) (y a b : Term) (σ : Nat → Term) :
    (inner q y a b).sub σ = inner q (y.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [inner,addr,both,neg,sub,Term.sub,Term.shift_sub,pair_sub hq];rfl

theorem rows_sub (hp : arithmetic 2 p) (a : Term) (σ : Nat → Term) :
    (rows p a).sub σ = rows p (a.sub σ) := by
  simp only [rows,sub,pair_sub hp,Term.shift_sub]
  rfl

theorem cells_sub (hq : arithmetic 2 q) (a b : Term) (σ : Nat → Term) :
    (cells q a b).sub σ = cells q (a.sub σ) (b.sub σ) := by
  simp only [cells,clearAt,addr,both,neg,excluded,sub,pair_sub hq,Term.sub,Term.shift_sub]
  rfl

theorem compare_at (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (e : Ctx n Γ (edge p q y x)) (h : Ctx n Γ (addr x a b)) :
    Ctx n Γ (neg (both (outer p y a) (inner q y a b))) := by
  have t := ((Ctx.right e).specialize a).specialize b
  simp only [inst,sub,outer_sub hp,inner_sub hq,Term.shift_sub,Term.cancel,Term.sub,
    v,addr,both,neg] at t
  simp only [Term.up,push,Term.sub,Term.cancel] at t
  exact .mp t h

theorem excluded_outer (hp : arithmetic 2 p) :
    Ctx n Γ (imp (rows p a) (imp (mem y 0) (outer p y a))) := by
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := addr y.shift.shift (v 1) (v 0) :: (pair p (v 0) a.shift).shift ::
    mem y.shift.shift 0 :: (rows p a).shift.shift :: (Γ.map Formula.shift).map Formula.shift
  have g : Ctx n Δ (rows p a).shift.shift := .hyp (by simp [Δ])
  have u : Ctx n Δ (pair p (v 0) a.shift).shift := .hyp (by simp [Δ])
  have use : Ctx n Δ (imp (pair p (v 0) a.shift).shift (fullRow (v 0)).shift) := by
    have t : Ctx n Δ (rows p a).shift.shift := g
    have r := t.specialize (v 1)
    simp only [Formula.shift,inst,sub,pair_sub hp,Term.shift_sub,Term.cancel] at r ⊢
    exact r
  have cell : Ctx n Δ (clearAt (v 1) (v 0)) := Ctx.openAll (.mp use u)
  have adr : Ctx n Δ (addr y.shift.shift (v 1) (v 0)) := .hyp List.mem_cons_self
  have m : Ctx n Δ (mem y.shift.shift 0) := .hyp (by simp [Δ])
  exact .mp (.mp (cell.specialize y.shift.shift) adr) m

theorem excluded_inner :
    Ctx n Γ (imp (cells q a b) (imp (mem y 0) (inner q y a b))) := by
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := addr y.shift a.shift (v 0) :: pair q (v 0) b.shift ::
    mem y.shift 0 :: (cells q a b).shift :: Γ.map Formula.shift
  have c : Ctx n Δ (cells q a b).shift := .hyp (by simp [Δ])
  have r : Ctx n Δ (imp (pair q (v 0) b.shift) (clearAt a.shift (v 0))) := Ctx.openAll c
  have u := Ctx.mp r (.hyp (by simp [Δ]))
  have m : Ctx n Δ (mem y.shift 0) := .hyp (by simp [Δ])
  have t := u.specialize y.shift
  simp only [inst,sub,addr,both,neg,Term.sub,Term.cancel] at t
  exact .mp (.mp t (.hyp List.mem_cons_self)) m

theorem eliminate (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (r : Ctx n Γ (rows p a)) (c : Ctx n Γ (cells q a b))
    (h : Ctx n Γ (addr x a b)) (e : Ctx n Γ (edge p q y x)) :
    Ctx n Γ (neg (mem y 0)) := by
  apply Ctx.discharge
  have m : Ctx n (mem y 0 :: Γ) (mem y 0) := .hyp List.mem_cons_self
  exact .mp (compare_at hp hq e h).add
    (Ctx.join (.mp (.mp (excluded_outer hp) r.add) m) (.mp (.mp excluded_inner c.add) m))

theorem prog_shift (hp : arithmetic 2 p) (hq : arithmetic 2 q) :
    (progressive (code p q)).shift = progressive (code p q) := by
  simp only [Formula.shift,progressive,smaller,excluded,neg,sub,code,edge_sub hp hq]
  rfl

theorem prog_at (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (g : Ctx n Γ (progressive (code p q))) (x : Term) :
    Ctx n Γ (imp (all (imp (edge p q (v 0) x.shift) excluded)) (neg (mem x 0))) := by
  have t := g.specialize x
  simp only [inst,smaller,sub,code,edge_sub hp hq] at t
  exact t

theorem cell_step (hp : arithmetic 2 p) (hq : arithmetic 2 q) :
    Ctx n [cells q (v 1) (v 0),rows p (v 1),progressive (code p q)]
      (clearAt (v 1) (v 0)) := by
  have rs (i) : (rows p (v i)).shift = rows p (v (i+1)) := rows_sub hp _ _
  have cs (i j) : (cells q (v i) (v j)).shift = cells q (v (i+1)) (v (j+1)) :=
    cells_sub hq _ _ _
  apply Ctx.gen
  apply Ctx.discharge
  simp only [List.map_cons,List.map_nil,cs,rs,prog_shift hp hq]
  let Δ := [addr (v 0) (v 2) (v 1),cells q (v 2) (v 1),rows p (v 2),progressive (code p q)]
  have g : Ctx n Δ (progressive (code p q)) := .hyp (by simp [Δ])
  apply Ctx.mp (prog_at hp hq g (v 0))
  apply Ctx.gen
  apply Ctx.discharge
  simp only [Δ,List.map_cons,List.map_nil,cs,rs,prog_shift hp hq]
  exact eliminate (a := v 3) (b := v 2) (x := v 1) (y := v 0) hp hq
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    (.hyp List.mem_cons_self)

theorem complete_rows (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (dp : Proof n (least p)) (dq : Proof n (least q)) :
    Ctx n [progressive (code p q)] (all (fullRow (v 0))) := by
  apply Ctx.mp (.known (along hp dp (fullRow (v 0)) (by simp [fullRow,clearAt,addr,excluded,both,neg,firstOrder])))
  apply Ctx.gen
  apply Ctx.discharge
  have r : prevF p (fullRow (v 0)) = rows p (v 0) := by
    unfold prevF rows
    rw [show (v 0).shift = v 1 from rfl,pair_id hp];rfl
  simp only [List.map_cons,List.map_nil,prog_shift hp hq,r]
  apply Ctx.mp (.known (along hq dq (clearAt (v 1) (v 0)) (by simp [clearAt,addr,excluded,both,neg,firstOrder])))
  apply Ctx.gen
  apply Ctx.discharge
  have c : prevF q (clearAt (v 1) (v 0)) = cells q (v 1) (v 0) := by
    unfold prevF cells
    rw [show (v 0).shift = v 1 from rfl,pair_id hq];rfl
  simp only [List.map_cons,List.map_nil,prog_shift hp hq,c,
    show (rows p (v 0)).shift = rows p (v 1) from rows_sub hp _ _]
  exact cell_step hp hq

theorem product_at (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (dp : Proof n (least p)) (dq : Proof n (least q)) : Proof n (least (code p q)) := by
  apply Proof.setGen
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.mp (Ctx.discharge (p := all (fullRow (v 0))) ?_) (complete_rows hp hq dp dq)
  apply Ctx.gen
  let G := progressive (code p q)
  let F := all (fullRow (v 0))
  have g : Ctx n [F,G] G := .hyp (by simp)
  have hg : G.shift = G := prog_shift hp hq
  change Ctx n [F,G.shift] excluded
  rw [hg]
  apply Ctx.mp (prog_at hp hq g (v 0))
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let E := edge p q (v 0) (v 1)
  have e : Ctx n [mem (v 0) 0,E,F,G.shift] E := .hyp (by simp)
  apply Ctx.mp (Ctx.left e)
  apply Ctx.gen
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := [addr (v 2) (v 1) (v 0),mem (v 2) 0,E.shift.shift,F,G.shift.shift.shift]
  have f : Ctx n Δ F := .hyp (by simp [Δ])
  have one : Ctx n Δ (fullRow (v 1)) := f.specialize (v 1)
  have cell : Ctx n Δ (clearAt (v 1) (v 0)) := one.specialize (v 0)
  have m : Ctx n Δ (mem (v 2) 0) := .hyp (by simp [Δ])
  exact .mp (.mp (cell.specialize (v 2)) (.hyp List.mem_cons_self)) m

theorem least_product (hp : arithmetic 2 p) (hq : arithmetic 2 q)
    (dp : Proves (least p)) (dq : Proves (least q)) : Proves (least (code p q)) := by
  obtain ⟨i,h⟩ := exhaust dp
  obtain ⟨j,k⟩ := exhaust dq
  exact (product_at hp hq (h.raise (le_max_left i j)) (k.raise (le_max_right i j))).forget

end Googology.Z2.Product
