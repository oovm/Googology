import GoogologyProofs.Z.Inhabited

namespace Googology.Z.Table
open Z2 Formula Extend Induct First Arithmetic

/-- All three numerical tests, together with the raw comparison of codes.
    No assumption of well-foundedness is used to construct them. -/
structure Chart (p : Formula) where
  u : Formula
  d : Formula
  w : Formula
  raw : Formula
  a : arithmetic 2 u
  b : arithmetic 2 d
  c : arithmetic 2 w
  h : arithmetic 2 raw
  beats : rel u = Beats p
  digitAt : ∀ x y, rel d x y ↔ y = digit p x.unpair.1 x.unpair.2
  reads : rel w = Reads
  order : rel raw = Before p

theorem has_chart (p : Formula) : Nonempty (Chart p) := by
  obtain ⟨u,a,e⟩ := Definable.binary (prim_beats p)
  obtain ⟨d,b,f⟩ := digit_graph p
  obtain ⟨w,c,g⟩ := Definable.binary prim_reads
  obtain ⟨q,h,i⟩ := Definable.binary (primitive p)
  exact ⟨⟨u,d,w,q,a,b,c,h,e,f,g,i⟩⟩

namespace Chart
variable {p : Formula} (C : Chart p)

def code := both (laws C.u C.d C.w) C.raw
def image := projection C.u C.w (v 0)
def entry (i x z : Term) :=
  both (low C.u (.succ i) x) (readF C.w i x z)

theorem arith : arithmetic 2 C.code := ⟨⟨laws_arith C.a C.b C.c,C.h,trivial⟩,trivial⟩

theorem relation : rel C.code = Before p := by
  funext x y
  apply propext
  unfold code rel
  rw [holds_both,and_iff_right (laws_true C.a C.b C.c C.beats C.digitAt C.reads _ _)]
  exact Iff.of_eq (congrFun (congrFun C.order x) y)

theorem image_true (env S) : holds env S C.image ↔ Image p (S 0) (env 0) :=
  projection_iff C.a C.c C.beats C.reads _ _ _

theorem nonempty_proof : Proof (inhabitedF C.code C.image) :=
  inhabited C.a C.b C.c

theorem entry_sub (i x z : Term) (σ : Nat → Term) :
    (C.entry i x z).sub σ = C.entry (i.sub σ) (x.sub σ) (z.sub σ) := by
  simp only [entry,both,neg,sub,low_sub C.a,read_sub C.c,Term.sub]

theorem entry_iff (env S i x z) : holds env S (C.entry i x z) ↔
    Best p (S 0) (i.eval env + 1) (x.eval env) ∧ pos (data (x.eval env)) (i.eval env) = z.eval env := by
  rw [entry,holds_both,low_iff C.a C.beats,readF_iff C.c C.reads];rfl

/-- Slots, newest first: next value, next table, current table, index,
    current value. The free predicate is the same in both minima. -/
def adjacentF :=
  imp (progressive C.code)
    (imp (C.entry (v 3) (v 2) (v 4))
      (imp (C.entry (.succ (v 3)) (v 1) (v 0)) (pair p (v 0) (v 4))))

theorem adjacent_true (a : arithmetic 2 p) (env S) : holds env S C.adjacentF := by
  simp only [adjacentF,holds,open_below_iff C.arith C.relation,C.entry_iff,
    Product.pair_holds a,Term.eval]
  rintro o ⟨l,r⟩ ⟨m,t⟩
  have ne : ∃ x, S 0 x := ⟨_,l.1⟩
  have step := branch_descends a (best_pass ne o) (env 3)
  rw [← r,← t]
  unfold pos at step ⊢
  rw [m.read (ne := ne) o _ (Nat.lt_succ_self (env 3+1)),
      l.read (ne := ne) o _ (Nat.lt_succ_self (env 3))] at step
  exact step

theorem law_of_member {Γ : List Formula} {x : Term} (g : Ctx Γ (progressive C.code))
    (m : Ctx Γ (mem x 0)) : Ctx Γ (laws C.u C.d C.w) := by
  apply Ctx.mp (.known (.dne _))
  apply Ctx.discharge
  have h := g.specialize x
  rw [← prev_zero C.arith] at h
  simp only [inst,sub,prev_sub C.arith] at h
  apply Ctx.mp (Ctx.mp h.add ?_) m.add
  apply Ctx.gen
  apply Ctx.discharge
  let L := laws C.u C.d C.w
  let Δ := pair C.code (v 0) x.shift :: (neg L).shift :: Γ.map Formula.shift
  have n : Ctx Δ (neg L).shift := .hyp (by simp [Δ])
  conv at n => rhs; simp only [L,Formula.shift,neg,sub,stable_laws C.a C.b C.c]
  have z : Ctx Δ (pair C.code (v 0) x.shift) := .hyp List.mem_cons_self
  conv at z => rhs; simp only [pair,code,both,neg,sub,stable_laws C.a C.b C.c]
  exact Ctx.absurd (.mp n (Ctx.left z))

end Chart
end Googology.Z.Table
