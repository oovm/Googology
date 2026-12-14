import GoogologyProofs.Z.Best
import GoogologyProofs.Z.TableBound

namespace Googology.Z.Table
open Z2 Formula Extend

/-- The first argument packs a length and a table. -/
def Beats (p : Formula) (a y : Nat) :=
  ∃ i < a.unpair.1, Match p y a.unpair.2 i ∧ near p y a.unpair.2 i

def Reads (a u : Nat) := pos (data a.unpair.2) a.unpair.1 = u

theorem prim_beats (p : Formula) : PrimrecRel (Beats p) := by
  have f : Primrec (fun a : (Nat × Nat) × Nat => a.1.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have y : Primrec (fun a : (Nat × Nat) × Nat => a.1.2) := Primrec.snd.comp Primrec.fst
  have k : Primrec (fun a : Nat × Nat => a.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  exact some_lt (P := fun a : Nat × Nat => fun i =>
    Match p a.2 a.1.unpair.2 i ∧ near p a.2 a.1.unpair.2 i)
    k ((prim_match p y f Primrec.snd).and (prim_near p y f Primrec.snd))

theorem prim_reads : PrimrecRel Reads := by
  have f := Primrec.unpair.comp (Primrec.fst (α := Nat) (β := Nat))
  exact Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp
    (prim_data (Primrec.snd.comp f) _ (Primrec.fst.comp f)))) Primrec.snd

/-- Predicates u and w are closed arithmetic comparisons. The only
    set variable used by this formula is X, in slot zero. -/
def bestF (u : Formula) (k x : Term) :=
  both (mem x 0) (someN (both (Product.addr (v 0) k.shift x.shift)
    (all (imp (mem (v 0) 0) (neg (pair u (v 1) (v 0)))))))

def readF (w : Formula) (i x y : Term) :=
  someN (both (Product.addr (v 0) i.shift x.shift) (pair w (v 0) y.shift))

def imageF (u w : Formula) :=
  someN (someN (both (bestF u (.succ (v 1)) (v 0)) (readF w (v 1) (v 0) (v 2))))

theorem bestF_iff {p u} (a : arithmetic 2 u) (e : rel u = Beats p) (env S k x) :
    holds env S (bestF u k x) ↔ Best p (S 0) (k.eval env) (x.eval env) := by
  simp only [bestF,holds_both,holds_someN,holds,Product.addr_holds,holds_neg,
    Product.pair_holds a,e,Term.eval,push,Radix.eval_shift]
  simp [Best,Beats]

theorem readF_iff {w} (a : arithmetic 2 w) (e : rel w = Reads) (env S i x y) :
    holds env S (readF w i x y) ↔ pos (data (x.eval env)) (i.eval env) = y.eval env := by
  simp only [readF,holds_both,holds_someN,Product.addr_holds,Product.pair_holds a,e,
    Term.eval,push,Radix.eval_shift]
  simp [Reads]

theorem imageF_iff {p u w} (a : arithmetic 2 u) (e : rel u = Beats p)
    (b : arithmetic 2 w) (d : rel w = Reads) (env S) :
    holds env S (imageF u w) ↔ Image p (S 0) (env 0) := by
  simp only [imageF,holds_someN,holds_both,bestF_iff a e,readF_iff b d,Term.eval,push,Image]

theorem formula_image (p : Formula) :
    ∃ q, ∀ env S, holds env S q ↔ Image p (S 0) (env 0) := by
  obtain ⟨u,a,e⟩ := Definable.binary (prim_beats p)
  obtain ⟨w,b,d⟩ := Definable.binary prim_reads
  exact ⟨imageF u w,imageF_iff a e b d⟩

end Googology.Z.Table
