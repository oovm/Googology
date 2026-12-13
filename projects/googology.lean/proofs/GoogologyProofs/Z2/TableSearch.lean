import GoogologyProofs.Z2.TableFormula

namespace Googology.Z2.Hereditary
open Digits Scan

variable {A : Type} [Primcodable A]

theorem bit_prim {t x y : A → ℕ} (p : Primrec t) (h : Primrec x) (k : Primrec y) :
    PrimrecPred (fun a => bit (t a) (x a) (y a)) :=
  Primrec.eq.comp (prim_digit.comp p (Primrec₂.natPair.comp h k)) (Primrec.const 1)

theorem lift_rec {t x y n : A → ℕ} (p : Primrec t) (h : Primrec x) (k : Primrec y)
    (b : Primrec n) (u : ∀ a, x a ≤ n a) (w : ∀ a, y a ≤ n a) :
    ComputablePred (fun a => Lift (bit (t a)) (x a) (y a)) := by
  have dx : Primrec (fun a : A × ℕ => digit (x a.1) a.2) :=
    prim_digit.comp (h.comp Primrec.fst) Primrec.snd
  have dy : Primrec (fun a : A × ℕ => digit (y a.1) a.2) :=
    prim_digit.comp (k.comp Primrec.fst) Primrec.snd
  have proj : Primrec (fun a : (A × ℕ) × ℕ => (a.1.1,a.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have prev : PrimrecPred (fun a : (A × ℕ) × ℕ => bit (t a.1.1) a.1.2 a.2) :=
    bit_prim (p.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have top := Scan.bounded (b.to_comp.comp Computable.fst)
    (disj prev.computablePred.not (Primrec.eq.comp (dx.comp proj) (dy.comp proj)).computablePred)
  have lt := someBound b.to_comp (conj (Primrec.nat_lt.comp dx dy).computablePred top)
  have tie := conj (Scan.bounded b.to_comp (Primrec.eq.comp dx dy).computablePred)
    (Primrec.nat_lt.comp h k).computablePred
  exact equivalent (disj lt tie) (fun a => (finite _ (u a) (w a)).symm)

theorem table_rec : ComputablePred (fun a : ℕ × ℕ => Table a.1 a.2) := by
  let B := ((ℕ × ℕ) × ℕ) × ℕ
  have t : Primrec (fun a : B => a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun a : B => a.1.2) := Primrec.snd.comp Primrec.fst
  have y : Primrec (fun a : B => a.2) := Primrec.snd
  have h := (bit_prim t x y).computablePred
  have g := lift_rec t x y (Primrec.nat_add.comp x y) (fun _ => Nat.le_add_right _ _)
    (fun _ => Nat.le_add_left _ _)
  have law : ComputablePred (fun a : B => bit a.1.1.2 a.1.2 a.2 ↔
      Lift (bit a.1.1.2) a.1.2 a.2) :=
    equivalent (conj (disj h.not g) (disj g.not h)) (fun _ =>
      ⟨fun z => ⟨fun a => z.1.resolve_left (not_not.mpr a),
        fun a => z.2.resolve_left (not_not.mpr a)⟩,
        fun z => ⟨or_iff_not_imp_left.mpr (fun a => z.mp (of_not_not a)),
          or_iff_not_imp_left.mpr (fun a => z.mpr (of_not_not a))⟩⟩)
  exact Scan.bounded Computable.fst (Scan.bounded (Computable.fst.comp Computable.fst) law)

theorem search_total {R : ℕ → ℕ → Prop} (test : ComputablePred (fun a : ℕ × ℕ => R a.1 a.2))
    (exists_row : ∀ n, ∃ t, R n t) : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, R n (f n) := by
  obtain ⟨g,c,e⟩ := ComputablePred.computable_iff.mp test
  have law (n t) : R n t ↔ g (n,t) = true := Iff.of_eq (congrFun e (n,t))
  let p : ℕ → ℕ →. Bool := fun n t => Part.some (g (n,t))
  have find : Partrec (fun n => Nat.rfind (p n)) := Partrec.rfind (p := p) c
  have total (n : ℕ) : ∃ t, t ∈ Nat.rfind (p n) := by
    obtain ⟨i,u⟩ := exists_row n
    obtain ⟨t,h,_⟩ := Nat.rfind_min' (p := fun j => g (n,j)) ((law _ _).mp u)
    exact ⟨t,h⟩
  choose f hf using total
  refine ⟨f,find.of_eq_tot hf,fun n => (law _ _).mpr ?_⟩
  have h := Nat.rfind_spec (hf n)
  exact (Part.mem_some_iff.mp h).symm

theorem search : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Table n (f n) :=
  search_total table_rec exists_table

theorem read_table {R : ℕ → ℕ → Prop} {f : ℕ → ℕ} (c : Computable f)
    (h : ∀ x y, bit (f (x+y+1)) x y ↔ R x y) :
    ComputablePred (fun a : ℕ × ℕ => R a.1 a.2) := by
  have u := c.comp (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to_comp
  have d := prim_digit.to_comp.comp u Primrec₂.natPair.to_comp
  have l := Primrec.eq.decide.to_comp.comp d (Computable.const 1)
  apply equivalent (p := fun a : ℕ × ℕ => bit (f (a.1+a.2+1)) a.1 a.2)
  · exact ComputablePred.computable_iff.mpr ⟨_,l,funext fun a => propext (by simp [bit])⟩
  · exact fun a => h a.1 a.2

theorem recursive : ComputablePred (fun a : ℕ × ℕ => Earlier a.1 a.2) := by
  obtain ⟨f,c,h⟩ := search
  exact read_table c (fun _ _ => correct (h _) (by omega) (by omega))

end Googology.Z2.Hereditary
