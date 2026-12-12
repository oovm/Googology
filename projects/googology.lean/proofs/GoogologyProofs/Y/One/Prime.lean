import GoogologyProofs.Y.One.Linked

namespace Googology.Y.One.Prime
open Triangle

abbrev State := {x : Term // Single x.val}
abbrev Earlier := Subrel WordLt (fun x => Single x.val)

def machine : VM State ℕ where
  exec x d y := program.exec x.val d y.val

def seed (n : ℕ) : State := ⟨One.seed n,by
  refine ⟨by simp [One.seed],fun i h b => ?_⟩
  change i < 2 at b
  rw [show i = 1 by omega]
  change 1 < n+2
  omega⟩

variable {x y : Term} {n : ℕ}

theorem copies_acc (a : Acc program.Step x) (d) (eq : y.val = copies x.val d) :
    Acc program.Step y := by
  induction d generalizing y with
  | zero =>
    rw [show y = x from Subtype.ext eq]
    exact a
  | succ d ih =>
    rw [copies] at eq
    have g : Standard (copies x.val d) := by
      have pre : copies x.val d <+: y.val := by
        rw [eq]
        clear eq ih
        induction d with
        | zero => exact ⟨x.val,rfl⟩
        | succ i h =>
          obtain ⟨v,e⟩ := h
          refine ⟨v,?_⟩
          change (x.val ++ copies x.val i) ++ v = x.val ++ (x.val ++ copies x.val i)
          rw [List.append_assoc,e]
      exact prefix_standard y.property pre
    exact Offset.append_acc a (ih (y := ⟨_,g⟩) rfl) eq

theorem drop_step (w : Term) (live : w.val ≠ []) :
    program.Step (⟨_,prefix_standard w.property (List.dropLast_prefix _)⟩ : Term) w :=
  ⟨0,live,zero (legal w.property) live⟩

theorem to_full {w : State} (a : Acc machine.Step w) : Acc program.Step w.val := by
  induction a with
  | intro w _ ih =>
    let n := w.val.val.length-1
    have s := w.property
    have len : w.val.val.length = n+1 := by have := List.length_pos_iff.mpr s.1;omega
    have g := legal w.val.property
    constructor
    rintro y ⟨d,e⟩
    by_cases z : n = 0
    · have l : w.val.val = [1] := by
        have h := g.2.resolve_left s.1
        have b := len.trans (by rw [z] : n+1 = 0+1)
        generalize w.val.val = u at h b ⊢
        cases u with
        | nil => contradiction
        | cons a u => simp at h b;rw [h,b]
      have out : y.val = [] := by
        have h : instruction w.val.val d = some y.val := e.2
        rw [l] at h
        exact (Option.some.inj h).symm
      exact through_three (by rw [out];decide)
    have pos : 0 < n := by omega
    have high := s.2 n pos (by omega)
    by_cases twoEnd : (initial w.val.val).value n = 2
    · let v : State := ⟨⟨_,prefix_standard w.val.property (List.dropLast_prefix _)⟩,
        single_drop s len pos⟩
      have b := ih v (drop_step w.val s.1)
      exact copies_acc b d (Option.some.inj (e.2.symm.trans (two g s len twoEnd d)))
    · exact ih ⟨y,large g s len (by omega) e⟩ ⟨d,e⟩

theorem acc_iff (w : State) : Acc machine.Step w ↔ Acc program.Step w.val :=
  ⟨to_full,fun h => InvImage.accessible (r := program.Step) (a := w) Subtype.val h⟩

theorem terminates_iff : program.Terminates ↔ machine.Terminates :=
  ⟨fun h => ⟨fun w => (acc_iff w).mpr (h.apply _)⟩,
    fun h => seed_test.mpr fun k => to_full (h.apply (seed k))⟩

theorem single_prefix {x : State} {u v : List ℕ} (p : u <+: x.val.val)
    (l : 0 < u.length) (e : x.val.val < u ++ v) (first : v.head? = some 1) :
    x.val.val = u := by
  obtain ⟨s,b⟩ := p
  symm at b
  cases s with
  | nil => simpa using b
  | cons z s =>
    have g := x.property.2 u.length l (by rw [b];simp)
    simp [initial,b] at g
    cases v with
    | nil => contradiction
    | cons a v =>
      simp at first
      subst a
      have strict : u ++ 1 :: v < x.val.val := by
        rw [b]
        apply List.Lex.append_left
        exact .rel g
      exact (lt_asymm e strict).elim

theorem cap {x : State} {u : Term} {d} (y : Term) (eq : y.val = copies u.val d)
    (s : Single u.val) (h : x.val.val ≤ y.val) : x.val.val ≤ u.val := by
  by_contra! l
  have p : u.val <+: x.val.val := by
    have a : u.val <+: y.val := by
      rw [eq];cases d with
      | zero => exact List.prefix_rfl
      | succ d => exact ⟨_,rfl⟩
    rcases barrier (legal y.property) a ((below_iff (x := x.val) (y := y)).mp h) with r | r
    · exact (l.not_ge ((below_iff (x := x.val) (y := u)).mpr r)).elim
    · exact r
  cases d with
  | zero => exact l.not_ge (by simpa [eq,copies] using h)
  | succ d =>
    have first : (copies u.val d).head? = some 1 := by
      have f := (legal u.property).2.resolve_left s.1
      cases d with
      | zero => exact f
      | succ d => simp [copies,List.head?_append,f]
    have ht : x.val.val < u.val ++ copies u.val d := by
      rw [copies] at eq
      rw [eq] at h
      refine lt_of_le_of_ne h ?_
      intro b
      have ne : copies u.val d ≠ [] := fun g => by simp [g] at first
      have v := x.property.2 u.val.length (List.length_pos_iff.mpr s.1)
        (by rw [b,List.length_append];have := List.length_pos_iff.mpr ne;omega)
      simp [initial,b,List.getElem?_append_right,← List.head?_eq_getElem?,first] at v
    exact l.ne (single_prefix p (List.length_pos_iff.mpr s.1) ht first).symm

theorem covers_one {x y : State} (l : Earlier x y) :
    ∃ z, machine.Step z y ∧ (x = z ∨ Earlier x z) := by
  obtain ⟨v,⟨d,e⟩,h⟩ := covers (a := x.val) (b := y.val) l
  have le : x.val.val ≤ v.val := h.elim (fun b => by rw [b]) (fun t => le_of_lt t)
  let n := y.val.val.length-1
  have s := y.property
  have len : y.val.val.length = n+1 := by have := List.length_pos_iff.mpr s.1;omega
  have g := legal y.val.property
  have pos : 0 < n := by
    have ge : 1 ≤ x.val.val.length := List.length_pos_iff.mpr x.property.1
    by_contra! z
    have u : (initial y.val.val).value n = 1 := by
      simp [initial,show n = 0 by omega,← List.head?_eq_getElem?,g.2.resolve_left s.1]
    have rem : instruction y.val.val d = some y.val.val.dropLast := by
      unfold instruction;exact ite_eq_left u
    have empty : v.val = [] := by
      rw [Option.some.inj (e.2.symm.trans rem)]
      exact List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast];omega)
    rw [empty] at le
    apply x.property.1
    generalize x.val.val = w at le ⊢
    cases w with
    | nil => rfl
    | cons a w => exact (not_lt_of_ge le (show [] < a :: w from List.Lex.nil)).elim
  have high := s.2 n pos (by omega)
  by_cases b : (initial y.val.val).value n = 2
  · let u : State := ⟨⟨_,prefix_standard y.val.property (List.dropLast_prefix _)⟩,single_drop s len pos⟩
    have t := cap (x := x) (u := u.val) (d := d) v
      (Option.some.inj (e.2.symm.trans (two g s len b d))) u.property le
    exact ⟨u,drop_step y.val s.1,t.eq_or_lt.imp_left (fun q => Subtype.ext (Subtype.ext q))⟩
  · exact ⟨⟨v,large g s len (by omega) e⟩,⟨d,e⟩,h.imp_left Subtype.ext⟩

end Googology.Y.One.Prime
