import GoogologyProofs.Y.One.SumRank

namespace Googology.Y.One.SumRow
open Spine

variable {w s t : Word} {x y : Term} {a b d : ℕ}

theorem Tracks.unique (h : Tracks w s) (k : Tracks w t) : s = t := by
  have len : s.length = t.length := Nat.add_right_cancel (h.len.symm.trans k.len)
  have val (i) (l : i ≤ w.length) :
      (initial (1 :: 2 :: s)).value i = (initial (1 :: 2 :: t)).value i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_comm i 1,h.sum _ l,k.sum _ l,ih (by omega)]
  apply List.ext_getElem len
  intro i u v
  have q := val (i+2) (by rw [h.len];omega)
  simpa only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem u,
    List.getElem?_eq_getElem v,Option.getD_some] using q

def last (s : Word) := tip (1 :: 2 :: s)

theorem last_append (s : Word) (a : ℕ) : last (s ++ [a]) = a :=
  tip_end (1 :: 2 :: s) a

theorem Tracks.push (h : Tracks w s) (a : ℕ) :
    Tracks (w ++ [a]) (s ++ [last s + a]) := by
  refine ⟨by simp [h.len],fun i l => ?_⟩
  have e : 1 :: 2 :: (s ++ [last s + a]) = (1 :: 2 :: s) ++ [last s + a] := by simp
  rw [e]
  simp only [List.length_append,List.length_singleton] at l
  have len : (1 :: 2 :: s).length = 1+w.length := by simp [h.len];omega
  have p : i < (1 :: 2 :: s).length := by omega
  rcases (Nat.le_of_lt_succ l).lt_or_eq with u|rfl
  · simpa only [initial,List.getElem?_append_left u,List.getElem?_append_left p,
      List.getElem?_append_left (show 1+i < (1 :: 2 :: s).length by omega)] using h.sum i u
  · have f : last s = (initial (1 :: 2 :: s)).value w.length := by
      rw [last,tip,len,show 1+w.length-1 = w.length by omega]
    rw [← len,Nat.add_comm (last s),f]
    simp only [initial,List.getElem?_append_left p,List.getElem?_append_right le_rfl,
      Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]

theorem exists_code (g : Sequence.Legal w) (ne : w ≠ []) : ∃ s, Tracks w s := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a ih =>
    by_cases z : w = []
    · subst w
      have one : a = 1 := Option.some.inj (g.2.resolve_left ne)
      subst a
      exact ⟨[],rfl,fun i l => by change i < 1 at l;rw [show i = 0 by omega];rfl⟩
    have p : Sequence.Legal w := by
      refine ⟨fun x m => g.1 x (List.mem_append_left _ m),.inr ?_⟩
      cases w with
      | nil => contradiction
      | cons b u => exact g.2.resolve_left ne
    obtain ⟨s,h⟩ := ih p z
    exact ⟨_,h.push a⟩

noncomputable def code (x : Term) : Word :=
  if ne : x.val = [] then [] else (exists_code (One.legal x.property) ne).choose

theorem tracks (ne : x.val ≠ []) : Tracks x.val (code x) := by
  rw [code,dite_eq_right ne]
  exact (exists_code (One.legal x.property) ne).choose_spec

theorem Tracks.eq (h : Tracks x.val s) : code x = s :=
  (tracks (List.length_pos_iff.mp (by rw [h.len];omega))).unique h

theorem unit (ne : x.val ≠ []) : code (successor x) = code x ++ [last (code x)+1] :=
  Tracks.eq (x := successor x) ((tracks ne).push 1)

theorem live (h : WordLt x y) : y.val ≠ [] := by
  intro e
  change x.val < y.val at h
  rw [e] at h
  generalize x.val = u at h
  cases h

theorem step (e : program.Step y x) (ne : y.val ≠ []) :
    Suffix.machine.Step (code y) (code x) := by
  obtain ⟨s,f,h⟩ := (tracks (live (sound e))).step (One.legal x.property) e ne
  rwa [h.eq]

theorem path (l : WordLt y x) (ne : y.val ≠ []) :
    Suffix.machine.Steps (code y) (code x) := by
  rw [← paths] at l
  induction l with
  | single e => exact .single (step e ne)
  | tail r e ih => exact ih.tail (step e (live (path_lt r)))

theorem accessible (a : Acc Suffix.machine.Step (code x)) (l : y.val ≤ x.val) :
    Acc Suffix.machine.Step (code y) := by
  rcases l.lt_or_eq with lt|eq
  · by_cases ne : y.val = []
    · rw [code,dite_eq_left ne]
      constructor
      rintro v ⟨d,⟨h,_⟩|⟨big,_⟩⟩
      · simp at h
      · exact (by decide : ¬3 < tip []) big |>.elim
    have r := path (x := x) (y := y) lt ne
    suffices ∀ {u v}, Suffix.machine.Steps u v → Acc Suffix.machine.Step v →
        Acc Suffix.machine.Step u from this r a
    intro u v p
    induction p with
    | single e => exact fun b => b.inv e
    | tail _ e ih => exact fun b => ih (b.inv e)
  · rwa [show y = x from Subtype.ext eq]

theorem active_iff (ne : x.val ≠ []) (big : 1 < tip x.val) :
    Acc Suffix.machine.Step (code x) ↔
      ∀ y, program.Step y x → Acc Suffix.machine.Step (code y) := by
  constructor
  · intro a y e
    exact accessible a (le_of_lt (sound e))
  · intro all
    have h := tracks ne
    rw [tip,h.len,Nat.add_sub_cancel] at big
    constructor
    rintro t ⟨d,f⟩
    obtain ⟨y,e,_⟩ := total x ne d
    obtain ⟨v,g,k⟩ := h.active (One.legal x.property) big e.2
    have hi := h.high (One.legal x.property) big
    have uniq (u : Word) (r : Suffix.machine.exec (code x) d u) :
        instruction (1 :: 2 :: code x) d = some (1 :: 2 :: u) := by
      rcases r with ⟨z,_⟩|⟨_,z⟩
      · rw [z,tip_end] at hi;omega
      · exact z
    have id : t = v := (List.cons.inj (List.cons.inj (Option.some.inj
      ((uniq t f).symm.trans (uniq v g)))).2).2
    rw [id,← k.eq]
    exact all y ⟨d,e⟩

theorem copies (p : Word) (a : ℕ) (d : ℕ) (pos : 2 < a) :
    Suffix.machine.exec (p ++ [a,a+1]) d (p ++ Prime.copies [a] d) := by
  refine .inr ⟨?_,?_⟩
  · rw [show p ++ [a,a+1] = (p ++ [a]) ++ [a+1] by simp,tip_end];omega
  · simpa only [List.append_assoc,List.nil_append,List.cons_append] using
      plain_output (a := a) (t := []) (by omega) (by simp) (1 :: 2 :: p) d

theorem repeat_iff (p : Word) (pos : 2 < a) :
    Acc Suffix.machine.Step (p ++ [a,a+1]) ↔
      ∀ d, Acc Suffix.machine.Step (p ++ Prime.copies [a] d) := by
  refine ⟨fun h d => h.inv ⟨d,copies p a d pos⟩,fun h => ?_⟩
  constructor
  rintro t ⟨d,⟨eq,_⟩|⟨_,eq⟩⟩
  · have v := congrArg tip eq
    rw [show p ++ [a,a+1] = (p ++ [a]) ++ [a+1] by simp,tip_end,tip_end] at v
    omega
  · rcases copies p a d pos with ⟨z,_⟩|⟨_,z⟩
    · have v := congrArg tip z
      rw [show p ++ [a,a+1] = (p ++ [a]) ++ [a+1] by simp,tip_end,tip_end] at v
      omega
    have id := (List.cons.inj (List.cons.inj (Option.some.inj (eq.symm.trans z))).2).2
    rw [id]
    exact h _

theorem code_nil (e : x.val = []) : code x = [] := by rw [code,dite_eq_left e]

theorem empty : Acc Suffix.machine.Step [] := by
  constructor
  rintro t ⟨d,⟨e,_⟩|⟨big,_⟩⟩
  · simp at e
  · exact (by decide : ¬3 < tip []) big |>.elim

theorem code_tail (x : Term) : Tail (code x) := by
  by_cases ne : x.val = []
  · simp [code_nil ne,Tail]
  exact (tracks ne).tail (One.legal x.property)

theorem unit_copies (eq : code x = s ++ [a]) :
    Acc Suffix.machine.Step (code (successor x)) ↔
      ∀ d, Acc Suffix.machine.Step (s ++ Prime.copies [a] d) := by
  have ne : x.val ≠ [] := by intro z;rw [code_nil z] at eq;simp at eq
  have pos := code_tail x a (by rw [eq];simp)
  rw [unit ne,eq,last_append,List.append_assoc]
  exact repeat_iff s pos

theorem unit_empty (e : code x = []) : Acc Suffix.machine.Step (code (successor x)) := by
  by_cases ne : x.val = []
  · have t : Tracks (successor x).val [] := by
      change Tracks (x.val ++ [1]) []
      rw [ne]
      exact ⟨rfl,fun i l => by change i < 1 at l;rw [show i = 0 by omega];rfl⟩
    rw [t.eq];exact empty
  rw [unit ne,e]
  change Acc Suffix.machine.Step [3]
  constructor
  rintro t ⟨d,⟨h,_⟩|⟨big,_⟩⟩
  · have eq : t = [] := List.append_cancel_right (show t ++ [3] = [] ++ [3] from h.symm)
    rw [eq];exact empty
  · exact (by decide : ¬3 < tip [3]) big |>.elim

end Googology.Y.One.SumRow
