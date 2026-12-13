import GoogologyProofs.Y.One.GridReturn

namespace Googology.Y.One.Suffix
open Spine
open Graft (word)
open Prime (State)

variable {s t : Word} {d : ℕ} {p z : State}

/-- Execute only the part after the last 2. At 3, one recursive call
suffices to price every finite repetition of the same block. -/
def machine : VM Word ℕ where
  exec s d t := (s = t ++ [3] ∧ d = 0) ∨
    (3 < tip s ∧ instruction (1 :: 2 :: s) d = some (1 :: 2 :: t))

theorem exposed (a : Tail s) (big : 3 < tip s) (d : ℕ) :
    ∃ v, Tail v ∧ instruction (1 :: 2 :: s) d = some (1 :: 2 :: v) ∧
      ∀ q : State, Standard (word q ++ 2 :: s) →
        instruction (word q ++ 2 :: s) d = some (word q ++ 2 :: v) := by
  have ne : s ≠ [] := by rintro rfl;exact (by decide : ¬3 < tip []) big
  let n := s.length+1
  have len : (1 :: 2 :: s).length = n+1 := rfl
  have l : 1 < n := by have := List.length_pos_iff.mpr ne;omega
  have high : 3 < (initial (1 :: 2 :: s)).value n := by
    cases s using List.reverseRecOn with
    | nil => contradiction
    | append_singleton s b =>
      rw [tip_end] at big
      simpa [initial,n] using big
  have anc := anchored a.legal len
  have hi : 1 < (initial (1 :: 2 :: s)).value n := by omega
  obtain ⟨o,e,_⟩ := resolve_ok d anc hi
  have old := (correct anc hi e).before
  have out : ∃ v, emit n d o = 1 :: 2 :: v := by
    have first : o.value 0 = 1 := old 0 (by omega)
    have second : o.value 1 = 2 := old 1 l
    have eq : ∃ k, n+d*(n-o.root) = k+2 := ⟨n+d*(n-o.root)-2,by omega⟩
    obtain ⟨k,h⟩ := eq
    rw [emit,h,List.range_succ_eq_map,List.map_cons,List.range_succ_eq_map,
      List.map_cons,List.map_cons,first,show Nat.succ 0 = 1 from rfl]
    rw [second];exact ⟨_,rfl⟩
  obtain ⟨v,h⟩ := out
  have ex : instruction (1 :: 2 :: s) d = some (1 :: 2 :: v) := by
    rw [← h]
    simp only [instruction,len,Nat.add_sub_cancel]
    change (if (initial (1 :: 2 :: s)).value n = 1 then _ else
      (resolve (initial (1 :: 2 :: s)) n d).map _) = _
    rw [ite_eq_right (by omega),e];rfl
  refine ⟨v,?_,ex,fun q g => ?_⟩
  · intro y mem
    obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp mem
    have u := a.boundary.output a.legal len l high ex (by omega : 1 < j+2) (by simp;omega)
    change 2 < (initial (1 :: 2 :: v)).value (j+2) at u
    simpa only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem b,Option.getD_some] using u
  · rw [a.transplant len l e g,h];rfl

theorem sync (a : Tail s) (g : Standard (word p ++ 2 :: s)) (e : machine.exec s d t) :
    Tail t ∧ instruction (word p ++ 2 :: s) d = some (word p ++ 2 :: t) := by
  rcases e with ⟨rfl,rfl⟩|⟨big,eq⟩
  · refine ⟨fun y hy => a y (List.mem_append_left _ hy),?_⟩
    rw [One.zero (legal g) (by simp),show word p ++ 2 :: (t ++ [3]) =
      (word p ++ 2 :: t) ++ [3] by simp,List.dropLast_concat]
  obtain ⟨v,b,f,r⟩ := exposed a big d
  have id := Option.some.inj (eq.symm.trans f)
  obtain rfl : t = v := List.cons.inj (List.cons.inj id).2 |>.2
  exact ⟨b,r _ g⟩

def forget : machine.Descent program.Step where
  holds s x := Tail s ∧ ∃ p : State, x.val = word p ++ 2 :: s
  lower := by
    rintro s t x ⟨a,p,eq⟩ ⟨d,e⟩
    have st : Standard (word p ++ 2 :: s) := eq ▸ x.property
    obtain ⟨b,f⟩ := sync a st e
    have u : raw.exec x.val d (word p ++ 2 :: t) := by rw [eq];exact ⟨by simp,f⟩
    exact ⟨⟨_,.next x.property ⟨d,u⟩⟩,⟨d,u⟩,b,p,rfl⟩

theorem accessible (a : Tail s) (eq : word z = word p ++ 2 :: s)
    (b : Acc program.Step z.val) : Acc machine.Step s :=
  forget.accessible b ⟨a,p,eq⟩

noncomputable section
open Triangle Ordinal

def weight (α : Ordinal.{0}) := ω ^ (ω ^ α)

theorem unit : Batch.Factor [2] ω := by
  intro p z a eq
  have u : Indexed (word p) (Prime.index p a) := ⟨p,rfl,a,rfl⟩
  have t := u.two (show Standard (word p ++ [2]) from eq ▸ z.val.property)
  have b := (ready_iff z.val.property).mp (show Ready (word z) by rw [eq];exact t.ready)
  exact ⟨b,(t.power b eq).trans (by rw [opow_add_one,← Prime.power])⟩

theorem rooted (a : Tail s) : Batch.Rooted (2 :: s) 2 := by
  refine ⟨by decide,rfl,fun j lo hi => ?_⟩
  cases j with
  | zero => omega
  | succ j =>
    have b : j < s.length := Nat.lt_of_succ_lt_succ hi
    rw [List.getElem?_cons_succ,List.getElem?_eq_getElem b,Option.getD_some]
    exact a _ (List.getElem_mem b)

theorem iterate (a : Tail s) {α : Ordinal.{0}} (f : Batch.Factor (2 :: s) (weight α)) :
    Batch.Factor (2 :: (s ++ [3])) (weight (Order.succ α)) := by
  have step : weight (Order.succ α) = weight α ^ ω := by
    rw [weight,weight,Order.succ_eq_add_one,opow_add_one,opow_mul]
  rw [step]
  intro p z a' e
  exact f.iterate (opow_pos _ omega0_pos) (rooted a) (by decide) (z := z) a' e

theorem empty_rank (b : Acc machine.Step []) : b.rank = 0 := by
  apply le_bot_iff.mp
  rw [Acc.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨t,d,⟨e,_⟩|⟨g,_⟩⟩
  · simp at e
  · exact (by decide : ¬3 < tip []) g |>.elim

theorem three_rank (b : Acc machine.Step (s ++ [3])) (c : Acc machine.Step s) :
    b.rank = Order.succ c.rank := by
  have e : machine.Step s (s ++ [3]) := ⟨0,.inl ⟨rfl,rfl⟩⟩
  refine le_antisymm ?_ (Order.succ_le_iff.mpr (b.rank_lt_of_rel e))
  rw [Acc.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨t,d,⟨eq,_⟩|⟨big,_⟩⟩
  · obtain rfl := List.append_cancel_right eq
    exact le_rfl
  · rw [tip_end] at big;omega

theorem monotone : Monotone weight := fun _ _ le =>
  opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos le)

theorem sup (f : ℕ → Ordinal.{0}) : weight (⨆ d, f d) = ⨆ d, weight (f d) := by
  have c (g : ℕ → Ordinal.{0}) : ω ^ (⨆ d, g d) = ⨆ d, ω ^ g d :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  unfold weight
  rw [c f,c]

theorem factor (a : Tail s) (b : Acc machine.Step s) :
    Batch.Factor (2 :: s) (weight b.rank) := by
  induction b with
  | intro s prev ih =>
    have b : Acc machine.Step s := .intro s prev
    cases s using List.reverseRecOn with
    | nil =>
      rw [empty_rank,weight,opow_zero,opow_one]
      exact @unit
    | append_singleton s v =>
      have lower := a v (by simp)
      rcases (show v = 3 ∨ 3 < v by omega) with rfl|high
      · have edge : machine.Step s (s ++ [3]) := ⟨0,.inl ⟨rfl,rfl⟩⟩
        have small : Tail s := fun y mem => a y (List.mem_append_left _ mem)
        rw [three_rank b (prev s edge)]
        intro p z ap e
        exact iterate small (ih s edge small) (z := z) ap e
      have gt : 3 < tip (s ++ [v]) := by rwa [tip_end]
      choose t good ex applyTo using exposed a gt
      have edge (d) : machine.Step (t d) (s ++ [v]) := ⟨d,.inr ⟨gt,ex d⟩⟩
      let f := fun d => (prev (t d) (edge d)).rank
      intro p z ap e
      let n := (word p ++ 2 :: s).length
      have form : word z = (word p ++ 2 :: s) ++ [v] := by simpa using e
      have len : (word z).length = n+1 := by rw [form,List.length_append];rfl
      have big : 2 < (initial (word z)).value n := by simp [form,initial,n,lower]
      have st : Standard (word p ++ 2 :: (s ++ [v])) := e ▸ z.val.property
      have run (d) : raw.exec (word z) d (word p ++ 2 :: t d) :=
        ⟨z.property.1,by rw [e];exact applyTo d p st⟩
      let y (d) : State := ⟨⟨_,.next z.val.property ⟨d,run d⟩⟩,(good d).single p.property⟩
      have eval (d) : ∃ c : Acc program.Step (y d).val, before c = before ap * weight (f d) :=
        ih (t d) (edge d) (good d) (z := y d) ap rfl
      have rising (d) : f d < f (d+1) := by
        have lt := Prime.branching (x := z) (u := (y d).val) (v := (y (d+1)).val)
          len big (run d) (run (d+1))
        have h := Offset.rank_lt (eval d).choose (eval (d+1)).choose lt
        rw [(eval d).choose_spec,(eval (d+1)).choose_spec] at h
        by_contra! le
        exact h.not_ge (mul_le_mul_right (monotone le) _)
      have eq : b.rank = ⨆ d, f d := by
        apply le_antisymm
        · rw [Acc.rank_eq]
          apply Ordinal.iSup_le
          rintro ⟨u,d,⟨id,_⟩|⟨_,id⟩⟩
          · simp at id;omega
          have same := Option.some.inj (id.symm.trans (ex d))
          obtain rfl : u = t d := (List.cons.inj (List.cons.inj same).2).2
          exact (Order.succ_le_iff.mpr (rising d)).trans (Ordinal.le_iSup f (d+1))
        · exact Ordinal.iSup_le fun d => (b.rank_lt_of_rel (edge d)).le
      rw [eq,sup,Ordinal.mul_iSup]
      exact Double.evaluate len big _ (fun d => ⟨y d,run d,eval d⟩)

theorem split (a : Tail s) (eq : word z = word p ++ 2 :: s) :
    Acc program.Step z.val ↔ Acc program.Step p.val ∧ Acc machine.Step s := by
  constructor
  · intro b
    have l : word p < word z := by
      rw [eq]
      have step : word p ++ [] < word p ++ 2 :: s := by
        apply List.Lex.append_left
        exact .nil
      simpa using step
    exact ⟨accessible_of_path (by rw [paths];exact l) b,accessible a eq b⟩
  · rintro ⟨ap,b⟩
    exact (factor a b (z := z) ap eq).choose

theorem index (a : Tail s) (eq : word z = word p ++ 2 :: s)
    (ap : Acc program.Step p.val) (b : Acc machine.Step s) (az : Acc program.Step z.val) :
    Prime.index z az = Prime.index p ap + ω ^ b.rank := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ Prime.index z az = ω ^ (Prime.index p ap + ω ^ b.rank)
  rw [opow_add,← Prime.power,← Prime.power]
  exact (factor a b (z := z) ap eq).choose_spec

end
end Googology.Y.One.Suffix
