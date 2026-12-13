import GoogologyProofs.Y.One.ReturnTags

namespace Googology.Y.One.Address
open Spine
variable {s t : Word} {L : Type} {lt : L → L → Prop} {v : L}

private theorem lower (D : Suffix.machine.Descent lt) (path : Suffix.machine.Steps t s)
    (a : Acc lt v) (h : D.holds s v) :
    ∃ u, ∃ b : Acc lt u, b.rank < a.rank ∧ D.holds t u := by
  induction path generalizing v with
  | single step =>
    obtain ⟨u,e,r⟩ := D.lower h step
    exact ⟨u,a.inv e,a.rank_lt_of_rel e,r⟩
  | tail _ step ih =>
    obtain ⟨u,e,r⟩ := D.lower h step
    obtain ⟨z,b,l,g⟩ := ih (a.inv e) r
    exact ⟨z,b,l.trans (a.rank_lt_of_rel e),g⟩

/-- Even a relational certificate must distinguish some pair with
identical arguments and control tag. Otherwise its own witnesses can
be strictly lowered forever by replaying the same path. -/
theorem distinguish {T : Type} [Fintype T] (tag : Word → T)
    (D : Suffix.machine.Descent lt) (a : Acc lt v) (start : D.holds [5,5] v) :
    ∃ s t, Suffix.machine.Steps s [5,5] ∧ Suffix.machine.Steps t s ∧
      args s = args t ∧ tag s = tag t ∧ ∃ u, D.holds t u ∧ ¬ D.holds s u := by
  obtain ⟨s,t,reach,path,sameArgs,sameTag⟩ := collision tag
  obtain ⟨u,b,_,first⟩ := lower D reach a start
  refine ⟨s,t,reach,path,sameArgs,sameTag,?_⟩
  suffices ∀ r : O, ∀ w, ∀ c : Acc lt w, c.rank = r → D.holds s w →
      ∃ z, D.holds t z ∧ ¬D.holds s z from this _ u b rfl first
  intro r
  induction r using (wellFounded_lt (α := O)).induction with
  | h r ih =>
    rintro w c rfl g
    obtain ⟨z,f,l,e⟩ := lower D path c g
    by_cases y : D.holds s z
    · exact ih _ l z f rfl y
    · exact ⟨z,e,y⟩

/-- The address row stores no absolute values. -/
def links (s : Word) := (List.range (s.length+1)).map fun i =>
  (initial (1 :: 2 :: s)).parent (1+i)

/-- Arguments together with the bottom parent addresses determine
the physical suffix. All higher links are computed by the original VM. -/
theorem reconstruct (hs : Tail s) (sameArgs : args s = args t)
    (sameLinks : links s = links t) : s = t := by
  let x := 1 :: 2 :: s
  let y := 1 :: 2 :: t
  have len : s.length = t.length := by
    simpa [links] using congrArg List.length sameLinks
  have go (k) (bound : k < s.length+2) : (initial x).value k = (initial y).value k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl|pos
      · rfl
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le pos
      have u : i < s.length+1 := by omega
      have v : i < t.length+1 := by omega
      have par : (initial x).parent (1+i) = (initial y).parent (1+i) := by
        have eq := congrArg (fun w => w[i]?) sameLinks
        simpa only [links,List.getElem?_map,List.getElem?_range u,List.getElem?_range v,
          Option.map_some,Option.some.injEq] using eq
      have dif : (initial x).next.value (1+i) = (initial y).next.value (1+i) := by
        have eq := congrArg (fun w => w[i]?) sameArgs
        simpa only [args,Pitch.decode,List.length_cons,Nat.add_sub_cancel,List.getElem?_map,
          List.getElem?_range u,List.getElem?_range v,Option.map_some,Option.some.injEq] using eq
      have big : 1 < (initial x).value (1+i) := by
        cases i with
        | zero => exact (by decide : 1 < 2)
        | succ i =>
          have hi : i < s.length := by omega
          rw [show 1+(i+1) = i+2 by omega]
          simpa only [x,initial,List.getElem?_cons_succ,List.getElem?_eq_getElem hi,
            Option.getD_some] using (lt_trans (by decide : 1 < 2) (hs _ (List.getElem_mem hi)))
      have live := (anchored hs.legal (n := s.length+1) rfl).active (by omega : 1+i ≤ s.length+1) big
      let p := ((initial x).col (1+i)).parent 0
      have e : (initial x).parent (1+i) = some p := (initial x).edge _ 0 live
      have f := par.symm.trans e
      obtain ⟨back,_,lx⟩ := Layer.hit e
      have ly := (Layer.hit f).2.2
      have prior := ih p back (by omega)
      simp only [Layer.next,e,f] at dif
      exact (Nat.sub_add_cancel lx.le).symm.trans
        ((congrArg₂ Nat.add dif prior).trans (Nat.sub_add_cancel ly.le))
  apply List.ext_getElem len
  intro i hi hj
  simpa only [x,y,initial,List.getElem?_cons_succ,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using go (i+2) (by omega)

end Googology.Y.One.Address
