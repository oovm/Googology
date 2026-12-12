import GoogologyProofs.Y.One.GraftStep

namespace Googology.Y.One.Graft
open Prime

variable {x y p u v : State} {n : ℕ}

theorem chopped (len : (word x).length = n+1) (pos : 0 < n) :
    ∃ u : State, machine.Step u x ∧ word u = (word x).dropLast :=
  ⟨⟨⟨_,prefix_standard x.val.property (List.dropLast_prefix _)⟩,single_drop x.property len pos⟩,
    drop_step x.val x.property.1,rfl⟩

theorem big_step (len : (word x).length = n+1) (h : 2 < (initial (word x)).value n) (d) :
    ∃ u : State, program.exec x.val d u.val := by
  obtain ⟨t,r,_⟩ := total x.val x.property.1 d
  exact ⟨⟨t,large (legal x.val.property) x.property len h r⟩,r⟩

theorem transport (l : word x < [1,3]) (e : word y = attach p (word x))
    (len : (word x).length = n+1) (pos : 0 < n) (s : machine.Step u x) :
    ∃ v : State, machine.Step v y ∧ word v = attach p (word u) := by
  have sz : (word y).length = gap p+n+1 := by rw [length e,len,Nat.add_assoc]
  have last := val e n
  rw [positive _ pos] at last
  have h : 1 < (initial (word x)).value n := x.property.2 _ pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
  by_cases b : (initial (word x)).value n = 2
  · obtain ⟨v,a,f⟩ := chopped sz (by omega)
    exact ⟨v,a,by rw [f,drop e len pos,end_two s len pos b]⟩
  obtain ⟨d,r⟩ := s
  obtain ⟨v,t⟩ := big_step sz (by omega) d
  refine ⟨v,⟨d,t⟩,?_⟩
  have g : instruction (word x) d = some (word u) := r.2
  have f : instruction (word y) d = some (word v) := t.2
  rw [commute l e len (by omega),g] at f
  exact (Option.some.inj f).symm

theorem recover (l : word x < [1,3]) (e : word y = attach p (word x))
    (len : (word x).length = n+1) (pos : 0 < n) (s : machine.Step v y) :
    ∃ u : State, machine.Step u x ∧ word v = attach p (word u) := by
  have sz : (word y).length = gap p+n+1 := by rw [length e,len,Nat.add_assoc]
  have last := val e n
  rw [positive _ pos] at last
  have h : 1 < (initial (word x)).value n := x.property.2 _ pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
  by_cases b : (initial (word x)).value n = 2
  · obtain ⟨u,a,f⟩ := chopped len pos
    exact ⟨u,a,by rw [f,end_two s sz (by omega) (last.trans b),drop e len pos]⟩
  obtain ⟨d,t⟩ := s
  obtain ⟨u,r⟩ := big_step len (by omega) d
  refine ⟨u,⟨d,r⟩,?_⟩
  have g : instruction (word x) d = some (word u) := r.2
  have f : instruction (word y) d = some (word v) := t.2
  rw [commute l e len (by omega),g] at f
  exact (Option.some.inj f).symm

end Googology.Y.One.Graft
