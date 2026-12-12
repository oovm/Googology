import GoogologyProofs.Y.One.Shelf

namespace Googology.Y.One.Triangle

def Block (w : Term) (x : Term) : Prop :=
  (raise w).val ≤ x.val ∧ WordLt x (raise (successor w))

theorem succ_le {x y : Term} (lt : WordLt x y) : (successor x).val ≤ y.val := by
  by_contra! l
  obtain ⟨z,edge,e⟩ := covers (a := y) (b := successor x) l
  have eq := (successor_step x z).mp edge
  subst z
  exact e.elim (fun a => lt.ne (congrArg Subtype.val a.symm)) (fun h => lt_asymm lt h)

theorem monotone {x y : Term} (h : x.val ≤ y.val) : (raise x).val ≤ (raise y).val := by
  rcases h.lt_or_eq with lt | e
  · exact le_of_lt (strict lt)
  · rw [show x = y from Subtype.ext e]

theorem separated {u v x y : Term} (a : Block u x) (b : Block v y) (l : WordLt u v) :
    WordLt x y :=
  lt_of_lt_of_le a.2 ((monotone (succ_le l)).trans b.1)

theorem unique {u v x : Term} (a : Block u x) (b : Block v x) : u = v := by
  rcases lt_trichotomy u.val v.val with l | e | g
  · exact (lt_irrefl _ (separated a b l)).elim
  · exact Subtype.ext e
  · exact (lt_irrefl _ (separated b a g)).elim

theorem predecessor {x : Term} (h : UnitEnd x) : ∃ w, x = successor w := by
  have p : Standard x.val.dropLast := prefix_standard x.property (List.dropLast_prefix _)
  refine ⟨⟨_,p⟩,Subtype.ext ?_⟩
  change x.val = x.val.dropLast ++ [1]
  obtain ⟨ne,e⟩ := h
  have l := List.length_pos_iff.mpr ne
  change x.val[x.val.length-1]?.getD 1 = 1 at e
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
  conv => rhs;arg 2;rw [← e]
  simpa only [List.getLast_eq_getElem] using (List.dropLast_append_getLast ne).symm

theorem plateau_step {w : Term} (live : w.val ≠ []) (d : ℕ) :
    raw.exec (raise (successor w)).val d (plateau w.val d) :=
  ⟨by simp [raise,successor,← List.length_pos_iff],unit_instruction w.property live d⟩

def point (w : Term) (live : w.val ≠ []) (d : ℕ) : Term :=
  ⟨_,.next (raise (successor w)).property ⟨d,plateau_step live d⟩⟩

theorem in_block {w : Term} (live : w.val ≠ []) (d : ℕ) : Block w (point w live d) :=
  ⟨(below_iff (x := raise w) (y := point w live d)).mpr
    (reach_prefix (One.legal (point w live d).property) (plateau_prefix w.val d)),
    sound ⟨d,plateau_step live d⟩⟩

theorem point_lt {w : Term} (live : w.val ≠ []) :
    StrictMono (fun d => (point w live d).val) := by
  intro i j lt
  have p := branches lt.le (plateau_step live i).2 (plateau_step live j).2
  have le := (below_iff (x := point w live i) (y := point w live j)).mpr
    (reach_prefix (One.legal (point w live j).property) p)
  apply lt_of_le_of_ne le
  intro e
  change plateau w.val i = plateau w.val j at e
  have h := congrArg List.length e
  simp only [plateau_length] at h
  omega

theorem block_cofinal {w x : Term} (live : w.val ≠ []) (b : Block w x) :
    ∃ d, WordLt x (point w live d) := by
  obtain ⟨z,⟨d,_,e⟩,l⟩ := covers b.2
  have eq : z = point w live d :=
    Subtype.ext (Option.some.inj (e.symm.trans (plateau_step live d).2))
  have le : x.val ≤ z.val := l.elim (fun h => by rw [h]) (fun h => le_of_lt h)
  rw [eq] at le
  exact ⟨d+1,lt_of_le_of_lt le (point_lt live (Nat.lt_succ_self d))⟩

end Googology.Y.One.Triangle
