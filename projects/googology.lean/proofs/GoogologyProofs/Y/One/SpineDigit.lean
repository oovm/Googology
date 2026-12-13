import GoogologyProofs.Y.One.Spine

namespace Googology.Y.One.Spine

def digit (w : Word) (n : ℕ) := (read w (n+1))[w.length-1+n]?.getD 0

variable {w : Word} {m n b : ℕ} (g : Standard w) (h : Active w)

theorem prefix_le {x y : Word} (p : x <+: y) : x ≤ y := by
  obtain ⟨z,rfl⟩ := p
  induction x with
  | nil => cases z with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt List.Lex.nil
  | cons a x ih =>
    exact ih.eq_or_lt.elim (fun e => le_of_eq (congrArg (List.cons a) e))
      (fun l => le_of_lt (List.Lex.cons l))

theorem at_digit {p : Word} {a b : ℕ} {x y : Word} (l : a < b) :
    p ++ a :: x < p ++ b :: y := by
  induction p with
  | nil => exact List.Lex.rel l
  | cons _ _ ih => exact List.Lex.cons ih

include g h

theorem next (n : ℕ) : read w (n+1) = read w n ++ [digit w n] := by
  have l := length g h n
  have k := length g h (n+1)
  obtain ⟨v,e⟩ := nested g h (Nat.le_succ n)
  rw [← e,List.length_append] at k
  have len : v.length = 1 := by omega
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
  simp [digit,← e,← l]

theorem positive (n : ℕ) : 0 < digit w n := by
  have u := standard g h (n+1)
  rw [next g h] at u
  exact (legal u).1 _ (by simp)

theorem rise : StrictMono (read w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next g h]
  induction read w n with
  | nil => exact List.Lex.nil
  | cons _ _ ih => exact List.Lex.cons ih

theorem cofinal {x : Term} (l : x.val < w) : ∃ i, x.val < read w i := by
  obtain ⟨y,⟨d,e⟩,f⟩ := covers (a := x) (b := ⟨w,g⟩) l
  have u : x.val ≤ y.val := f.elim (fun id => by rw [id]) (fun p => le_of_lt p)
  let k := y.val.length - (w.length - 1)
  have t : read w k = y.val := original g h e.2
  exact ⟨k+1,lt_of_le_of_lt (u.trans_eq t.symm) (rise g h (Nat.lt_succ_self k))⟩

theorem below_source (n : ℕ) (l : 0 < n) (z : Word) : read w n ++ z < w := by
  obtain ⟨v,e⟩ := nested g h (show 1 ≤ n from l)
  obtain ⟨p,k,t⟩ : ∃ p : Word, ∃ k : ℕ, w = p ++ [k+2] := by
    have u := live h
    let a := w.getLast u
    have high : 1 < a := by
      unfold Active initial at h
      simpa [a,List.getLast_eq_getElem,List.getElem?_eq_getElem
        (Nat.sub_lt (List.length_pos_iff.mpr u) (Nat.zero_lt_one))] using h
    refine ⟨w.dropLast,a-2,?_⟩
    rw [Nat.sub_add_cancel high]
    exact (List.dropLast_append_getLast u).symm
  subst w
  rw [← e,one g (Nat.succ_pos k),List.append_assoc,List.append_assoc]
  exact at_digit (Nat.lt_succ_self _)

theorem contains {b : ℕ} (p : 0 < b) (l : b ≤ digit w n) :
    Standard (read w n ++ [b]) := by
  have u := standard g h (n+1)
  rw [next g h] at u
  exact Fan.lower_to u p l

theorem maximal (l : 0 < n) (u : Standard (read w n ++ [b])) : b ≤ digit w n := by
  obtain ⟨i,k⟩ := cofinal g h (x := ⟨_,u⟩) (below_source g h n l _)
  by_contra! t
  rcases le_total i n with bnd | bnd
  · exact k.not_ge ((rise g h |>.monotone bnd).trans (prefix_le ⟨[b],rfl⟩))
  · rcases bnd.eq_or_lt with eq|lt
    · subst i;exact k.not_ge (prefix_le ⟨[b],rfl⟩)
    obtain ⟨v,e⟩ := nested g h (Nat.succ_le_of_lt lt)
    rw [← e,next g h,List.append_assoc] at k
    exact k.not_ge (le_of_lt (at_digit t))

theorem extension_iff (l : 0 < n) :
    Standard (read w n ++ [b]) ↔ 0 < b ∧ b ≤ digit w n :=
  ⟨fun z => ⟨(legal z).1 _ (by simp),maximal g h l z⟩,fun z => contains g h z.1 z.2⟩

end Googology.Y.One.Spine
