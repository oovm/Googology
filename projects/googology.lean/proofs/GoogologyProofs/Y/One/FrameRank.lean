import GoogologyProofs.Y.One.FrameCall

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal

variable {n d : ℕ} {p s t u : Word}

theorem stop (n : ℕ) : ∃ a : Acc (vm n).Step [], a.rank = 0 := by
  have dead (y) : ¬(vm n).Step y [] := by
    rintro ⟨_,⟨e,_⟩|⟨g,_⟩⟩
    · simp at e
    · simp [tip,initial] at g
  refine ⟨.intro _ fun y e => (dead y e).elim,le_bot_iff.mp ?_⟩
  rw [Acc.rank_eq]
  exact Ordinal.iSup_le fun y => (dead y.val y.property).elim

theorem returned (a : Acc (vm n).Step p) :
    ∃ b : Acc (vm n).Step (p ++ [n+2]), b.rank = Order.succ a.rank := by
  have e : (vm n).Step p (p ++ [n+2]) := ⟨0,.inl ⟨rfl,rfl⟩⟩
  have only {y} (g : (vm n).Step y (p ++ [n+2])) : p = y := by
    obtain ⟨_,⟨id,_⟩|⟨big,_⟩⟩ := g
    · exact List.append_cancel_right id
    · rw [tip_end] at big;omega
  have b : Acc (vm n).Step (p ++ [n+2]) := .intro _ fun _ g => only g ▸ a
  refine ⟨b,le_antisymm ?_ (Order.succ_le_iff.mpr (b.rank_lt_of_rel e))⟩
  rw [Acc.rank_eq b]
  apply Ordinal.iSup_le
  rintro ⟨y,g⟩
  obtain rfl := only g
  exact le_rfl

theorem growing (h : Above n s) (big : n+2 < tip s)
    (e : (vm n).exec s d t) (f : (vm n).exec s (d+1) u) (hu : Above n u) :
    (vm n).Steps t u := by
  rcases e with ⟨rfl,_⟩|⟨_,e⟩
  · rw [tip_end] at big;omega
  rcases f with ⟨_,z⟩|⟨_,f⟩
  · omega
  obtain ⟨v,eq⟩ := branches (Nat.le_succ d) e f
  rw [List.append_assoc] at eq
  obtain rfl := List.append_cancel_left eq
  have ne : v ≠ [] := by
    let w := pad n ++ s
    let m := initial w
    let i := w.length-1
    have last : 1 < m.value i := by
      change 1 < tip (pad n ++ s)
      cases s using List.reverseRecOn with
      | nil => simp [tip,initial] at big
      | append_singleton s x =>
        rw [tip_end] at big
        rw [← List.append_assoc,tip_end];omega
    have len : w.length = i+1 := by
      have := List.length_pos_iff.mpr (live (w := w) last)
      unfold i;omega
    have anc : Anchored m i := anchored h.legal len
    obtain ⟨o,r,l⟩ := resolve_ok d anc last
    obtain ⟨b,q,_⟩ := resolve_ok (d+1) anc last
    have root := (resolve_agree (Nat.le_succ d) r q).1
    have size {y : Word} {k} {z : Output} (run : instruction w k = some y)
        (g : resolve m i k = some z) : y.length = i+k*(i-z.root) := by
      simp only [instruction,len,Nat.add_sub_cancel] at run
      change (if m.value i = 1 then _ else (resolve m i k).map _) = _ at run
      rw [ite_eq_right (by omega),g,Option.map_some] at run
      rw [← Option.some.inj run];simp [emit]
    have a := size e r
    have c := size f q
    rintro rfl
    rw [List.append_nil,← root,Nat.succ_mul] at c
    omega
  rw [← List.dropLast_append_getLast ne,← List.append_assoc] at hu ⊢
  exact Relation.TransGen.tail' (trim (fun _ m => hu _ (List.mem_append_left _ m))) (discard hu)

theorem rank_lt (a : Acc (vm n).Step s) (b : Acc (vm n).Step t) (p : (vm n).Steps s t) :
    a.rank < b.rank := by
  induction p with
  | single e => exact b.rank_lt_of_rel e
  | tail _ e ih => exact (ih (b.inv e)).trans (b.rank_lt_of_rel e)

theorem evaluate (big : n+2 < tip s) (y : ℕ → Word)
    (edge : ∀ d, (vm n).exec s d (y d))
    (child : ∀ d, Acc (vm n).Step (y d))
    (inc : ∀ d, (child d).rank < (child (d+1)).rank) :
    ∃ b : Acc (vm n).Step s, b.rank = ⨆ d, (child d).rank := by
  have b : Acc (vm n).Step s := by
    constructor
    rintro z ⟨d,e⟩
    rw [unique big e (edge d)]
    exact child d
  refine ⟨b,le_antisymm ?_ (Ordinal.iSup_le fun d => (b.rank_lt_of_rel ⟨d,edge d⟩).le)⟩
  rw [Acc.rank_eq b]
  apply Ordinal.iSup_le
  rintro ⟨z,d,e⟩
  obtain rfl := unique big e (edge d)
  exact (Order.succ_le_iff.mpr (inc d)).trans (Ordinal.le_iSup (fun i => (child i).rank) (d+1))

end Googology.Y.One.Level
end
