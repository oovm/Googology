import GoogologyProofs.Y.One.BatchWeight

noncomputable section
namespace Googology.Y.One.Batch
open Graft Prime Triangle Ordinal Double

theorem limit {v : List ℕ} {n : ℕ} (len : v.length = n+1)
    (big : 2 < (initial v).value n) (f : ℕ → List ℕ) (r : ℕ → Ordinal.{0})
    (run : ∀ w, Sequence.Legal (w ++ v) → ∀ d, instruction (w ++ v) d = some (w ++ f d))
    (ih : ∀ d, Factor (f d) (weight (r d))) : Factor v (weight (⨆ d, r d)) := by
  intro p z a e
  have sz : (word z).length = (word p).length+n+1 := by rw [e,List.length_append,len,Nat.add_assoc]
  have high : 2 < (initial (word z)).value ((word p).length+n) := by
    rw [e]
    simpa [initial,List.getElem?_append_right] using big
  rw [sup_weight,Ordinal.mul_iSup]
  apply evaluate sz high
  intro d
  have hw : Sequence.Legal (word p ++ v) := e ▸ legal z.val.property
  have b : raw.exec (word z) d (word p ++ f d) := ⟨z.property.1,by rw [e];exact run _ hw d⟩
  let y : State := ⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property sz high b⟩
  exact ⟨y,b,ih d a (z := y) rfl⟩

theorem rooted_word (s : BM4.Tape) : Rooted (tile (Zero.word s)) 2 := by
  apply rooted
  intro i l
  simp only [initial,List.getElem?_eq_getElem l,Zero.word_get,Option.getD_some]
  exact Zero.positive _ _ _

theorem flat (x : BM4.Rows 1) :
    Factor (tile (Zero.word x.val.val)) (weight (BM4.rank x.val)) := by
  obtain ⟨x,l⟩ := x
  change Factor (tile (Zero.word x.val)) (weight (BM4.rank x))
  induction x using BM4.terminates.induction with
  | h x ih =>
    by_cases ne : x.val = []
    · have zero : BM4.rank x = 0 := by
        rw [BM4.rank,BM4.vm.rank_eq]
        exact le_bot_iff.mp (Ordinal.iSup_le fun t => (t.property.choose_spec.1 ne).elim)
      rw [zero,ne,weight,opow_zero,opow_one]
      exact initial_factor
    let n := x.val.length-1
    have len : x.val.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
    have sub (d) : Factor (tile (Zero.word (BM4.next x d ne).val))
        (weight (BM4.rank (BM4.next x d ne))) := by
      have e : BM4.vm.Step (BM4.next x d ne) x := ⟨d,ne,rfl⟩
      intro p z a q
      exact ih _ e (l.head e) a q
    cases ht : (BM4.cell x.val n).height with
    | zero =>
      rw [unit_tile ne len ht,child_zero ne len ht,weight_next]
      apply Factor.iterate _ (opow_pos _ Double.positive) (rooted_word _) (by decide)
      intro p z a q
      exact sub 0 a q
    | succ r =>
      have h : n < (Zero.word x.val).length := by rw [Zero.word_length];omega
      have last : 1 < (initial (Zero.word x.val)).value n := by
        simp only [initial,List.getElem?_eq_getElem h,Zero.word_get,Option.getD_some]
        rw [Zero.active (BM4.marked x).choose_spec (by omega) (by omega)]
        exact Nat.add_le_add (Zero.positive _ _ _) (Zero.positive _ _ _)
      have size : (tile (Zero.word x.val)).length = 2+n+1 := by simp [tile,len];omega
      have high : 2 < (initial (tile (Zero.word x.val))).value (2+n) := by
        have v := Zero.positive x.val n 0
        rw [Nat.add_comm 2 n]
        simp [initial,tile,List.getElem?_eq_getElem h,Zero.word_get];omega
      rw [child_sup ne len ht]
      apply limit size high (fun d => tile (Zero.word (BM4.next x d ne).val)) _ _ sub
      intro w _ d
      let t : BM4.Rows 1 := ⟨x,l⟩
      have g := (Flat.generated_iff _).mpr ⟨t,rfl⟩
      have eq := twice (v := Zero.word x.val) g ((Zero.word_length _).trans len) last w d
      have q : Flat.instruction (Zero.word x.val) d = Zero.word (BM4.next x d ne).val :=
        Flat.commute t ne d
      rw [q] at eq
      exact eq

end Googology.Y.One.Batch
