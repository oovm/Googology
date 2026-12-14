import GoogologyProofs.Z.Challenge

namespace Googology.Z.Table
open Z2 Formula Extend Induct

/-- If the prefix is incomplete, every strict predecessor not winning
    in that prefix can only decrease the numerical tie breaker. -/
def Short (p : Formula) (k x : Nat) :=
  ∀ y, Before p y x → ¬Beats p (Nat.pair k x) y →
    (∀ z, Beats p (Nat.pair k y) z → Beats p (Nat.pair k x) z) ∧ y < x

theorem complete {p k x} (h : ¬Short p k x) : ∀ i < k, Has p x i := by
  intro i l
  by_contra missing
  apply h
  intro y b w
  have t : (∀ j, equal p y x j) ∧ y < x := by
    rcases b with ⟨j,m,r⟩|e
    · have e : k ≤ j := le_of_not_gt (fun g => w (by
        simp only [Beats,Nat.unpair_pair]; exact ⟨j,g,m,r⟩))
      exact (missing ((m i (by omega)).1.mp ⟨r.1.1,by have := r.1.2; omega⟩)).elim
    · exact e
  refine ⟨?_,t.2⟩
  simp only [Beats,Nat.unpair_pair]
  rintro z ⟨j,e,m,r⟩
  exact ⟨j,e,fun j a => (m j a).trans (t.1 j),r.right (t.1 j)⟩

theorem agree_of_neither {p k j x y} (l : k ≤ j)
    (a : ¬Beats p (Nat.pair k x) y) (b : ¬Beats p (Nat.pair j y) x) :
    Match p x y k := by
  let X := fun z => z = x ∨ z = y
  simp only [Beats,Nat.unpair_pair] at a b
  have u : Best p X k x := by
    refine ⟨.inl rfl,?_⟩
    rintro _ (rfl|rfl) i h m r
    · exact irrefl _ _ (.inl ⟨i,m,r⟩)
    · exact a ⟨i,h,m,r⟩
  have v : Best p X k y := by
    refine ⟨.inr rfl,?_⟩
    rintro _ (rfl|rfl) i h m r
    · exact b ⟨i,h.trans_le l,m,r⟩
    · exact irrefl _ _ (.inl ⟨i,m,r⟩)
  exact u.agree v

namespace Chart
variable {p : Formula} (C : Chart p)

def shortF (k x : Term) :=
  all (imp (pair C.raw (v 0) x.shift)
    (imp (neg (wins C.u k.shift (v 0) x.shift))
      (both (inheritF C.u k.shift (v 0) x.shift) (lt (v 0) x.shift))))

def reply (k x j y : Term) :=
  both (neg (wins C.u k y x)) (both (neg (wins C.u j x y)) (neg (C.shortF j y)))

def game : Nat → Term → Term → Formula
  | 0,_,_ => neg bot
  | r+1,k,x =>
    let j := Term.succ (Term.add k.shift.shift (v 1))
    all (someN (both (C.reply k.shift.shift x.shift.shift j (v 0)) (game r j (v 0))))

theorem short_sub (k x : Term) (σ : Nat → Term) :
    (C.shortF k x).sub σ = C.shortF (k.sub σ) (x.sub σ) := by
  simp only [shortF,wins,neg,both,sub,pair_sub C.h,read_sub C.a,inherit_sub C.a,Term.shift_sub]
  rfl

theorem reply_sub (k x j y : Term) (σ : Nat → Term) :
    (C.reply k x j y).sub σ = C.reply (k.sub σ) (x.sub σ) (j.sub σ) (y.sub σ) := by
  simp only [reply,wins,both,neg,sub,read_sub C.a,C.short_sub]

theorem game_sub (r k x σ) :
    (C.game r k x).sub σ = C.game r (k.sub σ) (x.sub σ) := by
  induction r generalizing k x σ with
  | zero => rfl
  | succ r ih =>
    simp only [game,someN,both,neg,sub,C.reply_sub,ih,Term.sub,Term.shift_sub];rfl

theorem short_iff (env S k x) :
    holds env S (C.shortF k x) ↔ Short p (k.eval env) (x.eval env) := by
  simp only [shortF,wins,inheritF,holds_both,holds_neg,holds,Product.pair_holds C.h,C.order,
    read_iff C.a,C.beats,Radix.eval_shift,Term.eval,push,Short]

theorem game_sound (r env S k x) (h : holds env S (C.game r k x)) :
    Survives p r (k.eval env) (x.eval env) := by
  induction r generalizing env k x with
  | zero => trivial
  | succ r ih =>
    rw [game] at h
    intro m
    obtain ⟨y,u⟩ := (holds_someN ..).mp (h m)
    obtain ⟨b,g⟩ := (holds_both ..).mp u
    have s := ih _ _ _ g
    simp only [reply,wins,holds_both,holds_neg,read_iff C.a,C.beats,C.short_iff,Term.eval,
      Radix.eval_shift,push] at b
    simp only [Term.eval,Radix.eval_shift,push] at s
    have all := complete b.2.2
    have e := agree_of_neither (by omega) b.1 b.2.1
    exact ⟨y,all _ (Nat.lt_succ_self _),fun i l =>
      (e i l).2 ((e i l).1.mpr (all i (by omega))),s⟩

end Chart
end Googology.Z.Table
