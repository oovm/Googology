import GoogologyProofs.Z.Minimum

namespace Googology.Z.Table
open Z2 Formula Extend Induct

/-- y wins at length k+1 against x, but does not already win at k.
    Then the next digit drops and every prefix beating y also beats x. -/
theorem split_digit {k x y : Nat} {q : Formula}
    (e : Beats q (Nat.pair (k+1) x) y) (h : ¬Beats q (Nat.pair k x) y) :
    digits.earlier (digit q k y) (digit q k x) ∧
    ∀ z, Beats q (Nat.pair k y) z → Beats q (Nat.pair k x) z := by
  simp only [Beats,Nat.unpair_pair] at e h ⊢
  obtain ⟨j,l,m,r⟩ := e
  have a : j = k := by
    by_contra d
    exact h ⟨j,by omega,m,r⟩
  subst j
  refine ⟨(digit_lt ..).mpr r,?_⟩
  rintro z ⟨i,b,c,t⟩
  exact ⟨i,b,fun j g => (c j g).trans (m j (g.trans b)),t.right (m i b)⟩

def totalF (d : Formula) :=
  all (all (someN (readF d (v 2) (v 1) (v 0))))

def wins (u : Formula) (k y x : Term) := readF u k x y
def inheritF (u : Formula) (k y x : Term) :=
  all (imp (wins u k.shift (v 0) y.shift) (wins u k.shift (v 0) x.shift))
def dropF (d : Formula) (k y t : Term) :=
  someN (both (readF d k.shift y.shift (v 0)) (pair digits.code (v 0) t.shift))
def splitF (u d : Formula) (k x t y : Term) :=
  imp (readF d k x t) (imp (wins u (.succ k) y x)
    (imp (neg (wins u k y x)) (both (dropF d k y t) (inheritF u k y x))))
def laws (u d w : Formula) :=
  both (totalF d) (both (totalF w)
    (both (all (all (neg (wins u .zero (v 0) (v 1)))))
      (all (all (all (all (splitF u d (v 3) (v 2) (v 1) (v 0))))))))

variable {u d w p : Formula} (a : arithmetic 2 u) (b : arithmetic 2 d) (c : arithmetic 2 w)

include a b c in
theorem laws_arith {n} : arithmetic n (laws u d w) := by
  simp only [laws,splitF,inheritF,dropF,totalF,wins,both,someN,neg,arithmetic,and_true]
  repeat' first | apply read_arith a | apply read_arith b | apply read_arith c |
    apply Product.pair_arith digits.arith | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift,Term.sub]

include a b c in
theorem laws_true (e : rel u = Beats p)
    (f : ∀ x y, rel d x y ↔ y = digit p x.unpair.1 x.unpair.2) (g : rel w = Reads)
    (env S) : holds env S (laws u d w) := by
  simp only [laws,splitF,inheritF,dropF,totalF,wins,holds_both,holds_someN,holds_neg,holds,
    read_iff a,read_iff b,read_iff c,Product.pair_holds digits.arith,e,f,g,
    Term.eval,push,Radix.eval_shift,Nat.unpair_pair]
  refine ⟨fun _ _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,?_,?_⟩
  · simp [Beats]
  · rintro k x _ y rfl l h
    obtain ⟨m,r⟩ := split_digit l h
    exact ⟨⟨_,rfl,m⟩,r⟩

include a in
theorem inherit_sub (k y x : Term) (σ : Nat → Term) :
    (inheritF u k y x).sub σ = inheritF u (k.sub σ) (y.sub σ) (x.sub σ) := by
  simp only [inheritF,wins,sub,read_sub a,Term.shift_sub]
  rfl

include b in
theorem drop_sub (k y t : Term) (σ : Nat → Term) :
    (dropF d k y t).sub σ = dropF d (k.sub σ) (y.sub σ) (t.sub σ) := by
  simp only [dropF,someN,both,neg,sub,read_sub b,pair_sub digits.arith,Term.shift_sub]
  rfl

include a b in
theorem split_sub (k x t y : Term) (σ : Nat → Term) :
    (splitF u d k x t y).sub σ =
      splitF u d (k.sub σ) (x.sub σ) (t.sub σ) (y.sub σ) := by
  simp only [splitF,wins,neg,both,sub,read_sub a,read_sub b,drop_sub b,inherit_sub a,Term.sub]

end Googology.Z.Table
