import GoogologyProofs.Z2.LocalDrop

namespace Googology.Z2.Radix
open Formula Extend

variable {p : Formula} (a : arithmetic 2 p)

theorem scoped_shift {n x} (h : Term.scopedAt n x) : Term.scopedAt (n+1) x.shift :=
  Term.scoped_sub h (fun _ l => Nat.succ_lt_succ l)

local macro "scope_terms" : tactic => `(tactic|
  all_goals
    try simp only [Term.scopedAt]
    repeat' first | assumption | apply scoped_shift | refine And.intro ?_ ?_
    all_goals try simp [Term.scopedAt,v])

theorem remF_sub (a m d : Term) (σ : Nat → Term) :
    (remF a m d).sub σ = remF (a.sub σ) (m.sub σ) (d.sub σ) := by
  simp only [remF,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

theorem remF_arith {n : ℕ} {a m d : Term} (ha : Term.scopedAt n a) (hm : Term.scopedAt n m) (hd : Term.scopedAt n d) :
    arithmetic n (remF a m d) := by
  simp only [remF,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  scope_terms

theorem fetch_sub (x i d : Term) (σ : Nat → Term) :
    (fetch x i d).sub σ = fetch (x.sub σ) (i.sub σ) (d.sub σ) := by
  simp only [fetch,remF_sub,Product.addr,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

theorem fetch_arith {n : ℕ} {x i d : Term} (hx : Term.scopedAt n x) (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) :
    arithmetic n (fetch x i d) := by
  simp only [fetch,Product.addr,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  repeat' first | apply remF_arith | refine And.intro ?_ ?_
  scope_terms

include a in
theorem pivot_sub (i y x : Term) (σ : Nat → Term) :
    (pivot p i y x).sub σ = pivot p (i.sub σ) (y.sub σ) (x.sub σ) := by
  simp only [pivot,pair_sub a,atDigit,fetch_sub,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem pivot_arith {n : ℕ} {i y x : Term} (hi : Term.scopedAt n i) (hy : Term.scopedAt n y) (hx : Term.scopedAt n x) :
    arithmetic n (pivot p i y x) := by
  simp only [pivot,atDigit,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  repeat' first | apply fetch_arith | apply Product.pair_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem far_sub (i y x : Term) (σ : Nat → Term) :
    (far p i y x).sub σ = far p (i.sub σ) (y.sub σ) (x.sub σ) := by
  simp only [far,pivot_sub a,pair_sub a,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem far_arith {n : ℕ} {i y x : Term} (hi : Term.scopedAt n i) (hy : Term.scopedAt n y) (hx : Term.scopedAt n x) :
    arithmetic n (far p i y x) := by
  simp only [far,someN,both,neg,arithmetic,and_true]
  repeat' first | apply pivot_arith a | apply Product.pair_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem raw_sub (y x : Term) (σ : Nat → Term) :
    (raw p y x).sub σ = raw p (y.sub σ) (x.sub σ) := by
  simp only [raw,pivot_sub a,atDigit,fetch_sub,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem raw_arith {n : ℕ} {y x : Term} (hy : Term.scopedAt n y) (hx : Term.scopedAt n x) :
    arithmetic n (raw p y x) := by
  simp only [raw,atDigit,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  repeat' first | apply pivot_arith a | apply fetch_arith | refine And.intro ?_ ?_
  scope_terms

theorem key_sub (i x d : Term) (σ : Nat → Term) :
    (key i x d).sub σ = key (i.sub σ) (x.sub σ) (d.sub σ) := by
  simp only [key,fetch_sub,Product.addr,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

theorem key_arith {n : ℕ} {i x d : Term} (hi : Term.scopedAt n i) (hx : Term.scopedAt n x) (hd : Term.scopedAt n d) :
    arithmetic n (key i x d) := by
  simp only [key,Product.addr,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  repeat' first | apply fetch_arith | refine And.intro ?_ ?_
  scope_terms

theorem dropKey_sub (i d y : Term) (σ : Nat → Term) :
    (dropKey i d y).sub σ = dropKey (i.sub σ) (d.sub σ) (y.sub σ) := by
  simp only [dropKey,key_sub,pair_sub keys.arith,someN,both,neg,sub,Term.shift_sub,Term.sub]; rfl

theorem dropKey_arith {n : ℕ} {i d y : Term} (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) (hy : Term.scopedAt n y) :
    arithmetic n (dropKey i d y) := by
  simp only [dropKey,someN,both,neg,arithmetic,and_true]
  repeat' first | apply key_arith | apply Product.pair_arith keys.arith | refine And.intro ?_ ?_
  scope_terms

include a in
theorem inherits_sub (i y x : Term) (σ : Nat → Term) :
    (inherits p i y x).sub σ = inherits p (i.sub σ) (y.sub σ) (x.sub σ) := by
  simp only [inherits,far_sub a,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem inherits_arith {n : ℕ} {i y x : Term} (hi : Term.scopedAt n i) (hy : Term.scopedAt n y) (hx : Term.scopedAt n x) :
    arithmetic n (inherits p i y x) := by
  simp only [inherits,arithmetic]
  constructor <;> apply far_arith a
  scope_terms

include a in
theorem move_sub (i d y x : Term) (σ : Nat → Term) :
    (move p i d y x).sub σ = move p (i.sub σ) (d.sub σ) (y.sub σ) (x.sub σ) := by
  simp only [move,far_sub a,dropKey_sub,inherits_sub a,both,neg,sub]

include a in
theorem move_arith {n : ℕ} {i d y x : Term} (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) (hy : Term.scopedAt n y) (hx : Term.scopedAt n x) :
    arithmetic n (move p i d y x) := by
  simp only [move,both,neg,arithmetic,and_true]
  repeat' first | apply far_arith a | apply dropKey_arith | apply inherits_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem direct_sub (i d x : Term) (σ : Nat → Term) :
    (direct p i d x).sub σ = direct p (i.sub σ) (d.sub σ) (x.sub σ) := by
  simp only [direct,raw_sub a,move_sub a,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem direct_arith {n : ℕ} {i d x : Term} (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) (hx : Term.scopedAt n x) :
    arithmetic n (direct p i d x) := by
  simp only [direct,arithmetic]
  repeat' first | apply raw_arith a | apply move_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem via_sub (i d x j : Term) (σ : Nat → Term) :
    (via p i d x j).sub σ = via p (i.sub σ) (d.sub σ) (x.sub σ) (j.sub σ) := by
  simp only [via,far_sub a,move_sub a,pair_sub a,both,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem via_arith {n : ℕ} {i d x j : Term} (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) (hx : Term.scopedAt n x) (hj : Term.scopedAt n j) :
    arithmetic n (via p i d x j) := by
  simp only [via,both,neg,arithmetic,and_true]
  repeat' first | apply far_arith a | apply move_arith a | apply Product.pair_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem choiceF_sub (i d x : Term) (σ : Nat → Term) :
    (choiceF p i d x).sub σ = choiceF p (i.sub σ) (d.sub σ) (x.sub σ) := by
  simp only [choiceF,via_sub a,direct_sub a,someN,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem choiceF_arith {n : ℕ} {i d x : Term} (hi : Term.scopedAt n i) (hd : Term.scopedAt n d) (hx : Term.scopedAt n x) :
    arithmetic n (choiceF p i d x) := by
  simp only [choiceF,someN,neg,arithmetic,and_true]
  repeat' first | apply via_arith a | apply direct_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem ceilingF_sub (i x : Term) (σ : Nat → Term) :
    (ceilingF p i x).sub σ = ceilingF p (i.sub σ) (x.sub σ) := by
  simp only [ceilingF,far_sub a,neg,sub,Term.shift_sub,Term.sub]; rfl

include a in
theorem ceilingF_arith {n : ℕ} {i x : Term} (hi : Term.scopedAt n i) (hx : Term.scopedAt n x) :
    arithmetic n (ceilingF p i x) := by
  simp only [ceilingF,neg,arithmetic,and_true]
  apply far_arith a
  scope_terms

include a in
theorem guardF_sub (σ : Nat → Term) :
    (guardF p).sub σ = guardF p := by
  simp only [guardF,ceilingF_sub a,key_sub,choiceF_sub a,someN,both,neg,sub,Term.sub]; rfl

include a in
theorem guardF_arith {n : ℕ} :
    arithmetic n (guardF p) := by
  simp only [guardF,someN,both,neg,arithmetic,and_true]
  repeat' first | apply ceilingF_arith a | apply key_arith | apply choiceF_arith a | refine And.intro ?_ ?_
  scope_terms

include a in
theorem code_arith : arithmetic 2 (code p) :=
  ⟨⟨guardF_arith a,raw_arith a (by simp [Term.scopedAt]) (by simp [Term.scopedAt]),trivial⟩,trivial⟩

end Googology.Z2.Radix
