import GoogologyProofs.Z.SeedRank

namespace Googology.Z.Table
open Z2

abbrev Stream := Nat → Nat

def branch (f : Stream) (i : Nat) : Stream := fun j => f (Nat.pair i j + 1)
def join (a : Nat) (g : Nat → Stream) : Stream
  | 0 => a
  | n+1 => g n.unpair.1 n.unpair.2

@[simp] theorem branch_join (a g i) : branch (join a g) i = g i := by
  funext j; simp [branch,join]

/-- Each test follows a single address. A disjunction commits to one
    side once and for all; a conjunction must pass tests on both sides. -/
def test : Formula → Bool → Stream → Stream → Nat → Prop
  | .bot,s,_,_,_ => s = false
  | .eq a b,s,v,_,_ => (a.eval v = b.eval v ↔ s = true)
  | .lt a b,s,v,_,_ => (a.eval v < b.eval v ↔ s = true)
  | .mem ..,_,_,_,_ | .sets ..,_,_,_,_ => False
  | .imp p q,true,v,f,n =>
    if f 0 = 0 then test p false v (branch f 0) n else test q true v (branch f 1) n
  | .imp p q,false,v,f,n =>
    test p true v (branch f 0) n ∧ test q false v (branch f 1) n
  | .all p,true,v,f,n =>
    test p true (push n.unpair.1 v) (branch f n.unpair.1) n.unpair.2
  | .all p,false,v,f,n => test p false (push (f 0) v) (branch f 0) n

def TrueAt (p : Formula) (s : Bool) (v : Stream) :=
  (Formula.holds v (fun _ _ => False) p ↔ s = true)

theorem represent {p k} (a : Formula.arithmetic k p) (s : Bool) (v : Stream) :
    TrueAt p s v ↔ ∃ f, ∀ n, test p s v f n := by
  induction p generalizing k s v with
  | mem | sets => cases a
  | bot | eq | lt =>
    cases s <;> simp [TrueAt,Formula.holds,test]
  | imp p q ih jh =>
    cases s with
    | true =>
      have eq : TrueAt (.imp p q) true v ↔ TrueAt p false v ∨ TrueAt q true v := by
        simp [TrueAt,Formula.holds,imp_iff_not_or]
      rw [eq,ih a.1,jh a.2]
      constructor
      · rintro (⟨f,h⟩|⟨f,h⟩)
        · exact ⟨join 0 (fun _ => f),fun n => by simpa [test,show join 0 (fun _ => f) 0 = 0 from rfl] using h n⟩
        · exact ⟨join 1 (fun _ => f),fun n => by simpa [test,show join 1 (fun _ => f) 0 = 1 from rfl] using h n⟩
      · rintro ⟨f,h⟩
        by_cases b : f 0 = 0
        · exact .inl ⟨_,by simpa [test,b] using h⟩
        · exact .inr ⟨_,by simpa [test,b] using h⟩
    | false =>
      have eq : TrueAt (.imp p q) false v ↔ TrueAt p true v ∧ TrueAt q false v := by
        simp [TrueAt,Formula.holds]
      rw [eq,ih a.1,jh a.2]
      constructor
      · rintro ⟨⟨f,h⟩,⟨g,l⟩⟩
        exact ⟨join 0 (push f (fun _ => g)),fun n => by simpa [test,push] using And.intro (h n) (l n)⟩
      · rintro ⟨f,h⟩
        exact ⟨⟨branch f 0,fun n => (h n).1⟩,⟨branch f 1,fun n => (h n).2⟩⟩
  | all p ih =>
    cases s with
    | true =>
      have eq : TrueAt (.all p) true v ↔ ∀ x, TrueAt p true (push x v) := by
        simp [TrueAt,Formula.holds]
      rw [eq]
      constructor
      · intro h
        choose g l using fun x => (ih a true (push x v)).mp (h x)
        exact ⟨join 0 g,fun n => by simpa [test] using l n.unpair.1 n.unpair.2⟩
      · rintro ⟨f,h⟩ x
        apply (ih a _ _).mpr
        exact ⟨branch f x,fun n => by simpa [test] using h (Nat.pair x n)⟩
    | false =>
      have eq : TrueAt (.all p) false v ↔ ∃ x, TrueAt p false (push x v) := by
        simp [TrueAt,Formula.holds]
      rw [eq]
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨f,l⟩ := (ih a _ _).mp h
        exact ⟨join x (fun _ => f),fun n => by
          simpa [test,show join x (fun _ => f) 0 = x from rfl] using l n⟩
      · rintro ⟨f,h⟩
        exact ⟨f 0,(ih a _ _).mpr ⟨branch f 0,h⟩⟩

/-- A syntax-only bound on the addresses read by test number n. -/
def reach : Formula → Nat → Nat
  | .imp p q,n => max (Nat.pair 0 (reach p n) + 1) (Nat.pair 1 (reach q n) + 1)
  | .all p,n => max (Nat.pair n.unpair.1 (reach p n.unpair.2) + 1) (Nat.pair 0 (reach p n) + 1)
  | _,_ => 0

def Agree (f g : Stream) (b : Nat) := ∀ i ≤ b, f i = g i

theorem Agree.sub {f g b i m} (h : Agree f g b) (l : Nat.pair i m + 1 ≤ b) :
    Agree (branch f i) (branch g i) m := by
  intro j a
  have k : Nat.pair i j ≤ Nat.pair i m := by
    rcases a.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right i lt).le
  exact h _ ((Nat.succ_le_succ k).trans l)

theorem finite_read (p : Formula) (s : Bool) (v f g : Stream) (n : Nat)
    (e : Agree f g (reach p n)) : test p s v f n ↔ test p s v g n := by
  induction p generalizing s v f g n with
  | imp p q ih jh =>
    have a := e.sub (i := 0) (m := reach p n) (le_max_left ..)
    have b := e.sub (i := 1) (m := reach q n) (le_max_right ..)
    cases s <;> simp only [test,e 0 (Nat.zero_le _),ih _ _ _ _ _ a,jh _ _ _ _ _ b]
  | all p ih =>
    cases s with
    | true => exact ih _ _ _ _ _ (e.sub (le_max_left ..))
    | false =>
      rw [test,test,e 0 (Nat.zero_le _)]
      exact ih _ _ _ _ _ (e.sub (le_max_right ..))
  | _ => rfl

end Googology.Z.Table
