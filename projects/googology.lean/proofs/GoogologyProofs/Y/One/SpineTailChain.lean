import GoogologyProofs.Y.One.SpineTailDrop

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a n m : ℕ} {s : Word}

theorem AtFloor.tip_eq {w : Word} (h : AtFloor s a w) : tip s = a+1 := by
  obtain ⟨p,rfl,_⟩ := h
  exact tip_end _ _

/-- There is no restriction on root searches between two visits. -/
theorem Trace.floor_successor (t : Trace x i r) (z : x 0 = [1,n+3])
    (pos : 0 < a) (f : AboveFrom x a m) (many : Often (Settles x a))
    {k : ℕ} (mk : m ≤ k) (start : AtFloor (x k) a s) :
    ∃ l > k, ∃ v < s, AtFloor (x l) a v ∧
      ∀ q, k < q → q < l → a+1 < tip (x q) := by
  classical
  have later : ∃ l, k < l ∧ tip (x l) = a+1 := (t.often_minimum_iff z f).mp many (k+1)
  obtain ⟨lt,last⟩ := Nat.find_spec later
  have above (q) (kq : k < q) (ql : q < Nat.find later) : a+1 < tip (x q) := by
    have big := (f q (by omega)).1
    exact lt_of_le_of_ne big fun eq => Nat.find_min later ql ⟨kq,eq.symm⟩
  obtain ⟨v,small,next⟩ := t.next_floor z pos start lt last above
  exact ⟨_,lt,v,small,next,above⟩

/-- Enumeration of consecutive floor visits with the entire intervening
interval certified, rather than a selected subsequence. -/
structure TailChain (x : ℕ → Word) (a : ℕ) (time : ℕ → ℕ) (tail : ℕ → Word) : Prop where
  rises : StrictMono time
  falls : StrictAnti tail
  visits : ∀ k, AtFloor (x (time k)) a (tail k)
  between : ∀ k q, time k < q → q < time (k+1) → a+1 < tip (x q)

theorem Trace.tail_chain (t : Trace x i r) (z : x 0 = [1,n+3])
    (pos : 0 < a) (f : AboveFrom x a m) (many : Often (Settles x a))
    {k : ℕ} (mk : m ≤ k) (start : AtFloor (x k) a s) :
    ∃ time tail, time 0 = k ∧ tail 0 = s ∧ TailChain x a time tail := by
  let S := {b : ℕ × Word // m ≤ b.1 ∧ AtFloor (x b.1) a b.2}
  have step (b : S) : ∃ c : S, b.val.1 < c.val.1 ∧ c.val.2 < b.val.2 ∧
      ∀ q, b.val.1 < q → q < c.val.1 → a+1 < tip (x q) := by
    obtain ⟨l,lt,u,small,visit,above⟩ :=
      t.floor_successor z pos f many b.property.1 b.property.2
    exact ⟨⟨(l,u),b.property.1.trans lt.le,visit⟩,lt,small,above⟩
  choose next good using step
  let walk := Nat.rec (motive := fun _ => S) ⟨(k,s),mk,start⟩ (fun _ b => next b)
  exact ⟨fun j => (walk j).val.1,fun j => (walk j).val.2,rfl,rfl,
    strictMono_nat_of_lt_succ (fun j => (good (walk j)).1),
    strictAnti_nat_of_succ_lt (fun j => (good (walk j)).2.1),
    fun j => (walk j).property.2,fun j => (good (walk j)).2.2⟩

theorem Cut.floor_chain (c : Cut x i r) (pos : 0 < a)
    (f : AboveFrom x a m) (many : Often (Settles x a)) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x a time tail ∧
      ∃ p : Word, Ready (p ++ a :: tail 0) := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨k,mk,eq,p,b,s,_,hi,form⟩ := c.floor_copies pos f many m
  rw [form,tip_end] at eq
  obtain rfl := Nat.succ.inj eq
  obtain ⟨time,tail,first,init,h⟩ := c.trace.tail_chain z pos f many mk
    (show AtFloor (x k) b s from ⟨p,form,hi⟩)
  have g := c.critical k
  rw [form] at g
  exact ⟨time,tail,first.symm ▸ mk,h,p,by rw [init];exact g.left⟩

end Googology.Y.One.Spine
