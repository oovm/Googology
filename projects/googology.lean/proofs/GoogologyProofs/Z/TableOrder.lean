import GoogologyProofs.Z.Columns
import Mathlib.Logic.Godel.GodelBetaFunction

noncomputable section
namespace Googology.Z.Table
open Z2 Ordinal

def len (x : Nat) := x.unpair.1
def data (x : Nat) : Stream := Nat.beta x.unpair.2
def ok (p : Formula) (x : Nat) := Pass p (data x) (len x)

def write (f : Stream) (k : Nat) := Nat.pair k (Nat.unbeta ((List.range k).map f))

@[simp] theorem len_write (f k) : len (write f k) = k := by simp [len,write]

theorem data_write (f k) : Same (data (write f k)) f k := by
  intro j l
  have u := Nat.beta_unbeta_coe ((List.range k).map f) ⟨j,by simpa using l⟩
  simpa [data,write] using u

theorem ok_write {p f k} (h : Pass p f k) : ok p (write f k) := by
  rw [ok,len_write]
  exact h.initial (fun j l => (data_write f k j l).symm) le_rfl

/-- An absent entry is greater than any natural digit. The raw number
    breaks ties, including the single equivalence class of invalid codes. -/
def Has (p : Formula) (x i : Nat) := ok p x ∧ i < len x
def near (p : Formula) (x y i : Nat) :=
  Has p x i ∧ (¬Has p y i ∨ data x i < data y i)
def equal (p : Formula) (x y i : Nat) :=
  (Has p x i ↔ Has p y i) ∧ (Has p x i → data x i = data y i)
def Match (p : Formula) (x y k : Nat) := ∀ i < k, equal p x y i

def Before (p : Formula) (x y : Nat) :=
  (∃ i, Match p x y i ∧ near p x y i) ∨ ((∀ i, equal p x y i) ∧ x < y)

variable {p : Formula} {x y z i : Nat}

theorem equal.symm (a : equal p x y i) : equal p y x i :=
  ⟨a.1.symm,fun h => (a.2 (a.1.mpr h)).symm⟩

theorem equal.trans (a : equal p x y i) (b : equal p y z i) : equal p x z i :=
  ⟨a.1.trans b.1,fun h => (a.2 h).trans (b.2 (a.1.mp h))⟩

theorem near.trans (a : near p x y i) (b : near p y z i) : near p x z i :=
  ⟨a.1,b.2.imp_right (fun l => (a.2.resolve_left (not_not.mpr b.1)).trans l)⟩

theorem near.right (a : near p x y i) (b : equal p y z i) : near p x z i := by
  refine ⟨a.1,or_iff_not_imp_left.mpr ?_⟩
  intro h
  have u := b.1.mpr (of_not_not h)
  exact (a.2.resolve_left (not_not.mpr u)).trans_eq (b.2 u)

theorem near.left (a : equal p x y i) (b : near p y z i) : near p x z i :=
  ⟨a.1.mpr b.1,b.2.imp_right (fun l => (a.2 (a.1.mpr b.1)).trans_lt l)⟩

theorem near.not_equal (a : near p x y i) (b : equal p x y i) : False :=
  (a.2.resolve_left (not_not.mpr (b.1.mp a.1))).ne (b.2 a.1)

theorem trans (a : Before p x y) (b : Before p y z) : Before p x z := by
  rcases a with ⟨j,u,v⟩|⟨u,v⟩ <;> rcases b with ⟨k,l,r⟩|⟨l,r⟩
  · rcases lt_trichotomy j k with m|rfl|m
    · exact .inl ⟨j,fun i h => (u i h).trans (l i (h.trans m)),v.right (l j m)⟩
    · exact .inl ⟨j,fun i h => (u i h).trans (l i h),v.trans r⟩
    · exact .inl ⟨k,fun i h => (u i (h.trans m)).trans (l i h),near.left (u k m) r⟩
  · exact .inl ⟨j,fun i h => (u i h).trans (l i),v.right (l j)⟩
  · exact .inl ⟨k,fun i h => (u i).trans (l i h),near.left (u k) r⟩
  · exact .inr ⟨fun i => (u i).trans (l i),v.trans r⟩

theorem irrefl (p x) : ¬Before p x x := by
  rintro (⟨i,_,a⟩|⟨_,a⟩)
  · exact a.not_equal ⟨Iff.rfl,fun _ => rfl⟩
  · exact a.false

theorem linear (p x y) : Before p x y ∨ x = y ∨ Before p y x := by
  classical
  by_cases h : ∃ i, ¬equal p x y i
  · let j := Nat.find h
    have e : Match p x y j := fun i l => of_not_not (Nat.find_min h l)
    have d : ¬equal p x y j := Nat.find_spec h
    have a : near p x y j ∨ near p y x j := by
      by_cases b : Has p x j <;> by_cases c : Has p y j
      · rcases lt_trichotomy (data x j) (data y j) with l|l|l
        · exact .inl ⟨b,.inr l⟩
        · exact (d ⟨iff_of_true b c,fun _ => l⟩).elim
        · exact .inr ⟨c,.inr l⟩
      · exact .inl ⟨b,.inl c⟩
      · exact .inr ⟨c,.inl b⟩
      · exact (d ⟨iff_of_false b c,fun u => (b u).elim⟩).elim
    exact a.elim (fun l => .inl (.inl ⟨j,e,l⟩))
      (fun l => .inr (.inr (.inl ⟨j,fun i m => (e i m).symm,l⟩)))
  · have e := not_exists_not.mp h
    rcases lt_trichotomy x y with l|l|l
    · exact .inl (.inr ⟨e,l⟩)
    · exact .inr (.inl l)
    · exact .inr (.inr (.inr ⟨fun i => (e i).symm,l⟩))

theorem extends_before {f g : Stream} {k : Nat} (a : Pass p f k) (b : Pass p g (k+1))
    (e : Same f g k) : Before p (write g (k+1)) (write f k) := by
  refine .inl ⟨k,?_,⟨ok_write b,by simp⟩,.inl (by simp [Has])⟩
  intro i l
  have u : i < k+1 := Nat.lt_succ_of_lt l
  exact ⟨iff_of_true ⟨ok_write b,by simpa using u⟩ ⟨ok_write a,by simpa using l⟩,
    fun _ => (data_write g _ i u).trans ((e i l).symm.trans (data_write f k i l).symm)⟩

end Googology.Z.Table
