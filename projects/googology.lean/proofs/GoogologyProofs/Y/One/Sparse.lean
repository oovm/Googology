import GoogologyProofs.Y.Native

namespace Googology.Y.One
open BM4

/-- A missing entry is zero. A self pointer ends a chain. -/
structure Layer where
  value : ℕ → ℕ
  prior : ℕ → ℕ

def initial (w : List ℕ) : Layer := ⟨fun i => w[i]?.getD 1,fun i => i-1⟩

namespace Layer

def seek (m : Layer) (a z : ℕ) : Option ℕ :=
  if _h : m.prior a < a then
    if 0 < m.value (m.prior a) ∧ m.value (m.prior a) < z then some (m.prior a)
    else m.seek (m.prior a) z
  else none
termination_by a

def parent (m : Layer) (a : ℕ) := m.seek a (m.value a)

theorem seek_spec {m : Layer} {a z p} (e : m.seek a z = some p) :
    p < a ∧ 0 < m.value p ∧ m.value p < z := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [seek] at e
    split at e
    next h =>
      split at e
      next smaller => exact Option.some.inj e ▸ And.intro h smaller
      next =>
        obtain ⟨l,lo,hi⟩ := ih _ h e
        exact ⟨l.trans h,lo,hi⟩
    · contradiction

theorem hit {m : Layer} {a p} (e : m.parent a = some p) :
    p < a ∧ 0 < m.value p ∧ m.value p < m.value a := seek_spec e

theorem stop {m : Layer} {a} (h : m.value a ≤ 1) : m.parent a = none := by
  cases e : m.parent a with
  | none => rfl
  | some p => have := hit e; omega

def next (m : Layer) : Layer where
  value a := match m.parent a with
    | none => 0
    | some p => m.value a - m.value p
  prior a := (m.parent a).getD a

theorem decreases {m : Layer} {a p} (e : m.parent a = some p) :
    0 < m.next.value a ∧ m.next.value a < m.value a := by
  have := hit e
  simp only [next,e]
  omega

/-- The top value need not be one: it can be the input to another extraction. -/
structure Summit where
  tower : Column
  top : ℕ

def climb (m : Layer) (a : ℕ) : Summit :=
  match e : m.parent a with
  | none => ⟨blank,m.value a⟩
  | some p =>
    let rest := m.next.climb a
    ⟨⟨rest.tower.height+1,fun r => if r = 0 then p else rest.tower.parent (r-1)⟩,rest.top⟩
termination_by m.value a
decreasing_by exact (decreases e).2

theorem climb_le (m : Layer) (a : ℕ) :
    (m.climb a).top ≤ m.value a ∧
    (0 < (m.climb a).tower.height → (m.climb a).top < m.value a) ∧
    (0 < m.value a → 0 < (m.climb a).top) := by
  rw [climb]
  split
  · simp [blank]
  next p e =>
    obtain ⟨lo,lt⟩ := decreases e
    obtain ⟨le,_,pos⟩ := climb_le m.next a
    exact ⟨le.trans lt.le,fun _ => le.trans_lt lt, fun _ => pos lo⟩
termination_by m.value a
decreasing_by assumption

theorem height_bound (m : Layer) (a : ℕ) (h : 0 < m.value a) :
    (m.climb a).tower.height < m.value a := by
  rw [climb]
  split
  · exact h
  next p e =>
    obtain ⟨lo,lt⟩ := decreases e
    exact Nat.lt_of_le_of_lt (height_bound m.next a lo) lt
termination_by m.value a

end Layer

/-- An edge at row r is absent at and above the peak. -/
def link (c : ℕ → Column) (r i : ℕ) :=
  if r < (c i).height then (c i).parent r else i

def ancestor (c : ℕ → Column) (r i : ℕ) : ℕ :=
  if _h : link c r i < i then ancestor c r (link c r i) else i
termination_by i

def Layer.extract (m : Layer) : Layer where
  value i := (m.climb i).top
  prior i :=
    match (m.climb i).tower.height with
    | 0 => i
    | r+1 => ancestor (fun j => (m.climb j).tower) r i

theorem Layer.extract_lt {m : Layer} {i} (h : 0 < (m.climb i).tower.height) :
    m.extract.value i < m.value i := (m.climb_le i).2.1 h

theorem initial_parent (w : List ℕ) (pos : ∀ i, 0 < (initial w).value i) (i) :
    (initial w).parent i = (Zero.row w 0).parent i := by
  suffices ∀ a z, (initial w).seek a z = (Zero.row w 0).scan a z from this i _
  intro a z
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [Layer.seek,Zero.Row.scan]
    have eq : (Zero.row w 0).prev a = (initial w).prior a := rfl
    rw [eq]
    split
    next h =>
      rw [ih _ h]
      have p := pos ((initial w).prior a)
      simp only [p,true_and]
      rfl
    · rfl

end Googology.Y.One
