import GoogologyProofs.Z.Grid

namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

/-- Serial order: comparison, position, then the pending jobs. -/
def row (c : Ticket) (a : Point) : List Nat :=
  (Encodable.encode c + 1) :: a.pos :: a.pending.map Encodable.encode

def readRow : List Nat → Option (Ticket × Point)
  | (k+1) :: x :: js => do
    let c ← (Encodable.decode (α := Ticket)) k
    let zs ← js.mapM (Encodable.decode (α := Job))
    return (c,⟨x,zs⟩)
  | _ => none

@[simp] theorem read_row (c : Ticket) (a : Point) : readRow (row c a) = some (c,a) := by
  have h (js : List Job) :
      (js.map Encodable.encode).mapM (Encodable.decode (α := Job)) = some js := by
    induction js <;> simp_all [List.mapM_cons,Encodable.encodek]
  simp [readRow,row,h,Encodable.encodek]

def word : Node → Word
  | .inl (.finite k) => [1,k]
  | .inl .omega => [1]
  | .inr (c,a) => 0 :: index c :: row c a

def readWord : Word → Option Node
  | [1,k] => some (.inl (.finite k))
  | [1] => some (.inl .omega)
  | 0 :: _ :: r => (readRow r).map Sum.inr
  | _ => none

@[simp] theorem read_word (a : Node) : readWord (word a) = some a := by
  rcases a with (b|⟨c,a⟩)
  · cases b <;> rfl
  · simp [word,readWord]

def instruction : Choice → Word
  | .start c x => [0,Encodable.encode c,x]
  | .move y ns => 1 :: y :: ns

def readChoice : Word → Option Choice
  | [0,k,x] => ((Encodable.decode (α := Ticket)) k).map (fun c => .start c x)
  | 1 :: y :: ns => some (.move y ns)
  | _ => none

@[simp] theorem read_choice (i : Choice) : readChoice (instruction i) = some i := by
  cases i <;> simp [instruction,readChoice,Encodable.encodek]

structure Notation (α : Type) where
  write : Node → α
  raw : α → Option Node
  round : ∀ s, raw (write s) = some s
  execute : α → Choice → Option Node
  correct : ∀ s i, execute (write s) i = run s i

def zms : Notation Rect := ⟨matrix,parse,parse_matrix,runMatrix,runMatrix_eq⟩

def zss : Notation Word where
  write := word
  raw := readWord
  round := read_word
  execute w i := (readWord w).bind (fun s => run s i)
  correct s i := by simp

namespace Notation
variable {α : Type} [DecidableEq α] (N : Notation α)

def read (x : α) : Option Node := do
  let a ← N.raw x
  guard (N.write a = x)
  return a

@[simp] theorem recover (s : Node) : N.read (N.write s) = some s := by
  simp [read,N.round]

theorem canonical {x : α} {a : Node} (h : N.read x = some a) : N.write a = x := by
  cases e : N.raw x with
  | none => simp [read,e] at h
  | some b =>
    by_cases m : N.write b = x
    · simp [read,e,m] at h
      subst a; exact m
    · simp [read,e,m] at h

def expand (x : α) (w : Word) : Option α := do
  let _ ← N.read x
  let i ← readChoice w
  let t ← N.execute x i
  return N.write t

theorem commute (s : Node) (i : Choice) :
    N.expand (N.write s) (instruction i) = (run s i).map N.write := by
  cases e : run s i <;> simp [expand,N.correct,e]

def vm : VM α Word := ⟨fun x w y => N.expand x w = some y⟩

theorem step {s : Node} {y} :
    N.vm.Step y (N.write s) ↔ ∃ t, program.Step t s ∧ y = N.write t := by
  constructor
  · rintro ⟨w,e⟩
    change N.expand _ _ = _ at e
    cases h : readChoice w with
    | none => simp [expand,h] at e
    | some i =>
      cases g : run s i with
      | none => simp [expand,h,N.correct,g] at e
      | some t =>
        simp [expand,h,N.correct,g] at e
        exact ⟨t,⟨i,g⟩,e.symm⟩
  · rintro ⟨t,⟨i,h⟩,rfl⟩
    change run s i = some t at h
    exact ⟨instruction i,(N.commute s i).trans (by rw [h];rfl)⟩

theorem terminates : N.vm.Terminates := by
  have acc (s : Node) : Acc N.vm.Step (N.write s) := by
    induction s using wf.induction with
    | h s ih =>
      constructor
      intro y h
      obtain ⟨t,e,rfl⟩ := N.step.mp h
      exact ih t e
  constructor
  intro x
  cases e : N.read x with
  | none =>
    constructor
    rintro _ ⟨_,h⟩
    change N.expand _ _ = _ at h
    simp [expand,e] at h
  | some a => rw [← N.canonical e]; exact acc a

theorem exact_rank (s : Node) : N.vm.ordinalRank N.terminates (N.write s) = rank s := by
  induction s using wf.induction with
  | h s ih =>
    apply le_antisymm
    · rw [N.vm.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,e⟩
      obtain ⟨t,h,rfl⟩ := N.step.mp e
      exact Order.succ_le_iff.mpr ((ih _ h).trans_lt (program.rank_lt wf h))
    · rw [rank,program.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,h⟩
      exact Order.succ_le_iff.mpr ((ih _ h).symm.trans_lt
        (N.vm.rank_lt N.terminates (N.step.mpr ⟨t,h,rfl⟩)))

end Notation

theorem same_rank (s : Node) :
    zms.vm.ordinalRank zms.terminates (matrix s) = zss.vm.ordinalRank zss.terminates (word s) :=
  (zms.exact_rank s).trans (zss.exact_rank s).symm

end Googology.Z.Trial
