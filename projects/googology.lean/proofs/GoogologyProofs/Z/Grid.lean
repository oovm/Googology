import GoogologyProofs.Z.Batches
import Mathlib.Tactic.DeriveEncodable

namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

deriving instance Encodable for Term
deriving instance Encodable for Formula
deriving instance Encodable for Form
deriving instance Encodable for Rule
deriving instance Encodable for Tree
deriving instance Encodable for Ticket
deriving instance Encodable for Job

def index (c : Ticket) := (c.rows.getD 1) - 1

inductive Rect where
  | seed (bound : Bound)
  | rows (data : List (List Nat))
  deriving DecidableEq

/-- The first two columns carry the shared comparison and position.
    The count keeps padding separate from valid zero digits. -/
def pack (c : Ticket) (x w : Nat) (js : List Job) : List Nat :=
  (Encodable.encode c + 1) :: x :: js.length ::
    (js.map Encodable.encode ++ List.replicate (w - js.length) 0)

def unpack : List Nat → Option (List Job)
  | _ :: _ :: n :: r => (r.take n).mapM (Encodable.decode (α := Job))
  | _ => none

@[simp] theorem unpack_pack (c x w js) : unpack (pack c x w js) = some js := by
  have h (l : List Job) :
      (l.map Encodable.encode).mapM (Encodable.decode (α := Job)) = some l := by
    induction l <;> simp_all [List.mapM_cons,Encodable.encodek]
  have e := List.take_left (l₁ := js.map Encodable.encode)
    (l₂ := List.replicate (w - js.length) 0)
  rw [List.length_map] at e
  simp [unpack,pack,e,h]

def width : List (List Job) → Nat
  | [] => 0
  | r :: rs => max r.length (width rs)

def grid (c : Ticket) (x : Nat) (rs : List (List Job)) :=
  rs.map (pack c x (width rs))

theorem equal_width {c x rs r} (h : r ∈ grid c x rs) : r.length = width rs + 3 := by
  obtain ⟨js,m,rfl⟩ := List.mem_map.mp h
  clear h
  have le : js.length ≤ width rs := by
    induction rs with
    | nil => cases m
    | cons head tail ih =>
      rw [width]
      rcases List.mem_cons.mp m with rfl|t
      · exact le_max_left _ _
      · exact (ih t).trans (le_max_right _ _)
  simp only [pack,List.length_cons,List.length_append,List.length_map,List.length_replicate]
  omega

@[simp] theorem unpack_grid (c x rs) : (grid c x rs).mapM unpack = some rs := by
  suffices ∀ w, (rs.map (pack c x w)).mapM unpack = some rs from this _
  intro w
  induction rs <;> simp_all [List.mapM_cons]

def inspect (m : List (List Nat)) : Option (Ticket × Nat × List (List Job)) := do
  let (k+1) :: x :: _ ← m.head? | none
  let c ← Encodable.decode (α := Ticket) k
  let rs ← m.mapM unpack
  return (c,x,rs)

@[simp] theorem inspect_grid (c x n js) :
    inspect (grid c x (batches n js)) = some (c,x,batches n js) := by
  have h : (grid c x (batches n js)).head? =
      some (pack c x (width (batches n js)) ((batches n js).headD [])) := by
    cases n <;> rfl
  simp [inspect,h,pack,Encodable.encodek]

def matrix : Node → Rect
  | .inl b => .seed b
  | .inr (c,a) => .rows (grid c a.pos (batches (index c) a.pending))

def parse : Rect → Option Node
  | .seed b => some (.inl b)
  | .rows m => do
    let (c,x,rs) ← inspect m
    return .inr (c,⟨x,rs.flatten⟩)

@[simp] theorem parse_matrix (a : Node) : parse (matrix a) = some a := by
  rcases a with b | ⟨c,a⟩
  · rfl
  · simp [matrix,parse]

def runMatrix : Rect → Choice → Option Node
  | .seed b,i => run (.inl b) i
  | .rows m,.move y ns => do
    let (c,x,rs) ← inspect m
    advanceRows c x y rs ns
  | .rows _,.start .. => none

@[simp] theorem runMatrix_eq (s : Node) (i : Choice) : runMatrix (matrix s) i = run s i := by
  rcases s with b | ⟨c,a⟩
  · rfl
  · cases i with
    | start => rfl
    | move => simp [matrix,runMatrix,advanceRows_eq]

end Googology.Z.Trial
