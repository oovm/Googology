import GoogologyProofs.Y.One.SpineAccess

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal Triangle

abbrev O := Ordinal.{0}
abbrev Children (w : Word) := ∀ v, machine.Step v w → O

variable {w : Word}

theorem edge (n b : ℕ) (l : b+3 ≤ digit w (n+1)) :
    machine.Step (read w (n+1) ++ [b+3]) w :=
  ⟨(n+1,b+3),Nat.succ_pos _,by change 2 < b+3;omega,l,rfl⟩

/-- The first slot pays for appending 2. Subsequent slots use the
ordered child intervals, in increasing order of the appended value. -/
def slots (f : Children w) (n : ℕ) : ℕ → O
  | 0 => 1
  | b+1 => slots f n b + if l : b+3 ≤ digit w (n+1) then f _ (edge n b l) else 0

def total (f : Children w) : ℕ → O
  | 0 => 0
  | n+1 => total f n + slots f n (digit w (n+1) - 2)

def cost (a : Acc machine.Step w) : O :=
  Acc.rec (motive := fun _ _ => O) (fun _ _ f => ⨆ n, total f n) a

def costs (a : Acc machine.Step w) : Children w := fun _ e => cost (a.inv e)

theorem cost_eq (a : Acc machine.Step w) : cost a = ⨆ n, total (costs a) n := by
  cases a
  rfl

/-- Relational form avoids assigning an arbitrary exponent to an
inaccessible word or a word with several blocks. -/
def Indexed (w : Word) (α : O) :=
  ∃ x : Prime.State, x.val.val = w ∧ ∃ a : Acc program.Step x.val, Prime.index x a = α

variable {v : Word} {α β : O}

theorem Indexed.ready (h : Indexed w α) : Ready w := by
  obtain ⟨x,rfl,a,_⟩ := h
  exact ⟨x.val.property,a⟩

theorem Indexed.unique (h : Indexed w α) (k : Indexed w β) : α = β := by
  obtain ⟨x,rfl,a,rfl⟩ := h
  obtain ⟨y,e,b,rfl⟩ := k
  obtain rfl : y = x := Subtype.ext (Subtype.ext e)
  rfl

theorem Indexed.lt (h : Indexed w α) (k : Indexed v β) (e : w < v) : α < β := by
  obtain ⟨x,rfl,a,rfl⟩ := h
  obtain ⟨y,rfl,b,rfl⟩ := k
  exact Prime.index_lt a b e

theorem Indexed.power (h : Indexed w α) {x : Term} (a : Acc program.Step x) (e : x.val = w) :
    before a = ω ^ α := by
  obtain ⟨u,rfl,b,rfl⟩ := h
  obtain rfl : x = u.val := Subtype.ext e
  exact Prime.power u b

theorem Indexed.two (h : Indexed w α) (g : Standard (w ++ [2])) :
    Indexed (w ++ [2]) (α+1) := by
  obtain ⟨x,rfl,a,rfl⟩ := h
  let z : Prime.State := ⟨⟨_,g⟩,single_append x.property (by decide : 1 < 2)⟩
  have b : Acc program.Step z.val := (ready_iff g).mp (ready_two x.property ⟨_,a⟩ g)
  refine ⟨z,rfl,b,?_⟩
  have step : program.Step x.val z.val := by
    refine ⟨0,z.property.1,?_⟩
    rw [One.zero (legal z.val.property) z.property.1]
    simp [z]
  rw [← Order.succ_eq_add_one]
  refine le_antisymm ((Prime.index_le b _).mpr ?_) (Order.succ_le_iff.mpr
    (Prime.index_lt a b (sound step)))
  rintro y ⟨d,f⟩
  have len : z.val.val.length = x.val.val.length+1 := by simp [z]
  have last : (initial z.val.val).value x.val.val.length = 2 := by simp [initial,z]
  have e := Prime.two (legal z.val.property) z.property len last d
  have drop : z.val.val.dropLast = x.val.val := by simp [z]
  rw [drop] at e
  have l := Prime.cap (x := y) (u := x.val) (d := d) y.val
    (Option.some.inj (f.2.symm.trans e)) x.property le_rfl
  apply Order.lt_succ_iff.mpr
  rcases l.lt_or_eq with lt | id
  · exact (Prime.index_lt _ a lt).le
  · obtain rfl : y = x := Subtype.ext (Subtype.ext id)
    exact le_rfl

end Googology.Y.One.Spine
