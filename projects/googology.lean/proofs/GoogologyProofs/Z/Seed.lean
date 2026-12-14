import GoogologyProofs.Z.Trial

namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

def inScope (k : Nat) : Term → Bool
  | .var i => decide (i < k)
  | .zero => true
  | .succ a => inScope k a
  | .add a b | .mul a b => inScope k a && inScope k b

def arith (k : Nat) : Formula → Bool
  | .bot => true
  | .eq a b | .lt a b => inScope k a && inScope k b
  | .imp p q => arith k p && arith k q
  | .all p => arith (k+1) p
  | .mem .. | .sets .. => false

@[simp] theorem scoped_iff (k t) : inScope k t = true ↔ Term.scopedAt k t := by
  induction t <;> simp_all [inScope,Term.scopedAt]

@[simp] theorem arith_iff (k p) : arith k p = true ↔ Formula.arithmetic k p := by
  induction p generalizing k <;> simp_all [arith,Formula.arithmetic]

/-- A finite certificate. The empty derivation names the underlying
    numerical order. Every other entry has the same induction conclusion. -/
structure Ticket where
  code : Formula
  proof : Option Tree

def Ticket.rows (c : Ticket) : Option Nat := do
  guard (arith 2 c.code)
  match c.proof with
  | none => if c.code = natural then some 1 else none
  | some t =>
    let (p,n) ← t.check
    if p = Form.include₂ (inductionOn c.code) then some (n+1) else none

theorem Ticket.correct {c : Ticket} {k : Nat} (h : c.rows = some k) :
    Formula.arithmetic 2 c.code ∧ ∃ e : Evidence c.code, e.cost + 1 = k := by
  obtain ⟨p,t⟩ := c
  by_cases a : arith 2 p = true
  · refine ⟨(arith_iff ..).mp a,?_⟩
    cases t with
    | none =>
      simp [rows,a] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.nat,rfl⟩
    | some t =>
      cases g : t.check with
      | none => simp [rows,g,(arith_iff ..).mp a] at h
      | some pair =>
        obtain ⟨q,n⟩ := pair
        simp [rows,g,(arith_iff ..).mp a] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨d,rfl⟩ := t.correct g
        exact ⟨.proof d,rfl⟩
  · simp [rows,show arith 2 p = false from Bool.eq_false_iff.mpr a] at h

def ticket {p} : Evidence p → Ticket
  | .nat => ⟨natural,none⟩
  | .proof d => ⟨p,some d.tree⟩

@[simp] theorem ticket_code {p} (e : Evidence p) : (ticket e).code = p := by cases e <;> rfl

theorem ticket_rows {p} (e : Evidence p) (a : Formula.arithmetic 2 p) :
    (ticket e).rows = some (e.cost+1) := by
  cases e with
  | nat => rfl
  | proof d => simp [ticket,Ticket.rows,a,d.checked,Evidence.cost]

def fits : Bound → Nat → Bool
  | .finite n,k => decide (k ≤ n)
  | .omega,_ => true

@[simp] theorem fits_iff (b k) : fits b k = true ↔ b.fits k := by
  cases b <;> simp [fits,Bound.fits]

abbrev Node := Bound ⊕ (Ticket × Point)
inductive Choice where
  | start (c : Ticket) (x : Nat)
  | move (y : Nat) (ns : List Nat)

def run : Node → Choice → Option Node
  | .inl b,.start c x => do
    let k ← c.rows
    guard (fits b k)
    return .inr (c,⟨x,[]⟩)
  | .inr (c,a),.move y ns => do
    let _ ← c.rows
    let t ← next c.code a (y,ns)
    return .inr (c,t)
  | _,_ => none

def program : VM Node Choice := ⟨fun a i b => run a i = some b⟩

theorem start_iff (b : Bound) (z : Node) : program.Step z (.inl b) ↔
    ∃ c x k, Ticket.rows c = some k ∧ b.fits k ∧ z = .inr (c,⟨x,[]⟩) := by
  constructor
  · rintro ⟨i,e⟩
    change run _ _ = _ at e
    cases i with
    | move => cases e
    | start c x =>
      cases h : c.rows with
      | none => simp [run,h] at e
      | some k =>
        by_cases g : fits b k = true
        · simp [run,h,(fits_iff ..).mp g] at e
          exact ⟨c,x,k,h,(fits_iff ..).mp g,e.symm⟩
        · simp [run,h,show fits b k = false from Bool.eq_false_iff.mpr g] at e
  · rintro ⟨c,x,k,h,g,rfl⟩
    exact ⟨.start c x,by change run _ _ = _; simp [run,h,g]⟩

theorem move_iff (c : Ticket) (a : Point) (z : Node) :
    program.Step z (.inr (c,a)) ↔
    ∃ k t, c.rows = some k ∧ (machine c.code).Step t a ∧ z = .inr (c,t) := by
  constructor
  · rintro ⟨i,e⟩
    change run _ _ = _ at e
    cases i with
    | start => cases e
    | move y ns =>
      cases h : c.rows with
      | none => simp [run,h] at e
      | some k =>
        cases g : next c.code a (y,ns) with
        | none => simp [run,h,g] at e
        | some t =>
          simp [run,h,g] at e
          exact ⟨k,t,rfl,⟨(y,ns),g⟩,e.symm⟩
  · rintro ⟨k,t,h,⟨⟨y,ns⟩,g⟩,rfl⟩
    change next c.code a (y,ns) = some t at g
    exact ⟨.move y ns,by change run _ _ = _; simp [run,h,g]⟩

theorem point_wf {c : Ticket} {k} (h : c.rows = some k) : (machine c.code).Terminates := by
  obtain ⟨a,e,_⟩ := c.correct h
  exact terminates (e.wf a)

theorem wf : program.Terminates := by
  have acc (c : Ticket) (a : Point) : Acc program.Step (.inr (c,a)) := by
    cases h : c.rows with
    | none =>
      constructor
      intro z e
      obtain ⟨_,_,f,_⟩ := (move_iff ..).mp e
      simp [h] at f
    | some k =>
      induction a using (point_wf h).induction with
      | h a ih =>
        constructor
        intro z e
        obtain ⟨_,t,_,l,rfl⟩ := (move_iff ..).mp e
        exact ih t l
  constructor
  rintro (b|⟨c,a⟩)
  · constructor
    intro z e
    obtain ⟨c,x,_,_,_,rfl⟩ := (start_iff ..).mp e
    exact acc _ _
  · exact acc _ _

end Googology.Z.Trial
