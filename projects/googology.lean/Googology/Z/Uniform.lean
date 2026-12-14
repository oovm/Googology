import Googology.VM

/-! Finite support: a row is either blank or a comparison number
    together with a position. Nothing is stored about preceding steps. -/
namespace Googology.Z.Uniform

abbrev Cell := Nat × Nat
abbrev Row := Option Cell
abbrev Matrix := List Row
abbrev Word := List Nat
abbrev Check := Nat → Nat → Nat → Nat → Bool

def lower (test : Check) (n : Nat) : Row → Row → Bool
  | _, none => true
  | none, some _ => false
  | some (p,x), some (q,y) => p == q && test p y x n

def allLower (test : Check) (n : Nat) : Matrix → Matrix → Bool
  | [], [] => true
  | x :: xs, y :: ys => lower test n x y && allLower test n xs ys
  | _, _ => false

def live (m : Matrix) : Bool := m.any Option.isSome

/-- The instruction provides a candidate and bounds each comparison.
    False rejects this instruction; it does not declare a minimum. -/
def accepts (test : Check) (n : Nat) (x y : Matrix) : Bool :=
  live y && allLower test n x y

def pad (k : Nat) (m : Matrix) := m ++ List.replicate k none

@[simp] theorem live_pad (k : Nat) (m : Matrix) : live (pad k m) = live m := by
  simp [pad,live]

theorem lower_pad (test : Check) (n k : Nat) (x y : Matrix) (h : x.length = y.length) :
    allLower test n (pad k x) (pad k y) = allLower test n x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      induction k with
      | zero => rfl
      | succ k ih => simpa [pad,List.replicate_succ,allLower,lower] using ih
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      change (lower test n a b && allLower test n (pad k x) (pad k y)) = _
      rw [ih y (by simpa using h)]; rfl

theorem pad_iff (test : Check) (n k : Nat) (x y : Matrix) (h : x.length = y.length) :
    accepts test n (pad k x) (pad k y) = accepts test n x y := by
  rw [accepts,live_pad,lower_pad test n k x y h]; rfl

theorem lower_length {test : Check} {n : Nat} {x y : Matrix}
    (e : allLower test n x y) : x.length = y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [allLower]
  | cons a x ih =>
    cases y with
    | nil => simp [allLower] at e
    | cons b y => exact congrArg Nat.succ (ih (Bool.and_eq_true _ _ |>.mp e).2)

theorem lower_at {test : Check} {n : Nat} {x y : Matrix}
    (e : allLower test n x y) {i q b : Nat} (h : y[i]? = some (some (q,b))) :
    ∃ a, x[i]? = some (some (q,a)) ∧ test q b a n := by
  induction x generalizing y i with
  | nil => cases y <;> simp_all [allLower]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp e
      cases i with
      | succ i => exact ih r h
      | zero =>
        simp at h
        subst c
        cases a with
        | none => cases l
        | some a =>
          obtain ⟨p,v⟩ := a
          simp [lower] at l
          obtain ⟨rfl,t⟩ := l
          exact ⟨v,rfl,t⟩

theorem pad_reflect {test : Check} {n k : Nat} {x z : Matrix}
    (e : accepts test n (pad k x) z) :
    ∃ y, z = pad k y ∧ accepts test n x y := by
  have a := (Bool.and_eq_true _ _).mp e
  have len := lower_length a.2
  simp [pad] at len
  have size : (z.take x.length).length = x.length := by simp; omega
  have eq : z = pad k (z.take x.length) := by
    apply List.ext_getElem?
    intro i
    by_cases l : i < x.length
    · simp [pad,List.getElem?_append,size,l]
    · by_cases r : i < z.length
      · have b : z[i]? = some none := by
          rw [List.getElem?_eq_getElem r]
          cases u : z[i] with
          | none => rfl
          | some c =>
            obtain ⟨q,y⟩ := c
            obtain ⟨v,t,_⟩ := lower_at a.2 (i := i) (q := q) (b := y)
              (by rw [List.getElem?_eq_getElem r,u])
            simp [pad,List.getElem?_append,l,List.getElem?_replicate] at t
        simp [pad,List.getElem?_append,size,l,b,show i-x.length < k by omega]
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [pad,size];omega)]
  refine ⟨_,eq,?_⟩
  rw [← pad_iff test n k x _ size.symm,← eq]
  exact e

/-- A blank row contributes 0. An occupied row contributes a positive
    comparison number followed by its position. -/
def write : Matrix → Word
  | [] => []
  | none :: m => 0 :: write m
  | some (p,x) :: m => (p+1) :: x :: write m

def read : Word → Option Matrix
  | [] => some []
  | 0 :: w => (read w).map (none :: ·)
  | (_+1) :: [] => none
  | (p+1) :: x :: w => (read w).map (some (p,x) :: ·)

@[simp] theorem read_write (m : Matrix) : read (write m) = some m := by
  induction m with
  | nil => rfl
  | cons a m ih => cases a <;> simp [write,read,ih]

theorem write_read {w : Word} {m : Matrix} (h : read w = some m) : write m = w := by
  match w with
  | [] => cases h; rfl
  | 0 :: w =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (0 :: ·) (write_read e)
  | (_+1) :: [] => cases h
  | (p+1) :: x :: w =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (fun v => (p+1) :: x :: v) (write_read e)
termination_by w.length

def checkWord (test : Check) (n : Nat) (u v : Word) : Option Bool := do
  let x ← read u
  let y ← read v
  return accepts test n x y

theorem commute (test : Check) (n : Nat) (x y : Matrix) :
    checkWord test n (write x) (write y) = some (accepts test n x y) := by
  simp [checkWord]

/-- The bound is an initial segment of row numbers, either finite
    or all natural numbers. Each individual object has finite support. -/
inductive Bound where
  | finite (rows : Nat)
  | omega
  deriving DecidableEq, Repr

def Bound.fits : Bound → Nat → Prop
  | .finite k, n => n ≤ k
  | .omega, _ => True

/-- Row indices start at zero. The highest possible index in k+1 rows is k. -/
def Valid (allow : Nat → Nat → Prop) (m : Matrix) : Prop :=
  ∀ i p x, m[i]? = some (some (p,x)) → allow i p

def Domain (allow : Nat → Nat → Prop) (b : Bound) (m : Matrix) : Prop :=
  b.fits m.length ∧ live m ∧ Valid allow m

theorem omega_iff (allow : Nat → Nat → Prop) (m : Matrix) :
    Domain allow .omega m ↔ ∃ k, Domain allow (.finite k) m := by
  constructor
  · exact fun h => ⟨m.length,Nat.le_refl _,h.2⟩
  · rintro ⟨_,_,h⟩; exact ⟨trivial,h⟩

def vm (test : Check) (allow : Nat → Nat → Prop) : VM (Bound ⊕ Matrix) Nat where
  exec s n t := match s,t with
    | .inl b, .inr y => Domain allow b y
    | .inr x, .inr y => Valid allow x ∧ accepts test n x y
    | _, _ => False

theorem valid_pad {allow : Nat → Nat → Prop} {x : Matrix} (k : Nat) :
    Valid allow (pad k x) ↔ Valid allow x := by
  constructor
  · intro h i p a e
    have l : i < x.length := List.getElem?_eq_some_iff.mp e |>.choose
    exact h i p a (by rw [pad,List.getElem?_append,ite_eq_left l]; exact e)
  · intro h i p a e
    by_cases l : i < x.length
    · exact h i p a (by simpa [pad,List.getElem?_append,l] using e)
    · simp [pad,List.getElem?_append,l,List.getElem?_replicate] at e

theorem next_valid {test : Check} {allow : Nat → Nat → Prop} {n : Nat} {x y : Matrix}
    (h : Valid allow x) (e : accepts test n x y) : Valid allow y := by
  intro i p b u
  obtain ⟨a,g,_⟩ := lower_at ((Bool.and_eq_true _ _).mp e).2 u
  exact h i p a g

/-- A seed reaches precisely the states in its domain; subsequent
    instructions neither extend the matrix nor reactivate a blank row. -/
theorem below_seed_iff (test : Check) (allow : Nat → Nat → Prop) (b : Bound)
    (s : Bound ⊕ Matrix) :
    (vm test allow).Steps s (.inl b) ↔ ∃ m, s = .inr m ∧ Domain allow b m := by
  let good : Bound ⊕ Matrix → Prop
    | .inl c => c = b
    | .inr m => Domain allow b m
  have back {x y} (p : (vm test allow).Step x y) (g : good y) : good x := by
    obtain ⟨_,e⟩ := p
    cases x with
    | inl => cases y <;> cases e
    | inr m =>
      cases y with
      | inl c =>
        change c = b at g
        subst c
        exact e
      | inr a =>
        obtain ⟨v,h⟩ := e
        obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp h
        change Domain allow b a at g
        change Domain allow b m
        exact ⟨by rw [← lower_length r]; exact g.1,l,next_valid v h⟩
  constructor
  · intro path
    have preserves {t} (p : (vm test allow).Steps s t) : good t → good s := by
      induction p with
      | single e => exact back e
      | tail _ e ih => exact fun g => ih (back e g)
    have shape {a z : Bound ⊕ Matrix} (p : (vm test allow).Steps a z) :
        ∃ m, a = .inr m := by
      induction p with
      | @single t e =>
        obtain ⟨_,e⟩ := e
        cases a with
        | inl => cases t <;> cases e
        | inr m => exact ⟨m,rfl⟩
      | tail _ _ ih => exact ih
    obtain ⟨m,rfl⟩ := shape path
    exact ⟨m,rfl,preserves path (show good (.inl b) from rfl)⟩
  · rintro ⟨m,rfl,h⟩
    exact .single ⟨0,h⟩

theorem pad_exec {test : Check} {allow : Nat → Nat → Prop} (k n : Nat) (x z : Matrix) :
    (vm test allow).exec (.inr (pad k x)) n (.inr z) ↔
    ∃ y, z = pad k y ∧ (vm test allow).exec (.inr x) n (.inr y) := by
  change Valid allow (pad k x) ∧ accepts test n (pad k x) z ↔ _
  rw [valid_pad]
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨y,rfl,h⟩ := pad_reflect e
    exact ⟨y,rfl,v,h⟩
  · rintro ⟨y,rfl,v,e⟩
    exact ⟨v,by rw [pad_iff test n k x y (lower_length ((Bool.and_eq_true _ _).mp e).2)]; exact e⟩

/-- Single active row i+1, all lower rows blank. -/
def single (i p x : Nat) : Matrix := List.replicate i none ++ [some (p,x)]

@[simp] theorem single_length (i p x : Nat) : (single i p x).length = i+1 := by
  simp [single]

@[simp] theorem single_live (i p x : Nat) : live (single i p x) := by
  simp [live,single]

theorem single_valid {allow : Nat → Nat → Prop} {i p : Nat} (x : Nat)
    (h : allow i p) : Valid allow (single i p x) := by
  intro j q b u
  by_cases l : j < i
  · simp [single,List.getElem?_append,l] at u
  have eq : j = i := by
    have le := (List.getElem?_eq_some_iff.mp u).choose
    rw [single_length] at le
    omega
  subst j
  simp [single] at u
  exact u.1 ▸ h

@[simp] theorem single_step (test : Check) (n i p x y : Nat) :
    accepts test n (single i p x) (single i p y) = test p y x n := by
  simp only [accepts,single_live,Bool.true_and]
  induction i with
  | zero => simp [single,allLower,lower]
  | succ i ih => simpa [single,List.replicate_succ,allLower,lower] using ih

theorem erase_others {i p x y n : Nat} {m : Matrix} {test : Check}
    (e : m[i]? = some (some (p,x))) (h : test p y x n) :
    accepts test n m (pad (m.length-(i+1)) (single i p y)) := by
  simp only [accepts,live_pad,single_live,Bool.true_and]
  induction i generalizing m with
  | zero =>
    cases m with
    | nil => simp at e
    | cons a m =>
      simp at e
      subst a
      suffices ∀ u : Matrix, allLower test n u (List.replicate u.length none) = true by
        simp [pad,single,allLower,lower,h,this]
      intro u
      induction u with
      | nil => rfl
      | cons b u ih => simp [allLower,lower,List.replicate_succ,ih]
  | succ i ih =>
    cases m with
    | nil => simp at e
    | cons a m =>
      have u := ih (m := m) e
      simp [pad,single,List.replicate_succ,allLower,lower] at u ⊢
      exact u

abbrev State := Bound ⊕ Matrix

def encode : State → Word
  | .inl (.finite k) => [1,k]
  | .inl .omega => [1]
  | .inr m => 0 :: write m

def decode : Word → Option State
  | [1,k] => some (.inl (.finite k))
  | [1] => some (.inl .omega)
  | 0 :: w => (read w).map Sum.inr
  | _ => none

@[simp] theorem decode_encode (s : State) : decode (encode s) = some s := by
  match s with
  | .inl .omega | .inl (.finite _) => rfl
  | .inr m => simp [encode,decode]

theorem encode_decode {u : Word} {s : State} (h : decode u = some s) : encode s = u := by
  unfold decode at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨m,p,rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (0 :: ·) (write_read p)
  · cases h

def words (test : Check) (allow : Nat → Nat → Prop) : VM Word Nat where
  exec u n v := ∃ s t, decode u = some s ∧ decode v = some t ∧ (vm test allow).exec s n t

theorem word_exec (test : Check) (allow : Nat → Nat → Prop) (s : State) (n : Nat) (v : Word) :
    (words test allow).exec (encode s) n v ↔
    ∃ t, (vm test allow).exec s n t ∧ encode t = v := by
  constructor
  · rintro ⟨a,b,e,f,h⟩
    rw [decode_encode] at e
    cases e; exact ⟨b,h,encode_decode f⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨s,t,decode_encode _,decode_encode _,h⟩

end Googology.Z.Uniform
