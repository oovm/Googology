module
public import GoogologyProofs.GrahamCube.Cells

/-! Count signed differences up to reversal. Diagonal entries of a colouring
are reset once, so they need no bits at any stage. -/
@[expose] public section
noncomputable section
namespace GoogologyProofs.GrahamCube.Grid.Tail
open Fintype
variable {k l n : Nat}

abbrev Key (k l : Nat) := (Fin k → Option Bool) × Vertex l × Vertex l

def rev (t : Key k l) : Key k l := (fun i => (t.1 i).map Bool.not,t.2.2,t.2.1)

theorem twice (t : Key k l) : rev (rev t) = t := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [rev]
  cases t.1 i <;> simp

private theorem fixed (t : Key k l) (e : rev t = t) : t.1 = (fun _ => none) ∧ t.2.1 = t.2.2 := by
  refine ⟨funext fun i => ?_,congrArg (fun s => s.2.2) e⟩
  have h := congrFun (congrArg Prod.fst e) i
  change (t.1 i).map Bool.not = t.1 i at h
  cases u : t.1 i with
  | none => rfl
  | some b => cases b <;> simp [u] at h

def number (t : Key k l) := Fintype.equivFin (Key k l) t
abbrev Dir (k l : Nat) := {t : Key k l // number t < number (rev t)}

private theorem fix_card : card {t : Key k l // rev t = t} = 2^l := by
  let f : Vertex l → {t : Key k l // rev t = t} := fun p => ⟨(fun _ => none,p,p),rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h; exact congrArg (fun d => d.val.2.1) h
    · rintro ⟨⟨a,p,q⟩,h⟩
      obtain ⟨e,g⟩ := fixed (a,p,q) h
      change p = q at g
      change a = _ at e
      subst a q
      exact ⟨p,rfl⟩
  rw [← card_congr (Equiv.ofBijective f bij)]
  simp only [Vertex,card_fun,card_bool,card_fin]

private def flip (d : Dir k l) : {t : Key k l // rev t ≠ t} :=
  ⟨rev d.val,by rw [twice]; exact fun h => (ne_of_lt d.2) (congrArg number h)⟩

private def orient : Bool × Dir k l → {t : Key k l // rev t ≠ t}
  | (false,d) => ⟨d.val,fun h => (ne_of_lt d.2) (congrArg number h.symm)⟩
  | (true,d) => flip d

private theorem orient_bij : Function.Bijective (orient (k := k) (l := l)) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    have h := congrArg Subtype.val e
    have ne (s t : Dir k l) (eq : s.val = rev t.val) : False := by
      have u := s.2
      rw [eq,twice] at u
      exact (not_lt_of_ge t.2.le) u
    cases a <;> cases b
    · exact Prod.ext rfl (Subtype.ext h)
    · exact False.elim (ne x y h)
    · exact False.elim (ne y x h.symm)
    · have hh : rev x.val = rev y.val := h
      exact Prod.ext rfl (Subtype.ext (by simpa only [twice] using congrArg rev hh))
  · rintro ⟨t,ht⟩
    rcases lt_trichotomy (number t) (number (rev t)) with e|e|e
    · exact ⟨(false,⟨t,e⟩),rfl⟩
    · exact False.elim (ht ((equivFin _).injective e.symm))
    · exact ⟨(true,⟨rev t,by rw [twice]; exact e⟩),Subtype.ext (twice t)⟩

def H (k l : Nat) := (3^k * 4^l - 2^l)/2

theorem dir_card (k l : Nat) : card (Dir k l) = H k l := by
  have h := card_congr (Equiv.ofBijective _ (orient_bij (k := k) (l := l)))
  rw [card_prod,card_bool,card_subtype_compl (fun t : Key k l => rev t = t), fix_card] at h
  simp only [Key,Vertex,card_prod,card_fun,card_fin,card_option,card_bool] at h
  rw [← Nat.mul_pow] at h
  change 2 * card (Dir k l) = 3^k*4^l-2^l at h
  unfold H
  omega


abbrev Delta (k : Nat) := Fin k → Option Bool

def diff (x y : Vertex k) : Delta k := fun i => if x i = y i then none else some (x i)
def lhs (d : Delta k) : Vertex k := fun i => d i == some true
def rhs (d : Delta k) : Vertex k := fun i => d i == some false

theorem canonical (x y : Vertex k) : Same x y (lhs (diff x y)) (rhs (diff x y)) := by
  intro i
  unfold lhs rhs diff
  cases x i <;> cases y i <;> decide

variable {c : Coloring n}

def read (c : Coloring n) (a : Vertex k → Vertex l → Vertex n) (t : Key k l) :=
  c (a (lhs t.1) t.2.1) (a (rhs t.1) t.2.2)

theorem reverse_read (sym : Undirected c) (a : Vertex k → Vertex l → Vertex n) (t : Key k l) :
    read c a (rev t) = read c a t := by
  have u : lhs (rev t).1 = rhs t.1 := by
    funext i
    simp only [lhs,rhs,rev]
    cases t.1 i with
    | none => rfl
    | some b => cases b <;> rfl
  have v : rhs (rev t).1 = lhs t.1 := by
    funext i
    simp only [lhs,rhs,rev]
    cases t.1 i with
    | none => rfl
    | some b => cases b <;> rfl
  unfold read
  rw [u,v]
  exact sym _ _

def Record (c : Coloring n) (a : Vertex k → Vertex l → Vertex n) : Dir k l → Bool :=
  fun d => read c a d.val

theorem read_eq (sym : Undirected c) (loops : ∀ x, c x x = false)
    {a b : Vertex k → Vertex l → Vertex n} (h : Record c a = Record c b) (t : Key k l) :
    read c a t = read c b t := by
  by_cases e : rev t = t
  · obtain ⟨u,v⟩ := fixed t e
    have z : lhs t.1 = rhs t.1 := by rw [u]; rfl
    unfold read
    rw [z,v,loops,loops]
  obtain ⟨⟨s,d⟩,eq⟩ := orient_bij.2 ⟨t,e⟩
  have et := congrArg Subtype.val eq
  cases s
  · change d.val = t at et
    rw [← et]; exact congrFun h d
  · change rev d.val = t at et
    rw [← et,reverse_read sym,reverse_read sym]; exact congrFun h d

end GoogologyProofs.GrahamCube.Grid.Tail
