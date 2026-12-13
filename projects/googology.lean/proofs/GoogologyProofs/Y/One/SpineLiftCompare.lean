import GoogologyProofs.Y.One.SpineLiftChange

namespace Googology.Y.One.Spine

variable {w v z : Word} {n k j c : ℕ}

theorem Node.lift_compare (g : Node w) (l : Node v)
    (len : w.length = n+1) (len' : v.length = k+n+1)
    (plan : Profile w 0 1 0) (other : Profile v 0 1 0)
    (pair : Insert.Pair c k (initial w) (initial v)) (place : c ≤ n)
    (pw : z <+: w) (pv : z <+: v) (pos : 0 < z.length)
    (left : z.length ≤ n) (right : z.length < k+n)
    (le : (initial w).value z.length ≤ (initial v).value z.length) :
    (∀ i < z.length, digit w i = digit v i) ∧
    digit w z.length + (initial v).value z.length ≤
      digit v z.length + ((initial w).value z.length - (if z.length = n then 1 else 0)) := by
  have h := plan.zero_lift g
  have h' := other.zero_lift l
  rw [len,Nat.add_sub_cancel] at h
  rw [len',Nat.add_sub_cancel] at h'
  have bot := g.root_bottom len (plan.hit (legal g.std))
  have bot' := l.root_bottom len' (other.hit (legal l.std))
  obtain ⟨size,head⟩ := h.head_agree h' (anchored (legal g.std) len)
    (anchored (legal l.std) len') pair place
  constructor
  · intro i hi
    rw [g.lift_digit len h (by omega),l.lift_digit len' h' (by omega)]
    exact h.common h' bot bot' size head pw pv left right.le hi (Nat.zero_le _)
  rw [g.lift_digit len h left,l.lift_digit len' h' right.le]
  exact h.change h' bot bot' size head (legal g.std) pw pv pos left right le (Nat.zero_le _)

/-- The last digit is only lowered after its parent has been chosen. -/
theorem lowered_at {b y : ℕ} (form : w = v ++ [b+1]) (sub : z ++ [y] <+: v ++ [b]) :
    z <+: w ∧ z.length ≤ v.length ∧
    (initial w).value z.length = y + (if z.length = v.length then 1 else 0) := by
  have le : z.length ≤ v.length := by simpa using sub.length_le
  have vw : v <+: w := by rw [form];exact ⟨_,rfl⟩
  have part : z <+: v := shorter_prefix
    ((show z <+: z ++ [y] from ⟨_,rfl⟩).trans sub) ⟨_,rfl⟩ le
  refine ⟨part.trans vw,le,?_⟩
  rcases le.eq_or_lt with eq|lt
  · have same := sub.eq_of_length (by simp [eq])
    have val := List.singleton_inj.mp (List.append_inj same eq).2
    rw [eq,val,form]
    simp [initial]
  have e := (shorter_prefix sub (show v <+: v ++ [b] from ⟨_,rfl⟩) (by simp;omega)).trans vw
  rw [prefix_value_eq e (by simp),ite_eq_right lt.ne]
  simp [initial]

theorem Node.lift_bounds {p u s t : Word} {a b y d : ℕ}
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (plan : Profile (p ++ a :: v) 0 1 0) (other : Profile (p ++ u ++ a :: v) 0 1 0)
    (ap : 0 < a) (ins : ∀ x ∈ u, a ≤ x) (hi : ∀ x ∈ v, a ≤ x)
    (form : v = s ++ [b+1]) (old : t ++ [y] <+: u)
    (low : t ++ [d] <+: (a :: s) ++ [b]) (lt : d < y) (pos : 0 < t.length)
    : (∀ i < p.length+t.length, digit (p ++ a :: v) i = digit (p ++ u ++ a :: v) i) ∧
      digit (p ++ a :: v) (p.length+t.length) + y ≤
        digit (p ++ u ++ a :: v) (p.length+t.length) + d := by
  let n := (p ++ a :: s).length
  have short : p ++ a :: v = p ++ (a :: s) ++ [b+1] := by simp [form]
  have len : (p ++ a :: v).length = n+1 := by rw [short];simp [n,Nat.add_assoc]
  have len' : (p ++ u ++ a :: v).length = u.length+n+1 := by
    simp only [n,form,List.length_append,List.length_cons,List.length_nil];omega
  have sub : p ++ t ++ [d] <+: p ++ (a :: s) ++ [b] := by
    obtain ⟨r,e⟩ := low
    exact ⟨r,by simpa using congrArg (p ++ ·) e⟩
  obtain ⟨pw,left,val⟩ := lowered_at short sub
  have pv : p ++ t ++ [y] <+: p ++ u ++ a :: v := by
    obtain ⟨r,e⟩ := old
    exact ⟨r ++ a :: v,by simp [← e]⟩
  have big : (initial (p ++ u ++ a :: v)).value (p ++ t).length = y := by
    rw [prefix_value_eq pv (by simp)];simp [initial]
  have place : p.length ≤ n := by simp [n]
  have lenT := old.length_le
  rw [List.length_append,List.length_singleton] at lenT
  have right : (p ++ t).length < u.length+n := by rw [List.length_append];omega
  obtain ⟨common,gap⟩ := g.lift_compare l len len' plan other (Insert.weak_aligned p ap hi ins)
    place pw ((show p ++ t <+: p ++ t ++ [y] from ⟨_,rfl⟩).trans pv)
    (by simp;omega) left right (by rw [big,val];split <;> omega)
  rw [big,val] at gap
  change digit _ _ + y ≤ digit _ _ + (d + (if (p ++ t).length = n then 1 else 0) -
    (if (p ++ t).length = n then 1 else 0)) at gap
  rw [Nat.add_sub_cancel] at gap
  rw [List.length_append] at common gap
  exact ⟨common,gap⟩

theorem Node.lift_split {p u s t : Word} {a b y d : ℕ}
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (plan : Profile (p ++ a :: v) 0 1 0) (other : Profile (p ++ u ++ a :: v) 0 1 0)
    (ap : 0 < a) (ins : ∀ x ∈ u, a ≤ x) (hi : ∀ x ∈ v, a ≤ x)
    (form : v = s ++ [b+1]) (old : t ++ [y] <+: u)
    (low : t ++ [d] <+: (a :: s) ++ [b]) (lt : d < y) (pos : 0 < t.length)
    (early : ∀ i < j, digit (p ++ a :: v) i = digit (p ++ u ++ a :: v) i)
    (diff : digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j) :
    j = p.length+t.length ∧ digit (p ++ a :: v) j + y ≤ digit (p ++ u ++ a :: v) j + d := by
  obtain ⟨common,gap⟩ := g.lift_bounds l plan other ap ins hi form old low lt pos
  have eq : j = p.length+t.length := by
    apply le_antisymm
    · by_contra! h
      rw [early _ h] at gap
      omega
    exact le_of_not_gt fun h => diff (common _ h)
  exact ⟨eq,by rw [eq];exact gap⟩

end Googology.Y.One.Spine
