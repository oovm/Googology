import GoogologyProofs.Y.One.SlopeQuadratic

namespace Googology.Y.One.Track
open Nest Ribbon Pitch

/-- The first entry is z. The other entries may equal the next delimiter. -/
structure Start (t z : ℕ) (v : Word) : Prop where
  size : 0 < v.length
  first : v[0]?.getD 1 = z
  tall : ∀ i, 0 < i → i < v.length → z+t ≤ v[i]?.getD 1

/-- r is the total rise to the next delimiter; b is only its last gap. -/
inductive Path (t z : ℕ) : ℕ → ℕ → Word → Prop
  | base {v} : Start t z v → Path t z t t v
  | add {r b v w c} : Path t z r b v → t ≤ c → Positive w →
      Path t z (r+c) c (v ++ Slope.strip (z+r) (c-1) w)

variable {v w p : Word} {r b t z : ℕ}

theorem bounds (a : Path t z r b v) : t ≤ b ∧ b ≤ r := by
  cases a with
  | base => exact ⟨le_rfl,le_rfl⟩
  | add _ h _ => exact ⟨h,by omega⟩

theorem initial_segment (a : Path t z r b v) : Start t z v := by
  induction a with
  | base h => exact h
  | @add r b v w c a g _ ih =>
    obtain ⟨n,x,h⟩ := ih
    obtain ⟨f,l⟩ := bounds a
    refine ⟨by simp;omega,by rw [List.getElem?_append_left n,x],fun i u hi => ?_⟩
    by_cases e : i < v.length
    · rw [List.getElem?_append_left e];exact h i u e
    rw [List.getElem?_append_right (by omega)]
    rw [List.length_append] at hi
    simp only [Slope.strip,List.length_append,List.length_singleton,up,List.length_map] at hi
    cases eq : i-v.length with
    | zero => change z+t ≤ z+r;omega
    | succ j =>
      have l' : j < w.length := by omega
      simp [Slope.strip,up,List.getElem?_eq_getElem l'];omega

theorem root (h : Start t z v) (p tail : Word) :
    (initial (p ++ v ++ tail)).value p.length = z := by
  have u : p.length < (p ++ v).length := by simp [h.size]
  simp only [initial,List.getElem?_append_left u,List.getElem?_append_right le_rfl,Nat.sub_self,h.first]

theorem inner (h : Start t z v) (p tail : Word) (i)
    (l : p.length < i) (g : i < p.length+v.length) :
    z+t ≤ (initial (p ++ v ++ tail)).value i := by
  have u : i < (p ++ v).length := by rw [List.length_append];exact g
  simp only [initial,List.getElem?_append_left u,List.getElem?_append_right l.le]
  exact h.tall _ (by omega) (by omega)

theorem back {m : Layer} {j i q : ℕ} (pos : 2 ≤ t) (u : m.next.value j + 1 = t)
    (e : m.parent i = some q) (gap : m.value i = m.value q + b)
    (prev : q = j ∨ (t ≤ m.next.value q ∧ m.next.seek q t = some j)) :
    m.next.value i = b ∧ m.next.seek i t = some j := by
  have prior : m.next.prior i = q := by simp [Layer.next,e]
  refine ⟨by simp only [Layer.next,e,gap];omega,?_⟩
  rw [Layer.seek,prior,dite_eq_left (Layer.hit e).1]
  rcases prev with rfl | ⟨_,c⟩
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)];exact c

theorem locate {xs : Word} (a : Path t z r b v) (hz : 2 ≤ z) (ht : 2 ≤ t)
    (tail : Word) (eq : xs = p ++ v ++ tail) (u : (initial xs).next.value p.length + 1 = t) :
    let m := initial xs
    ∃ q, q < v.length ∧ m.seek (p.length+v.length) (z+r) = some (p.length+q) ∧
      m.value (p.length+q) + b = z+r ∧
      (p.length+q = p.length ∨
        (t ≤ m.next.value (p.length+q) ∧ m.next.seek (p.length+q) t = some p.length)) := by
  let m := initial xs
  induction a generalizing tail with
  | @base v h =>
    subst xs
    have first : m.value p.length = z := root h p tail
    refine ⟨0,h.size,?_,by rw [Nat.add_zero,first],.inl rfl⟩
    have hi := inner h p tail
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h.size
    rw [e,← Nat.add_assoc] at hi ⊢
    exact Scope.skip (m := m) (fun _ => rfl) (by omega) hi
  | @add r b v w c a g h ih =>
    let v' := Slope.strip (z+r) (c-1) w
    let j := (p ++ v).length
    have eq' : xs = p ++ v ++ v' ++ tail := by rw [eq,← List.append_assoc]
    obtain ⟨q,_,e,l,prev⟩ := ih (v' ++ tail) (by rw [eq',List.append_assoc])
    have mid : m.value j = z+r := by rw [show m = initial (p ++ v ++ v' ++ tail) by rw [← eq']];exact Slope.base _ _ _ _ _
    have par : m.parent j = some (p.length+q) := by rw [Layer.parent,mid,show j = _ from List.length_append];exact e
    obtain ⟨lo,_⟩ := bounds a
    obtain ⟨d,f⟩ := back ht u par (mid.trans l.symm) prev
    have len : p.length+v.length = j := List.length_append.symm
    refine ⟨v.length,by simp [Slope.strip],?_,by rw [len,mid];omega,?_⟩
    · have hi := Slope.high (p ++ v) (z+r) (c-1) h tail
      have a' : 0 < v'.length := by simp [v',Slope.strip]
      obtain ⟨n,e'⟩ := Nat.exists_eq_add_of_le a'
      change ∀ i, j < i → i < j+v'.length → _ at hi
      rw [e',← Nat.add_assoc] at hi
      rw [List.length_append,← Nat.add_assoc,len,e',← Nat.add_assoc]
      apply Scope.skip (m := m) (fun _ => rfl) (by omega)
      intro i x y
      have k : z+r+(c-1)+1 ≤ m.value i := by unfold m;rw [eq'];exact hi _ x y
      omega
    · rw [len];exact .inr ⟨lo.trans_eq d.symm,f⟩

theorem frame (a : Path t z r t v) (hz : 2 ≤ z) (ht : 2 ≤ t)
    (u : (initial (p ++ v ++ [z+r])).next.value p.length + 1 = t) :
    ∃ q, Pitch.Frame (initial (p ++ v ++ [z+r])) p.length v.length q (r-1) := by
  let m := initial (p ++ v ++ [z+r])
  let j := p.length
  have val : m.value j = z := root (initial_segment a) _ _
  have tip : m.value (j+v.length) = z+r := by
    rw [show j+v.length = (p ++ v).length from List.length_append.symm];simp [m,initial]
  obtain ⟨q,l,e,b,c⟩ := locate (p := p) a hz ht [z+r] rfl u
  change m.value (j+q) + t = z+r at b
  have par : m.parent (j+v.length) = some (j+q) := by rw [Layer.parent,tip];exact e
  obtain ⟨d,g⟩ := back ht u par (tip.trans b.symm) c
  have upper : m.next.parent (j+v.length) = some j := by rw [Layer.parent,d];exact g
  change m.next.value j + 1 = t at u
  obtain ⟨height,prev,cap⟩ := Period.tip upper (by rw [d,Nat.add_comm 1,u])
  have col : (m.col (j+v.length)).height = 2 ∧ (m.col (j+v.length)).parent 0 = j+q ∧
      (m.col (j+v.length)).parent 1 = j ∧ m.roof (j+v.length) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,par];exact ⟨congrArg Nat.succ height,rfl,prev,cap⟩
  have live : 0 < (m.col j).height := by
    unfold Layer.col
    rw [Layer.climb]
    cases h : m.parent j with
    | none => simp [Layer.next,h] at u;omega
    | some => exact Nat.succ_pos _
  refine ⟨q,l,live,col.1,col.2.1,col.2.2.1,col.2.2.2,?_,?_⟩
  · change m.value (j+q)+m.next.value j = m.value j+(r-1)
    rw [val]
    have size := (bounds a).2
    omega
  have high (i) (lo : j < i) (hi : i < j+v.length) : z-2+4 ≤ m.value i :=
    le_trans (by omega : z-2+4 ≤ z+t) (inner (initial_segment a) _ _ i lo hi)
  intro i lo hi
  obtain ⟨k,h,ge,_⟩ := Ribbon.search (m := m) (fun _ => rfl)
    (show m.value j = z-2+2 by omega) high i _ lo hi.le (high _ lo hi)
  unfold Layer.col
  rw [Layer.climb,show m.parent i = some k from h];exact ⟨Nat.succ_pos _,ge⟩

theorem expand (a : Path t z r t v) (hz : 2 ≤ z) (ht : 2 ≤ t)
    (u : (initial (p ++ v ++ [z+r])).next.value p.length + 1 = t)
    (hw : Sequence.Legal (p ++ v ++ [z+r])) (d) :
    instruction (p ++ v ++ [z+r]) d = some (p ++ chunks v (r-1) d) :=
  Pitch.instruction_eq (frame a hz ht u).choose_spec (by omega) hw d

end Googology.Y.One.Track
