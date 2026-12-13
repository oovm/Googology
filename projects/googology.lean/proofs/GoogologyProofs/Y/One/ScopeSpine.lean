import GoogologyProofs.Y.One.ScopeBase

namespace Googology.Y.One.Scope
open Nest Ribbon

/-- At depth n the next delimiter is 1+2n. Fillers above it are shifted out of the way. -/
inductive Spine : ℕ → Word → Prop
  | root {v} : Positive v → Spine 0 v
  | step {n v w} : Spine n v → Positive w → Spine (n+1) (v ++ up (2*n) (bind w))

variable {n k : ℕ} {f : Word → Word} {v w p : Word}

theorem spine (t : Trail n f) (h : Positive w) : Spine n (f w) := by
  induction t generalizing w with
  | root => exact .root h
  | push t a ih =>
    dsimp only
    rw [trail_append t]
    exact .step (ih (positive a)) h

theorem up_pos (a : Positive v) (s : ℕ) : Positive (up s v) := by
  intro i l
  rw [up,List.length_map] at l
  have b := a i l
  simp [initial,List.getElem?_eq_getElem l] at b
  simp [initial,up,List.getElem?_eq_getElem l];omega

theorem Spine.pos (h : Spine n v) : Positive v := by
  induction h with
  | root a => exact a
  | step _ _ ih => exact append_positive ih (up_pos (Nest.positive (root_bind _)) _)

theorem skip {m : Layer} {j l z : ℕ} (prior : ∀ i, m.prior (i+1) = i)
    (base : 0 < m.value j ∧ m.value j < z)
    (high : ∀ i, j < i → i < j+1+l → z ≤ m.value i) :
    m.seek (j+1+l) z = some j := by
  induction l with
  | zero => rw [Nat.add_zero,Layer.seek,prior,dite_eq_left (by omega),ite_eq_left base]
  | succ l ih =>
    have a := high (j+1+l) (by omega) (by omega)
    rw [← Nat.add_assoc,Layer.seek,prior,dite_eq_left (by omega),ite_eq_right (by omega)]
    exact ih (fun i h b => high i h (by omega))

theorem upper_hit {m : Layer} {j i q : ℕ} (root : m.next.value j = 1)
    (e : m.parent i = some q) (gap : m.value i = m.value q + 2)
    (back : q = j ∨ (m.next.value q = 2 ∧ m.next.seek q 2 = some j)) :
    m.next.value i = 2 ∧ m.next.seek i 2 = some j := by
  have prior : m.next.prior i = q := by simp [Layer.next,e]
  refine ⟨by simp only [Layer.next,e,gap];omega,?_⟩
  rw [Layer.seek,prior,dite_eq_left (Layer.hit e).1]
  rcases back with rfl | ⟨b,c⟩
  · rw [root,ite_eq_left (by decide)]
  · rw [b,ite_eq_right (by decide)];exact c

theorem split (k n v w) :
    block k (v ++ up (2*n) (bind w)) =
      block k v ++ [k+4+2*n] ++ up (k+5+2*n) w := by
  rw [suffix,bind]
  simp only [up,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,List.append_assoc]
  have e : (fun i : ℕ => i+2+(k+2*n+3)) = (fun i => i+(k+5+2*n)) := by funext;omega
  rw [e,show 1+(k+2*n+3) = k+4+2*n by omega]

theorem locate {xs : Word} (a : Spine n v) (tail : Word) (eq : xs = p ++ block k v ++ tail)
    (root : (initial xs).next.value p.length = 1) :
    let m := initial xs
    ∃ q, q < (block k v).length ∧
      m.seek (p.length+(block k v).length) (k+4+2*n) = some (p.length+q) ∧
      m.value (p.length+q) = k+2+2*n ∧
      (q = 0 ∨ (m.next.value (p.length+q) = 2 ∧ m.next.seek (p.length+q) 2 = some p.length)) := by
  let m := initial xs
  induction a generalizing tail with
  | @root v h =>
    subst xs
    have r := Ribbon.rooted k h
    have pos := Tower.nonempty r
    have b : m.value p.length = k+2 := Tower.root_value r _ _
    have high (i) (l : p.length < i) (u : i < p.length+(block k v).length) :
        k+4 ≤ m.value i := by
      have g : i < (p ++ block k v).length := by rw [List.length_append];omega
      simp only [m,initial,List.getElem?_append_left g,List.getElem?_append_right l.le]
      exact tall k h _ (by omega) (by omega)
    obtain ⟨q,e,_,f⟩ := Ribbon.search (m := m) (fun _ => rfl) b high _ (k+4)
      (by omega) le_rfl le_rfl
    rw [f rfl] at e
    exact ⟨0,pos,e,b,.inl rfl⟩
  | @step n v w a h ih =>
    let z := k+4+2*n
    let l := (block k v).length
    let j := p.length+l
    let u := up (k+5+2*n) w
    have eq' : xs = p ++ block k v ++ [z] ++ u ++ tail := by
      rw [eq,split];simp only [List.append_assoc];rfl
    obtain ⟨q,g,e,b,c⟩ := ih ([z] ++ u ++ tail) (by rw [eq'];simp only [List.append_assoc])
    have mid : m.value j = z := by
      have len : (p ++ block k v).length = j := List.length_append
      rw [← len]
      have e' : xs = (p ++ block k v) ++ ([z] ++ u ++ tail) := by rw [eq'];simp only [List.append_assoc]
      simp only [m,e',initial,List.getElem?_append_right (le_refl _),Nat.sub_self];rfl
    have par : m.parent j = some (p.length+q) := by rw [Layer.parent,mid];exact e
    change m.value (p.length+q) = k+2+2*n at b
    have second := upper_hit (m := m) root par (by unfold z at mid;omega)
      (by rcases c with rfl | t;exact .inl rfl;exact .inr t)
    have sz : (block k (v ++ up (2*n) (bind w))).length = l+1+u.length := by
      rw [split,List.length_append,List.length_append];rfl
    have high (i) (lo : j < i) (hi : i < j+1+u.length) : k+4+2*(n+1) ≤ m.value i := by
      let pre := p ++ block k v ++ [z]
      have len : pre.length = j+1 := by simp [pre,j,l,Nat.add_assoc]
      have short : i < (pre ++ u).length := by rw [List.length_append,len];omega
      have ix : i-pre.length < w.length := by
        rw [show w.length = u.length by simp [u,up]];omega
      have x := h _ ix
      simp only [initial,List.getElem?_eq_getElem ix,Option.getD_some] at x
      have f : xs = pre ++ u ++ tail := eq'
      simp only [m,f,initial,List.getElem?_append_left short,List.getElem?_append_right (show pre.length ≤ i by omega)]
      simp only [u,up,List.getElem?_map,List.getElem?_eq_getElem ix,Option.map_some,Option.getD_some]
      omega
    refine ⟨l,by rw [sz];omega,?_,by change m.value j = _;rw [mid];unfold z;omega,.inr second⟩
    rw [sz,show p.length+(l+1+u.length) = j+1+u.length by unfold j;omega]
    exact skip (m := m) (fun _ => rfl) (by unfold z at mid;omega) high

end Googology.Y.One.Scope
