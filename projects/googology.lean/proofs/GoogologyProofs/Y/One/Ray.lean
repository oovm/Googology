import GoogologyProofs.Y.One.TowerLimit

namespace Googology.Y.One.Ray

variable {m : Layer} {p i h δ : ℕ}

theorem column (links : ∀ r, r < h → (m.atRow r).parent i = some p)
    (stop : (m.atRow h).parent i = none) :
    (m.col i).height = h ∧ ∀ r, r < h → (m.col i).parent r = p := by
  induction h generalizing m with
  | zero =>
    change m.parent i = none at stop
    unfold Layer.col
    rw [Layer.climb,stop]
    exact ⟨rfl,fun _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ h ih =>
    have e : m.parent i = some p := links 0 (by omega)
    have t (r) : m.atRow (r+1) = m.next.atRow r := Function.iterate_succ_apply _ _ _
    obtain ⟨ht,b⟩ := ih (m := m.next) (fun r l => by rw [← t];exact links _ (by omega))
      (by rw [← t];exact stop)
    unfold Layer.col at ht b ⊢
    rw [Layer.climb,e]
    refine ⟨congrArg Nat.succ ht,fun r l => ?_⟩
    cases r with
    | zero => rfl
    | succ r => exact b r (by omega)

/-- The reference column halves on each row. An excess on the new
column survives every subtraction and stops at its summit. -/
theorem climb (base : ∀ r, r ≤ h → (m.atRow r).value p = 2^(h-r))
    (edge : m.parent i = some p) (tip : m.value i = 2^(h+1)+δ) :
    (m.col i).height = h+1 ∧ m.roof i = 1+δ ∧
      (∀ r, r < h+1 → (m.col i).parent r = p) ∧
      ∀ r, r ≤ h+1 → (m.atRow r).value i = 2^(h+1-r)+δ := by
  have lt := (Layer.hit edge).1
  have step (r) : m.atRow (r+1) = (m.atRow r).next := Function.iterate_succ_apply' _ _ _
  have both (r) (l : r ≤ h+1) : (m.atRow r).value i = 2^(h+1-r)+δ ∧
      (r ≤ h → (m.atRow r).parent i = some p) := by
    induction r with
    | zero => exact ⟨tip,fun _ => edge⟩
    | succ r ih =>
      obtain ⟨f,g⟩ := ih (by omega)
      have e := g (by omega)
      have u : (m.atRow (r+1)).value i = 2^(h+1-(r+1))+δ := by
        rw [step]
        simp only [Layer.next,e,f,base r (by omega)]
        rw [show h+1-r = h-r+1 by omega,Nat.pow_succ,show h+1-(r+1) = h-r by omega]
        omega
      refine ⟨u,fun b => ?_⟩
      have prior : (m.atRow (r+1)).prior i = p := by rw [step];simp [Layer.next,e]
      rw [Layer.parent,Layer.seek,prior,dite_eq_left lt,u,base _ b,ite_eq_left]
      rw [show h+1-(r+1) = h-(r+1)+1 by omega,Nat.pow_succ]
      have pos : 0 < 2^(h-(r+1)) := Nat.pow_pos (by decide)
      omega
  have last : (m.atRow (h+1)).parent i = none := by
    have e := (both h (by omega)).2 le_rfl
    have one : (m.atRow h).value p = 1 := by simpa using base h le_rfl
    have z := Layer.stop one.le
    have prior : (m.atRow (h+1)).prior i = p := by rw [step];simp [Layer.next,e]
    have blank : (m.atRow (h+1)).value p = 0 := by rw [step];simp [Layer.next,z]
    have endAt : (m.atRow (h+1)).prior p = p := by rw [step];simp [Layer.next,z]
    rw [Layer.parent,Layer.seek,prior,dite_eq_left lt,blank,ite_eq_right (by omega),
      Layer.seek,endAt,dite_eq_right (lt_irrefl _)]
  obtain ⟨ht,b⟩ := column (fun r l => (both r l.le).2 (by omega)) last
  refine ⟨ht,?_,b,fun r l => (both r l).1⟩
  rw [← m.cap,ht,(both _ le_rfl).1,Nat.sub_self,pow_zero]

def layer (d : ℕ) := initial (Cross.branch d)

theorem digits {k d : ℕ} (l : k ≤ d) :
    (layer d).value (k*2) = 2^k ∧ (layer d).value (k*2+1) = 2^(k+1)+1 := by
  have a : k*2 < 2+d*2 := by omega
  have b : k*2+1 < 2+d*2 := by omega
  simp [layer,initial,Cross.branch,a,b,Cross.digit,
    show (k*2+1)/2 = k by omega]

theorem spine {k d : ℕ} (l : k ≤ d) :
    ((layer d).col (k*2)).height = k ∧ (layer d).roof (k*2) = 1 ∧
      ∀ r, r ≤ k → ((layer d).atRow r).value (k*2) = 2^(k-r) := by
  induction k with
  | zero =>
    have b : (layer d).value 0 = 1 := (digits (Nat.zero_le d)).1
    unfold Layer.col Layer.roof
    rw [Layer.climb,Layer.stop b.le]
    exact ⟨rfl,b,fun r h => by rw [show r = 0 by omega];exact b⟩
  | succ k ih =>
    have v := digits (show k ≤ d by omega)
    have t := (digits l).1
    have a : (layer d).prior ((k+1)*2) = k*2+1 := by change (k+1)*2-1 = _;omega
    have b : (layer d).prior (k*2+1) = k*2 := rfl
    have z : 0 < 2^k := Nat.pow_pos (by decide)
    have e : (layer d).parent ((k+1)*2) = some (k*2) := by
      rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),v.2,t,ite_eq_right (by omega),
        Layer.seek,b,dite_eq_left (by omega),v.1,Nat.pow_succ,ite_eq_left (by omega)]
    obtain ⟨u,c,_,f⟩ := climb (δ := 0) (ih (by omega)).2.2 e t
    exact ⟨u,c,f⟩

theorem tip (d : ℕ) :
    ((layer d).col (d*2+1)).height = d+1 ∧ (layer d).roof (d*2+1) = 2 ∧
      ∀ r, r < d+1 → ((layer d).col (d*2+1)).parent r = d*2 := by
  obtain ⟨u,t⟩ := digits (le_refl d)
  have a : (layer d).prior (d*2+1) = d*2 := rfl
  have z : 0 < 2^d := Nat.pow_pos (by decide)
  have e : (layer d).parent (d*2+1) = some (d*2) := by
    rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),u,t,Nat.pow_succ,ite_eq_left (by omega)]
  obtain ⟨h,c,b,_⟩ := climb (δ := 1) (spine (le_refl d)).2.2 e t
  exact ⟨h,c,b⟩

end Googology.Y.One.Ray
