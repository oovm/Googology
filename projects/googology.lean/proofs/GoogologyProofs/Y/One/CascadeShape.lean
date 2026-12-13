import GoogologyProofs.Y.One.CascadeRead

namespace Googology.Y.One.Cascade

def source (k n : ℕ) := initial (Ray.branch k n)

theorem powers {i n : ℕ} (k) (l : i ≤ n) :
    (source k n).value (k*2+i) = 2^(k+i) := by
  have e : (Ray.front k).length = k*2 := by simp [Ray.front]
  simp [source,initial,Ray.branch,e,show i < n+1 by omega]

theorem digits (n) {k d : ℕ} (l : k ≤ d) :
    (source d n).value (k*2) = 2^k ∧ (k < d → (source d n).value (k*2+1) = 2^(k+1)+1) := by
  have eq (i) (a : i < d*2) : (source d n).value i = (Ray.layer d).value i := by
    have b : i < (Ray.front d).length := by simp [Ray.front,a]
    simp only [source,Ray.layer,initial,Ray.branch,Ray.split d,List.getElem?_append_left b]
  refine ⟨?_,fun h => (eq _ (by omega)).trans (Ray.digits l).2⟩
  rcases l.lt_or_eq with h | rfl
  · exact (eq _ (by omega)).trans (Ray.digits l).1
  · exact powers k (Nat.zero_le n)

theorem spine {k d n : ℕ} (l : k ≤ d) :
    ((source d n).col (k*2)).height = k ∧ (source d n).roof (k*2) = 1 ∧
      ∀ r, r ≤ k → ((source d n).atRow r).value (k*2) = 2^(k-r) := by
  induction k with
  | zero =>
    have b : (source d n).value 0 = 1 := (digits n (Nat.zero_le d)).1
    unfold Layer.col Layer.roof
    rw [Layer.climb,Layer.stop b.le]
    exact ⟨rfl,b,fun r h => by rw [show r = 0 by omega];exact b⟩
  | succ k ih =>
    have v := digits n (show k ≤ d by omega)
    have t := (digits n l).1
    have a : (source d n).prior ((k+1)*2) = k*2+1 := by change (k+1)*2-1 = _;omega
    have b : (source d n).prior (k*2+1) = k*2 := rfl
    have z : 0 < 2^k := Nat.pow_pos (by decide)
    have e : (source d n).parent ((k+1)*2) = some (k*2) := by
      rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),v.2 (by omega),t,ite_eq_right (by omega),
        Layer.seek,b,dite_eq_left (by omega),v.1,Nat.pow_succ,ite_eq_left (by omega)]
    obtain ⟨u,c,_,f⟩ := Ray.climb (δ := 0) (ih (by omega)).2.2 e t
    exact ⟨u,c,f⟩

theorem profile (k n i : ℕ) (l : i ≤ n) :
    ((source k n).col (k*2+i)).height = k+i ∧ (source k n).roof (k*2+i) = 1 ∧
      ∀ r, r ≤ k+i → ((source k n).atRow r).value (k*2+i) = 2^(k+i-r) := by
  induction i with
  | zero => exact spine (le_refl k)
  | succ i ih =>
    have a : (source k n).prior (k*2+(i+1)) = k*2+i := rfl
    have e : (source k n).parent (k*2+(i+1)) = some (k*2+i) := by
      have z : 0 < 2^(k+i) := Nat.pow_pos (by decide)
      rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),powers k (by omega : i ≤ n),
        powers k l,← Nat.add_assoc k i 1,Nat.pow_succ,ite_eq_left (by omega)]
    obtain ⟨u,c,_,f⟩ := Ray.climb (δ := 0) (ih (by omega)).2.2 e (powers k l)
    exact ⟨u,c,f⟩

theorem shape (k n) : Shape (source k (n+1)) (k*2+n) (k+n) := by
  have a : (source k (n+1)).prior (k*2+n+1) = k*2+n := rfl
  have e : (source k (n+1)).parent (k*2+n+1) = some (k*2+n) := by
    have z : 0 < 2^(k+n) := Nat.pow_pos (by decide)
    rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),powers k (Nat.le_succ n),
      Nat.add_assoc _ n 1,powers k (le_refl _),← Nat.add_assoc k n 1,Nat.pow_succ,ite_eq_left (by omega)]
  obtain ⟨b,c,r⟩ := profile k (n+1) n (by omega)
  obtain ⟨ht,top,par,_⟩ := Ray.climb (δ := 0) r e (powers k (le_refl _))
  exact ⟨b,c,r,ht,top,par⟩

end Googology.Y.One.Cascade
