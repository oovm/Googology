import GoogologyProofs.Y.One.SpineDriftTest

namespace Googology.Y.One.Spine
open BM4

variable {s : Tape} {m : Layer} {c : Column} {n j i r w d : ℕ}

/-- Shifting an internal bottom edge moves both its endpoints. -/
theorem Within.translate (e : Within j c i) (w : ℕ) :
    Within (j+w) (shift j w c) (i+w) := by
  obtain ⟨h,l,u⟩ := e
  simp only [Within,shift,bump,ite_eq_right (not_lt.mpr l)]
  omega

theorem Within.translate_stretch (e : Within j c i) (w r x : ℕ) :
    Within (j+w) (stretch c j w r x) (i+w) := by
  obtain ⟨h,l,u⟩ := e
  have z : (if 0 < r then 0 else max r (0-x)) = 0 := by split <;> omega
  simp only [Within,stretch,z,bump,ite_eq_right (not_lt.mpr l)]
  omega

/-- After the first insertion the relocated tip points to the new
head. Only the higher-row splice keeps a bottom edge at later heads. -/
theorem after_splice (len : s.length = n+1) (ht : (cell s n).height = r+1)
    (root : (cell s n).parent r = j) (lt : j < n) (up : 0 < r)
    (edge : ∀ a, j < a → a ≤ n → Within j (cell s a) a)
    (lo : n < i) (hi : i < n+d*(n-j)) : Within n (cell (BM4.expand s d) i) i := by
  cases d with
  | zero => simp at hi;omega
  | succ d =>
    let v := n-j
    have g : grow s = BM4.insert s n j r := by simp [grow,len,ht,root]
    have next (a : ℕ) (l : n < a) (h : a ≤ n+v) :
        Within n (cell (grow s) a) a := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      have t := (edge (a-v) (by omega) (by omega)).translate v
      rwa [Nat.sub_add_cancel (by omega : v ≤ a),show j+v = n by omega] at t
    have last : cell (grow s) (n+v) = shift j v (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [v]
    have z : (cell (grow s) (n+v)).height = r+1 := by rw [last];exact ht
    have p : (cell (grow s) (n+v)).parent r = n := by
      rw [last];simp [shift,root,bump,v,Nat.add_sub_of_le lt.le]
    rw [BM4.expand,Function.iterate_succ_apply]
    apply within_expand (by simp [g,BM4.insert,v]) z p (by omega) le_rfl (.inl up) next d lo
    rw [show n+v-n = n-j by omega]
    rw [Nat.succ_mul] at hi
    omega

/-- The first rebuilt head is the old tip. All later heads and
interior columns have their bottom parent in the new suffix. -/
theorem Bottom.after_lift (g : Bottom m j n) (lt : j < n) (lo : n < i) :
    Within n (lifted m n j i) i := by
  let x := origin n j i
  let v := n-j
  let k := (i-n)/v
  have b : ¬ i < n := by omega
  have lx : j ≤ x := by simp [x,origin,b]
  have ux : x < n := origin_lt lt i
  have span : i = x + (k+1)*v := by
    have e := Nat.mod_add_div (i-n) v
    rw [Nat.mul_comm] at e
    unfold x origin
    rw [ite_eq_right b,Nat.succ_mul]
    change i = j + (i-n)%v + ((i-n)/v*v + v)
    omega
  have weaken {a : ℕ} {c : Column} (h : Within (j+a) c i) (le : v ≤ a) : Within n c i :=
    ⟨h.1,le_trans (by omega) h.2.1,h.2.2⟩
  simp only [lifted,ite_eq_right b]
  split
  next eq =>
    change x = j at eq
    rw [eq,Nat.succ_mul] at span
    have id : n+k*v = i := by omega
    have pos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,zero_mul,Nat.add_zero] at id
      exact lo.ne id
    have h := (g lt le_rfl).translate_stretch (k*v) (m.col j).height
      (k*((m.col n).height-(m.col j).height))
    rw [id] at h
    exact weaken h (Nat.le_mul_of_pos_left _ pos)
  next ne =>
    change x ≠ j at ne
    have h := (g (by omega : j < x) ux.le).translate_stretch ((k+1)*v) (m.col j).height
      (if ascends m (m.col j).height j x then (k+1)*((m.col n).height-(m.col j).height) else 0)
    rw [← span] at h
    exact weaken h (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Googology.Y.One.Spine
