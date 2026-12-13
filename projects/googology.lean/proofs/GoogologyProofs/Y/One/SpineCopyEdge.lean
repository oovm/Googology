import GoogologyProofs.Y.One.SpineRiseTest

namespace Googology.Y.One.Spine
open BM4

variable {s : Tape} {m : Layer} {n j i r d h : ℕ}

/-- The head of any completed splice bounds all later bottom parents. -/
theorem after_splice_at (len : s.length = n+1) (ht : (cell s n).height = r+1)
    (root : (cell s n).parent r = j) (lt : j < n) (up : 0 < r)
    (edge : ∀ a, j < a → a ≤ n → Within j (cell s a) a)
    (lo : n+h*(n-j) < i) (hi : i < n+d*(n-j)) :
    Within (n+h*(n-j)) (cell (BM4.expand s d) i) i := by
  induction h generalizing s n j d with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at lo ⊢
    exact after_splice len ht root lt up edge lo hi
  | succ h ih =>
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
      have width : n+v-n = n-j := by omega
      have id : n+(h+1)*(n-j) = n+v+h*(n+v-n) := by rw [width,Nat.succ_mul];omega
      rw [id] at lo ⊢
      apply ih (by simp [g,BM4.insert,v]) z p (by omega) next lo
      rw [width]
      rw [Nat.succ_mul] at hi
      omega

theorem Bottom.after_lift_at (g : Bottom m j n) (lt : j < n) (lo : n+h*(n-j) < i) :
    Within (n+h*(n-j)) (lifted m n j i) i := by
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
  have weaken {a : ℕ} {c : Column} (edge : Within (j+a) c i) (le : (h+1)*v ≤ a) : Within (n+h*(n-j)) c i :=
    by
      rw [Nat.succ_mul] at le
      exact ⟨edge.1,le_trans (by unfold v at le;omega) edge.2.1,edge.2.2⟩
  simp only [lifted,ite_eq_right b]
  split
  next eq =>
    change x = j at eq
    rw [eq,Nat.succ_mul] at span
    have id : n+k*v = i := by omega
    have hk : h < k := by
      by_contra! le
      have le' := Nat.mul_le_mul_right v le
      change n+h*v < i at lo
      omega
    have edge := (g lt le_rfl).translate_stretch (k*v) (m.col j).height
      (k*((m.col n).height-(m.col j).height))
    rw [id] at edge
    exact weaken edge (Nat.mul_le_mul_right v hk)
  next ne =>
    change x ≠ j at ne
    have hk : h ≤ k := by
      by_contra! lt'
      have le : (k+1)*v ≤ h*v := Nat.mul_le_mul_right v lt'
      change n+h*v < i at lo
      omega
    have edge := (g (by omega : j < x) ux.le).translate_stretch ((k+1)*v) (m.col j).height
      (if ascends m (m.col j).height j x then (k+1)*((m.col n).height-(m.col j).height) else 0)
    rw [← span] at edge
    exact weaken edge (Nat.mul_le_mul_right v (Nat.succ_le_succ hk))

end Googology.Y.One.Spine
