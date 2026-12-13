import GoogologyProofs.Y.One.SpineSiblingRead

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {o : Output} {n q i j r : ℕ}

theorem integrate_edge {s : Tape} {f : ℕ → ℕ}
    (pos : ∀ k, k < s.length → 0 < f k) (hi : i < s.length)
    (live : 0 < (cell s i).height) (edge : (cell s i).parent 0 = j) (lt : j < i) :
    integrate s f j 0 < integrate s f i 0 := by
  rw [integrate.eq_1 s f i 0,dite_eq_left ⟨live,by omega⟩,edge]
  exact Nat.lt_add_of_pos_left (One.positive pos hi 1)

/-- The bottom parent of a non-head column inside the first copy
is the translated bottom parent, even when rows were inserted. -/
theorem copy_edge (anc : Anchored m n) (active : 1 < m.value n)
    (run : resolve m n 1 = some o)
    (left : o.root ≤ j) (right : i < n) (live : 0 < (m.col i).height)
    (edge : (m.col i).parent 0 = j) :
    o.value (j+(n-o.root)) < o.value (i+(n-o.root)) := by
  have back : j < i := edge ▸ m.backward i 0 live
  have ht := anc.active le_rfl active
  rw [resolve,dite_eq_left ht] at run
  split at run
  next one =>
    obtain rfl := Option.some.inj run
    let r := (m.col n).height-1
    let q := (m.col n).parent r
    have small : q ≤ j := left
    have high : (m.col n).height = r+1 := by unfold r;omega
    let s := BM4.expand (m.diagram n) 1
    have last : cell (m.diagram n) n = m.col n := read_tab (by omega)
    have size : (m.diagram n).length = n+1 := tab_length _ _
    have len : s.length = n+1*(n-q) := copy_length (k := r) size
      (by rw [last];exact high) (by rw [last]) (by omega) 1
    have col : cell s (i+(n-q)) = shift q (n-q) (m.col i) := by
      rw [Insert.first_cell m high (show (m.col n).parent r = q from rfl) (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]
    apply integrate_edge
    · exact fun k _ => (m.climb_le _).2.2 (anc.pos _ (origin_lt (show q < n by omega) k).le)
    · change i+(n-q) < s.length
      rw [len,Nat.one_mul];omega
    · change 0 < (cell s (i+(n-q))).height
      rw [col];exact live
    · change (cell s (i+(n-q))).parent 0 = j+(n-q)
      rw [col];simp [shift,edge,bump,not_lt.mpr small]
    · exact Nat.add_lt_add_right back _
  next ne =>
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp run
    have top := (m.climb_le n).2.2 (anc.pos n le_rfl)
    have ok := correct anc.extract (show 1 < m.roof n by change 0 < m.roof n at top;omega) e
    change v.root ≤ j at left
    let s := tab (n+1*(n-v.root)) (lifted m n v.root)
    have len : s.length = n+1*(n-v.root) := tab_length _ _
    have inside : i+(n-v.root) < n+1*(n-v.root) := by rw [Nat.one_mul];omega
    have col : cell s (i+(n-v.root)) = _ := (read_tab inside).trans
      (first_lift m (show v.root < i by omega) right)
    change integrate s v.value (j+(n-v.root)) 0 < integrate s v.value (i+(n-v.root)) 0
    apply integrate_edge (fun k h => ok.pos k (by rwa [len] at h)) (by rwa [len])
    · rw [col];simp only [stretch];omega
    · rw [col]
      have z (r x : ℕ) : (if 0 < r then 0 else max r (0-x)) = 0 := by split <;> omega
      simp only [stretch,z,edge,bump,ite_eq_right (not_lt.mpr left)]
    · omega

end Googology.Y.One.Spine
