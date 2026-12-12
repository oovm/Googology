import GoogologyProofs.Y.One.Value

namespace Googology.Y.One
open BM4

structure Correct (m : Layer) (n d : ℕ) (o : Output) : Prop where
  root : o.root < n
  pos : ∀ i, i < n+d*(n-o.root) → 0 < o.value i
  before : ∀ i, i < n → o.value i = m.value i
  down : 0 < d → o.value n + 1 = m.value n

private theorem old_cols {m : Layer} {n d k j : ℕ}
    (z : (m.col n).height = k+1) (p : (m.col n).parent k = j) (lt : j < n) :
    let s := BM4.expand (m.diagram n) d
    (∀ i, i < n → cell s i = m.col i) ∧
      (0 < d → cell s n = splice k (m.col j) (m.col n)) := by
  let a := m.diagram n
  have len : a.length = n+1 := tab_length _ _
  have atA (i) (hi : i ≤ n) : cell a i = m.col i := read_tab (Nat.lt_succ_of_le hi)
  have g : grow a = BM4.insert a n j k := by
    simp only [grow,len,Nat.add_sub_cancel,atA n le_rfl,z,p]
  have pre (i) (hi : i ≤ d) : BM4.expand a i <+: BM4.expand a d := by
    induction hi with
    | refl => exact List.prefix_rfl
    | @step l _ ih =>
      apply ih.trans
      unfold BM4.expand
      rw [Function.iterate_succ_apply' grow l]
      exact grow_prefix _
  have readAt {i l} (hi : i ≤ d) (hl : l < (grow^[i] a).length-1) :
      cell (BM4.expand a d) l = cell (grow^[i] a) l := by
    have small : l < (BM4.expand a i).length := by
      simpa only [BM4.expand,List.length_dropLast] using hl
    have same := List.prefix_iff_getElem?.mp (pre i hi) l small
    unfold cell
    rw [same,← List.getElem?_eq_getElem small]
    simp only [BM4.expand,List.getElem?_dropLast,ite_eq_left hl]
  constructor
  · intro i hi
    exact (readAt (Nat.zero_le d) (by simpa [len] using hi)).trans (atA i hi.le)
  · intro hd
    change cell (BM4.expand a d) n = _
    rw [readAt hd (by simp [g,BM4.insert];omega)]
    change cell (grow a) n = _
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl,atA j lt.le,atA n le_rfl]

theorem terminal_correct {m : Layer} {n d : ℕ} (h : Anchored m n)
    (u : 0 < (m.col n).height) (one : m.roof n = 1) :
    Correct m n d (terminal m n d) := by
  let k := (m.col n).height-1
  let j := (m.col n).parent k
  have z : (m.col n).height = k+1 := by omega
  have lt : j < n := m.backward n _ (by omega)
  have rootHeight : k ≤ (m.col j).height := m.parent_height n k (by omega)
  let s := BM4.expand (m.diagram n) d
  let cap := fun i => m.roof (origin n j i)
  have len : s.length = n+d*(n-j) := by
    have e : cell (m.diagram n) n = m.col n := read_tab (Nat.lt_succ_self _)
    exact copy_length (k := k) (by simp [Layer.diagram]) (by rwa [e]) (by rw [e]) lt d
  obtain ⟨cols,head⟩ := old_cols (d := d) z (j := j) rfl lt
  have ceiling (a) (ha : a < n) : cap a = m.roof a := by simp [cap,origin,ha]
  have old := prefix_value cols ceiling
  refine ⟨lt,?_,fun i hi => old i hi 0 (Nat.zero_le _),?_⟩
  · intro i hi
    change 0 < integrate s cap i 0
    apply positive _ (by rw [len];exact hi)
    intro l _
    exact (m.climb_le _).2.2 (h.pos _ (origin_lt lt l).le)
  · intro hd
    have front : cell s n = splice k (m.col j) (m.col n) := head hd
    have same : integrate s cap n k = integrate s cap j k := by
      suffices ∀ r, k ≤ r → r ≤ (m.col j).height → integrate s cap n r = integrate s cap j r from
        this k le_rfl rootHeight
      intro r lo up
      induction up using Nat.decreasingInduction with
      | self =>
        rw [integrate,dite_eq_right (by rw [front];simp only [splice];omega),
          integrate,dite_eq_right (by rw [cols _ lt];omega),ceiling _ lt]
        simp [cap,origin,Nat.zero_mod]
      | of_succ r hr ih =>
        have b := m.backward j r hr
        rw [integrate,front,integrate.eq_1 s cap j r,cols j lt]
        simp only [splice,not_lt.mpr lo,ite_false,lt_max_iff,hr,or_true,b,b.trans lt,
          and_self,↓reduceDIte]
        rw [ih (by omega)]
    change integrate s cap n 0 + 1 = (m.atRow 0).value n
    apply propagate (m := m) (s := s) (cap := cap) (i := n) old (b := k) (by omega) (by rw [front];simp [splice])
      (fun r hr => by rw [front]; exact ite_eq_left hr) _ (Nat.zero_le _)
    have e : (m.atRow (k+1)).value n = 1 := by rw [← z,m.cap,one]
    rw [same,old _ lt k rootHeight,m.split_value n k (by omega),e]
    exact Nat.add_comm _ _

theorem rebuild_correct {m : Layer} {n d} {o : Output} (h : Correct m.extract n d o) :
    Correct m n d (rebuild m n d o) := by
  let s := tab (n+d*(n-o.root)) (lifted m n o.root)
  have cols (i) (hi : i < n) : cell s i = m.col i := by
    unfold s
    rw [read_tab (by omega)]
    simp [lifted,hi]
  have old := prefix_value (m := m) (cap := o.value) cols h.before
  refine ⟨h.root,?_,fun i hi => old i hi 0 (Nat.zero_le _),?_⟩
  · intro i hi
    exact positive (s := s) (cap := o.value) (fun i l => h.pos i (by simpa [s] using l))
      (by rw [show s.length = _ from tab_length _ _]; exact hi) 0
  · intro hd
    have lt := h.root
    have add := Nat.mul_pos hd (show 0 < n-o.root by omega)
    have front : cell s n = m.col n := by
      unfold s
      rw [read_tab (by omega)]
      simp only [lifted,origin,lt_self_iff_false,ite_false,Nat.sub_self,Nat.zero_mod,
        Nat.add_zero,ite_true,Nat.zero_div,Nat.zero_mul,stretch]
      simp [bump, show ∀ l : ℕ, (if l < (m.col o.root).height then l else max (m.col o.root).height l) = l by
        intro l; split <;> omega]
    change integrate s o.value n 0 + 1 = (m.atRow 0).value n
    apply propagate old le_rfl (by rw [front]) (by simp [front]) _ (Nat.zero_le _)
    rw [integrate,dite_eq_right (by rw [front];omega),m.cap]
    exact h.down hd

theorem correct {m : Layer} {n d} {o : Output} (h : Anchored m n)
    (lo : 1 < m.value n) (e : resolve m n d = some o) : Correct m n d o := by
  have u := h.active le_rfl lo
  rw [resolve,dite_eq_left u] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    exact terminal_correct h u one
  next ne =>
    have pos : 0 < m.roof n := (m.climb_le n).2.2 (h.pos _ le_rfl)
    have smaller := Layer.extract_lt (m := m) (i := n) u
    have next : 1 < m.extract.value n := show 1 < m.roof n by omega
    obtain ⟨v,ev,_⟩ := resolve_ok d h.extract next
    rw [ev] at e
    obtain rfl := Option.some.inj e
    exact rebuild_correct (correct h.extract next ev)
termination_by m.value n
decreasing_by assumption

end Googology.Y.One
