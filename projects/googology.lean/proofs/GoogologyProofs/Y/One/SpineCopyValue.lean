import GoogologyProofs.Y.One.SpineCopyEdge

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {o : Output} {n j r d i h : ℕ}

theorem Bottom.splice_at (g : Bottom m j n) (anc : Anchored m n)
    (ht : (m.col n).height = r+1) (p : (m.col n).parent r = j) (up : 0 < r)
    (lo : n+h*(n-j) < i) (hi : i < n+d*(n-j)) :
    (One.terminal m n d).value (n+h*(n-j)) < (One.terminal m n d).value i := by
  let s := m.diagram n
  let f := fun k => m.roof (origin n j k)
  have lt : j < n := p ▸ m.backward n r (by omega)
  have c (a) (h : a ≤ n) : cell s a = m.col a := read_tab (by omega)
  have len : s.length = n+1 := tab_length _ _
  have z : (cell s n).height = r+1 := by rw [c n le_rfl,ht]
  have root : (cell s n).parent r = j := by rw [c n le_rfl,p]
  have length := copy_length len z root lt d
  have edge (a) (u : n+h*(n-j) < a) (ha : a < (BM4.expand s d).length) :
      Within (n+h*(n-j)) (cell (BM4.expand s d) a) a :=
    after_splice_at (h := h) len z root lt up (fun x hx ub => by rw [c x ub];exact g hx ub)
      u (by rwa [length] at ha)
  have pos : ∀ a, a < (BM4.expand s d).length → 0 < f a :=
    fun a _ => (m.climb_le _).2.2 (anc.pos _ (origin_lt lt a).le)
  simp only [One.terminal,ht,Nat.add_sub_cancel,p]
  exact integrate_above pos edge lo (by rwa [length])

theorem Bottom.rebuilt_at (g : Bottom m o.root n) (ok : Correct m.extract n d o)
    (lo : n+h*(n-o.root) < i) (hi : i < n+d*(n-o.root)) :
    (One.rebuild m n d o).value (n+h*(n-o.root)) < (One.rebuild m n d o).value i := by
  let s := tab (n+d*(n-o.root)) (lifted m n o.root)
  have len : s.length = n+d*(n-o.root) := tab_length _ _
  have edge (a) (u : n+h*(n-o.root) < a) (ha : a < s.length) : Within (n+h*(n-o.root)) (cell s a) a := by
    rw [len] at ha
    unfold s
    rw [read_tab ha]
    exact g.after_lift_at (h := h) ok.root u
  have pos : ∀ a, a < s.length → 0 < o.value a :=
    fun a h => ok.pos a (by rwa [len] at h)
  exact integrate_above pos edge lo (by rwa [len])

theorem Bottom.copy_cases (g : Bottom m o.root n) (anc : Anchored m n)
    (big : 1 < m.value n) (e : resolve m n d = some o)
    (lo : n+h*(n-o.root) < i) (hi : i < n+d*(n-o.root)) :
    o.value (n+h*(n-o.root)) < o.value i ∨
      (m.col n).height = 1 ∧ m.roof n = 1 ∧ o.value i = m.value (origin n o.root i) := by
  have z := anc.active le_rfl big
  rw [resolve,dite_eq_left z] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    let r := (m.col n).height-1
    have ht : (m.col n).height = r+1 := by unfold r;omega
    have p : (m.col n).parent r = (One.terminal m n d).root := rfl
    by_cases up : 0 < r
    · exact .inl (g.splice_at anc ht p up lo hi)
    have h : (m.col n).height = 1 := by omega
    rw [show r = 0 by omega] at p
    exact .inr ⟨h,one,Period.read (p ▸ m.backward n 0 z) h p d i hi⟩
  next =>
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
    have pos : 0 < m.roof n := (m.climb_le _).2.2 (anc.pos n le_rfl)
    exact .inl (Bottom.rebuilt_at (o := v) g (correct anc.extract (show 1 < m.roof n by omega) p) lo hi)

variable {w : Word}

/-- In every nonperiodic output, each copy head is strictly smaller
than every later column, even those far beyond the end of that copy. -/
theorem Node.copy_strict (g : Node w) (len : w.length = n+1)
    (e : resolve (initial w) n d = some o) (hard : ¬Plain w)
    (lo : n+h*(n-o.root) < i) (hi : i < n+d*(n-o.root)) :
    o.value (n+h*(n-o.root)) < o.value i := by
  let m := initial w
  have big : 1 < m.value n := by
    have t := g.active
    unfold Active at t
    rwa [len,Nat.add_sub_cancel] at t
  have hit : RowScan.root w = some o.root := by
    rw [RowScan.root_eq (legal g.std) d,len,Nat.add_sub_cancel,e];rfl
  have bot := g.root_bottom len hit
  have anc := anchored (legal g.std) len
  have ok := correct anc big e
  rcases bot.copy_cases anc big e lo hi with gt|⟨ht,one,out⟩
  · exact gt
  have root : (m.col n).parent 0 = o.root := by
    rw [resolve,dite_eq_left (show 0 < (m.col n).height by rw [ht];decide),
      ite_eq_left one] at e
    obtain rfl := Option.some.inj e
    simp [One.terminal,m,ht]
  have split := m.split_value n 0 (by rw [ht];decide)
  rw [Nat.zero_add,← ht,m.cap,one,root] at split
  change m.value n = 1 + m.value o.root at split
  have eq : tip w = m.value o.root + 1 := by rw [tip,len,Nat.add_sub_cancel];exact split.trans (Nat.add_comm _ _)
  exact (hard (g.plain_of_root hit (by rw [len,Nat.add_sub_cancel];exact ok.root) eq)).elim

end Googology.Y.One.Spine
