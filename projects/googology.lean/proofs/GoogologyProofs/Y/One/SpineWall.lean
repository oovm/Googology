import GoogologyProofs.Y.One.SpineInterval

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {j n i d r : ℕ} {o : Output}

theorem Wall.top (g : Wall m j n) (lt : j < n) (ht : (m.col n).height = r+1)
    (one : m.roof n = 1) (big : m.value j + 1 < m.value n) :
    j ≤ (m.col n).parent r ∧ (0 < r ∨ j < (m.col n).parent r) := by
  cases r with
  | zero =>
    have l := (g.edge _ lt le_rfl).2
    refine ⟨l,.inr (lt_of_le_of_ne l ?_)⟩
    intro eq
    have h := m.split_value n 0 (by omega)
    rw [← ht,m.cap,one,← eq] at h
    change m.value n = 1 + m.value j at h
    omega
  | succ r => exact ⟨g.high_edge lt.le le_rfl (by omega),.inl (Nat.succ_pos _)⟩

theorem Bottom.terminal (g : Bottom m j n) (anc : Anchored m n) (lt : j < n)
    (ht : (m.col n).height = r+1) (one : m.roof n = 1)
    (l : j ≤ (m.col n).parent r) (nz : 0 < r ∨ j < (m.col n).parent r) (low : j < i)
    (hi : i < n+d*(n-(One.terminal m n d).root)) :
    m.value j < (One.terminal m n d).value i := by
  let q := (m.col n).parent r
  let s := m.diagram n
  let f := fun a => m.roof (origin n q a)
  have root : (One.terminal m n d).root = q := by simp [One.terminal,ht,q]
  have c (a) (h : a ≤ n) : cell s a = m.col a := read_tab (by omega)
  have len : s.length = n+1 := tab_length _ _
  have z : (cell s n).height = r+1 := by rw [c n le_rfl,ht]
  have p : (cell s n).parent r = q := by rw [c n le_rfl]
  have b : q < n := m.backward _ _ (by omega)
  have length := copy_length len z p b d
  have edge (a) (u : j < a) (h : a < (BM4.expand s d).length) :
      Within j (cell (BM4.expand s d) a) a :=
    within_expand len z p b l nz (fun x hx ub => by rw [c x ub];exact g hx ub)
      d u (by rwa [length] at h)
  have pos : ∀ a, a < (BM4.expand s d).length → 0 < f a :=
    fun a _ => (m.climb_le _).2.2 (anc.pos _ (origin_lt b a).le)
  have v := integrate_above pos edge low (by rw [length];rwa [root] at hi)
  have old := (terminal_correct (d := d) anc (by omega) one).before j lt
  rw [← old]
  simp only [One.terminal,ht,Nat.add_sub_cancel]
  exact v

theorem Wall.terminal (g : Wall m j n) (anc : Anchored m n) (lt : j < n)
    (ht : (m.col n).height = r+1) (one : m.roof n = 1)
    (big : m.value j + 1 < m.value n) (low : j < i)
    (hi : i < n+d*(n-(One.terminal m n d).root)) :
    m.value j < (One.terminal m n d).value i := by
  obtain ⟨l,nz⟩ := g.top lt ht one big
  exact g.bottom.terminal anc lt ht one l nz low hi

theorem Bottom.rebuild (g : Bottom m j n) (anc : Anchored m n) (lt : j < n)
    (e : resolve m.extract n d = some o) (big : 1 < m.extract.value n)
    (l : j ≤ o.root) (low : j < i) (hi : i < n+d*(n-o.root)) :
    m.value j < (One.rebuild m n d o).value i := by
  have ok := correct anc.extract big e
  let s := tab (n+d*(n-o.root)) (lifted m n o.root)
  have len : s.length = n+d*(n-o.root) := tab_length _ _
  have edge (a) (u : j < a) (h : a < s.length) : Within j (cell s a) a := by
    rw [len] at h
    unfold s
    rw [read_tab h]
    exact g.lift l ok.root u
  have pos : ∀ a, a < s.length → 0 < o.value a :=
    fun a h => ok.pos a (by rwa [len] at h)
  have old := (rebuild_correct ok).before j lt
  rw [← old]
  exact integrate_above pos edge low (by rwa [len])

theorem Wall.rebuild (g : Wall m j n) (anc : Anchored m n) (lt : j < n)
    (e : resolve m.extract n d = some o) (big : 1 < m.extract.value n)
    (low : j < i) (hi : i < n+d*(n-o.root)) :
    m.value j < (One.rebuild m n d o).value i :=
  g.bottom.rebuild anc lt e big ((g.extract anc).resolve lt.le e) low hi

theorem Wall.output (g : Wall m j n) (anc : Anchored m n) (lt : j < n)
    (big : m.value j + 1 < m.value n) (e : resolve m n d = some o)
    (low : j < i) (hi : i < n+d*(n-o.root)) : m.value j < o.value i := by
  have z := (g.edge _ lt le_rfl).1
  rw [resolve,dite_eq_left z] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    exact g.terminal anc lt (r := (m.col n).height-1) (by omega) one big low hi
  next ne =>
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
    have pos : 0 < m.roof n := (m.climb_le _).2.2 (anc.pos n le_rfl)
    exact g.rebuild anc lt p (show 1 < m.roof n by omega) low hi

end Googology.Y.One.Spine
