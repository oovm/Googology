import GoogologyProofs.Y.One.SpineGuard

namespace Googology.Y.One.Spine
open BM4

variable {o i j n r : ℕ} {m : Layer} {s : Tape} {c : Column}

def Within (o : ℕ) (c : Column) (i : ℕ) :=
  0 < c.height ∧ o ≤ c.parent 0 ∧ c.parent 0 < i

theorem Within.shifted (h : Within o c i) (j w : ℕ) :
    Within o (shift j w c) (i+w) := by
  obtain ⟨u,l,b⟩ := h
  refine ⟨u,?_⟩
  simp only [shift,bump]
  split <;> omega

theorem Within.stretched (h : Within o c i) (j w r x : ℕ) :
    Within o (stretch c j w r x) (i+w) := by
  have z : (if 0 < r then 0 else max r (0-x)) = 0 := by split <;> omega
  obtain ⟨u,l,b⟩ := h
  simp only [Within,stretch,z,bump]
  split <;> omega

theorem Wall.within (g : Wall m o n) (l : o < i) (u : i ≤ n) : Within o (m.col i) i :=
  ⟨(g.edge _ l u).1,(g.edge _ l u).2,m.backward _ _ (g.edge _ l u).1⟩

def Bottom (m : Layer) (o n : ℕ) : Prop :=
  ∀ ⦃i⦄, o < i → i ≤ n → Within o (m.col i) i

theorem Bottom.lift (g : Bottom m o n) (lo : o ≤ j) (lt : j < n) (pos : o < i) :
    Within o (lifted m n j i) i := by
  by_cases b : i < n
  · rw [lifted,ite_eq_left b]
    exact g pos b.le
  let x := origin n j i
  let w := n-j
  let k := (i-n)/w
  have lx : j ≤ x := by simp [x,origin,b]
  have ux : x < n := origin_lt lt i
  have span : i = x + (k+1)*w := by
    have e := Nat.mod_add_div (i-n) w
    rw [Nat.mul_comm] at e
    unfold x origin
    rw [ite_eq_right b,Nat.succ_mul]
    change i = j + (i-n)%w + ((i-n)/w*w + w)
    omega
  simp only [lifted,ite_eq_right b]
  split
  next eq =>
    have id : n+k*w = i := by
      change x = j at eq
      rw [eq,Nat.succ_mul] at span
      omega
    have v := (g (lo.trans_lt lt) le_rfl).stretched j (k*w)
      (m.col j).height (k*((m.col n).height-(m.col j).height))
    rw [id] at v
    exact v
  next ne =>
    change x ≠ j at ne
    have v := (g (by omega : o < x) ux.le).stretched j ((k+1)*w) (m.col j).height
      (if ascends m (m.col j).height j x then (k+1)*((m.col n).height-(m.col j).height) else 0)
    rw [← span] at v
    exact v

theorem Wall.bottom (g : Wall m o n) : Bottom m o n := fun _ l u => g.within l u

theorem Wall.lift (g : Wall m o n) (lo : o ≤ j) (lt : j < n) (pos : o < i) :
    Within o (lifted m n j i) i := g.bottom.lift lo lt pos

theorem within_expand (len : s.length = n+1) (ht : (cell s n).height = r+1)
    (root : (cell s n).parent r = j) (lt : j < n) (lo : o ≤ j) (nz : 0 < r ∨ o < j)
    (edge : ∀ a, o < a → a ≤ n → Within o (cell s a) a)
    (d : ℕ) (low : o < i) (hi : i < n+d*(n-j)) :
    Within o (cell (BM4.expand s d) i) i := by
  induction d generalizing s n j with
  | zero =>
    have eq : cell (BM4.expand s 0) i = cell s i := by
      simp only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
        ite_eq_left (show i < s.length-1 by omega)]
    rw [eq];exact edge i low (by omega)
  | succ d ih =>
    let v := n-j
    have g : grow s = BM4.insert s n j r := by simp [grow,len,ht,root]
    have last : cell (grow s) (n+v) = shift j v (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [v]
    have next (a : ℕ) (ha : o < a) (b : a ≤ n+v) : Within o (cell (grow s) a) a := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega)]
      split
      next l => exact edge _ ha l.le
      split
      next e =>
        subst a
        by_cases l : 0 < r
        · obtain ⟨_,u,h⟩ := edge n ha le_rfl
          simp only [Within,splice,ite_eq_left l];omega
        · obtain ⟨k,u,h⟩ := edge j (nz.resolve_left l) lt.le
          simp only [Within,splice,ite_eq_right l];omega
      next ne =>
        have b' := (edge (a-v) (by omega) (by omega)).shifted j v
        rwa [Nat.sub_add_cancel (by omega : v ≤ a)] at b'
    have z : (cell (grow s) (n+v)).height = r+1 := by rw [last];exact ht
    have p : (cell (grow s) (n+v)).parent r = n := by
      rw [last];simp [shift,root,bump,v,Nat.add_sub_of_le lt.le]
    rw [BM4.expand,Function.iterate_succ_apply]
    apply ih (by simp [g,BM4.insert,v]) z p (by omega) (by omega) (.inr (by omega)) next
    rw [show n+v-n = n-j by omega]
    rw [Nat.succ_mul] at hi
    omega

theorem integrate_above {f : ℕ → ℕ} (pos : ∀ a, a < s.length → 0 < f a)
    (edge : ∀ a, o < a → a < s.length → Within o (cell s a) a)
    (low : o < i) (hi : i < s.length) : integrate s f o 0 < integrate s f i 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨l,u,b⟩ := edge i low hi
    have v : integrate s f o 0 ≤ integrate s f ((cell s i).parent 0) 0 := by
      rcases u.eq_or_lt with eq|lt
      · rw [eq]
      · exact (ih _ b lt (b.trans hi)).le
    rw [integrate.eq_1 s f i 0,dite_eq_left ⟨l,b⟩]
    exact v.trans_lt (Nat.lt_add_of_pos_left (One.positive pos hi _))

end Googology.Y.One.Spine
