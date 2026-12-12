import GoogologyProofs.Y.One.Single

namespace Googology.Y.One.Prime
open BM4

def Linked (c : Column) (i : ℕ) : Prop := 0 < c.height ∧ c.parent 0 < i

variable {i n j r : ℕ} {s : Tape} {m : Layer}

theorem moved {c : Column} (e : Linked c i) (j w : ℕ) : Linked (shift j w c) (i+w) := by
  obtain ⟨h,p⟩ := e
  refine ⟨h,?_⟩
  simp only [shift,bump]
  split <;> omega

theorem copied (len : s.length = n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lt : j < n) (nz : 0 < r ∨ 0 < j)
    (edge : ∀ i, 0 < i → i ≤ n → Linked (cell s i) i)
    (d) (i) (pos : 0 < i) (hi : i < n+d*(n-j)) :
    Linked (cell (BM4.expand s d) i) i := by
  induction d generalizing s n j with
  | zero =>
    have h : cell (BM4.expand s 0) i = cell s i := by
      simp only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
        ite_eq_left (show i < s.length-1 by omega)]
    rw [h]
    exact edge _ pos (by omega)
  | succ d ih =>
    let w := n-j
    have g : grow s = BM4.insert s n j r := by simp [grow,len,z,p]
    have last : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have next (a) (ha : 0 < a) (b : a ≤ n+w) : Linked (cell (grow s) a) a := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega)]
      split
      next l => exact edge _ ha l.le
      split
      next eq =>
        subst a
        rcases nz with h | h
        · exact ⟨by simp only [splice];omega,by
            simp only [splice,ite_eq_left h];exact (edge _ ha le_rfl).2⟩
        · by_cases u : 0 < r
          · exact ⟨by simp only [splice];omega,by
              simp only [splice,ite_eq_left u];exact (edge _ ha le_rfl).2⟩
          · obtain ⟨b1,b2⟩ := edge j h lt.le
            simp only [Linked,splice,ite_eq_right u]
            omega
      next ne =>
        have h := moved (edge (a-w) (by omega) (by omega)) j w
        rwa [Nat.sub_add_cancel (by omega : w ≤ a)] at h
    have hz : (cell (grow s) (n+w)).height = r+1 := by rw [last];exact z
    have hp : (cell (grow s) (n+w)).parent r = n := by
      rw [last];simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    rw [BM4.expand,Function.iterate_succ_apply]
    apply ih (by simp [g,BM4.insert,w]) hz hp (by omega) (.inr (by omega)) next
    rw [show n+w-n = n-j by omega]
    rw [Nat.succ_mul] at hi
    omega

theorem stretched {c : Column} (e : Linked c i) (j w r x : ℕ) :
    Linked (stretch c j w r x) (i+w) := by
  obtain ⟨h,p⟩ := e
  have z : (if 0 < r then 0 else max r (0-x)) = 0 := by split <;> omega
  simp only [Linked,stretch,z,bump]
  split <;> omega

theorem restored (edge : ∀ i, 0 < i → i ≤ n → Linked (m.col i) i)
    (lt : j < n) (pos : 0 < i) : Linked (lifted m n j i) i := by
  by_cases b : i < n
  · rw [lifted,ite_eq_left b]
    exact edge _ pos b.le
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
    have b' := stretched (edge n (by omega) le_rfl) j (k*w)
      (m.col j).height (k*((m.col n).height-(m.col j).height))
    rw [id] at b'
    exact b'
  next ne =>
    change x ≠ j at ne
    have h := stretched (edge x (by omega) ux.le) j ((k+1)*w) (m.col j).height
      (if ascends m (m.col j).height j x then (k+1)*((m.col n).height-(m.col j).height) else 0)
    rw [← span] at h
    exact h

theorem read_large {f : ℕ → ℕ} (hf : ∀ i, i < s.length → 0 < f i)
    (hi : i < s.length) (e : Linked (cell s i) i) : 1 < integrate s f i 0 := by
  unfold Linked at e
  rw [integrate,dite_eq_left e]
  exact Nat.add_le_add (positive hf hi 1) (positive hf (e.2.trans hi) 0)

theorem terminal_large (a : Anchored m n) (first : m.value 0 = 1)
    (edge : ∀ i, 0 < i → i ≤ n → Linked (m.col i) i)
    (big : 2 < m.value n) (one : m.roof n = 1) (d) (pos : 0 < i)
    (hi : i < n+d*(n-(terminal m n d).root)) : 1 < (terminal m n d).value i := by
  let k := (m.col n).height-1
  let j := (m.col n).parent k
  have u := a.active (i := n) le_rfl (by omega)
  have h : (m.col n).height = k+1 := by omega
  have l : j < n := m.backward n _ (by omega)
  have nz : 0 < k ∨ 0 < j := by
    by_contra! b
    have e := m.split_value n k (by omega)
    rw [← h,m.cap,one] at e
    change (m.atRow k).value n = 1 + (m.atRow k).value j at e
    rw [show k = 0 by omega,show j = 0 by omega] at e
    change m.value n = 1 + m.value 0 at e
    omega
  have c (x) (b : x ≤ n) : cell (m.diagram n) x = m.col x := read_tab (by omega)
  have z : (cell (m.diagram n) n).height = k+1 := by rw [c _ le_rfl,h]
  have p : (cell (m.diagram n) n).parent k = j := by rw [c _ le_rfl]
  refine read_large (s := BM4.expand (m.diagram n) d)
    (f := fun t => m.roof (origin n j t)) ?_ ?_ ?_
  · intro t _
    exact (m.climb_le _).2.2 (a.pos _ (origin_lt l _).le)
  · rw [copy_length (s := m.diagram n) (tab_length _ _) z p l]
    exact hi
  · apply copied (s := m.diagram n) (tab_length _ _) z p l _ _ d i pos hi
    · exact nz
    · intro x hx b
      rw [c _ b];exact edge _ hx b

theorem large {w v : List ℕ} {d} (hw : Sequence.Legal w) (s : Single w)
    (len : w.length = n+1) (big : 2 < (initial w).value n) (ex : raw.exec w d v) :
    Single v := by
  let m := initial w
  have a : Anchored m n := anchored hw len
  have first : m.value 0 = 1 := by
    simp only [m,initial,← List.head?_eq_getElem?,hw.2.resolve_left s.1,Option.getD_some]
  change 2 < m.value n at big
  have l : 0 < n := by by_contra! e;rw [show n = 0 by omega,first] at big;omega
  have edges (x) (hx : 0 < x) (b : x ≤ n) : Linked (m.col x) x := by
    have pos := a.active b (s.2 x hx (by omega))
    exact ⟨pos,m.backward _ _ pos⟩
  obtain ⟨_,eq⟩ := ex
  have h := (shape hw len eq).1
  refine ⟨List.length_pos_iff.mp (by omega),fun i pos hi => ?_⟩
  simp only [instruction,len,Nat.add_sub_cancel] at eq
  change (if m.value n = 1 then _ else (resolve m n d).map _) = _ at eq
  rw [ite_eq_right (by omega)] at eq
  obtain ⟨o,e,rfl⟩ := Option.map_eq_some_iff.mp eq
  simp only [emit,List.length_map,List.length_range] at hi
  simp only [initial,emit,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  have u := (edges n l le_rfl).1
  rw [resolve,dite_eq_left u] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    exact terminal_large a first edges big one d pos hi
  next ne =>
    obtain ⟨q,b,rfl⟩ := Option.map_eq_some_iff.mp e
    have up : 1 < m.extract.value n := by
      have p : 0 < m.roof n := (m.climb_le _).2.2 (a.pos _ le_rfl)
      change 1 < m.roof n;omega
    have result := correct a.extract up b
    refine read_large (s := tab (n+d*(n-q.root)) (lifted m n q.root)) (f := q.value)
      (fun x h => result.pos x (by simpa using h)) (by rw [tab_length];exact hi) ?_
    rw [read_tab (show i < n+d*(n-q.root) from hi)]
    exact restored edges result.root pos

end Googology.Y.One.Prime
