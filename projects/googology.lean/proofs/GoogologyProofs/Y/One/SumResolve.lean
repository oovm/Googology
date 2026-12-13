import GoogologyProofs.Y.One.SumLayer

namespace Googology.Y.One.SumRow
open BM4

variable {m t : Layer} {i n j d : ℕ} {p q : Output}

theorem Over.stretch_eq {c b : Column} (h : Over i c b) (j o r e : ℕ)
    (lo : j < i) (bound : 0 < e → r < c.height) :
    Over (i+o) (stretch c j o r e) (stretch b (1+j) o (r+1) e) := by
  refine ⟨by simp only [stretch,h.ht];omega,?_,fun k hk => ?_⟩
  · simp [stretch,bump,h.base,show ¬i < 1+j by omega]
  · change k < c.height + e at hk
    have u : (if k < r then k else max r (k-e)) < c.height := by split <;> omega
    have f : (if k+1 < r+1 then k+1 else max (r+1) (k+1-e)) =
        (if k < r then k else max r (k-e))+1 := by split <;> split <;> omega
    simp only [stretch,f,h.par _ u,Offset.bump_eq]

theorem Match.lift (h : Match m t n) (l : j < n) (i : ℕ) :
    Over i (lifted m n j i) (lifted t (1+n) (1+j) (1+i)) := by
  by_cases b : i < n
  · rw [lifted,ite_eq_left b,lifted,ite_eq_left (by omega)]
    exact h.col i b.le
  let x := origin n j i
  let w := n-j
  let k := (i-n)/w
  have low : j ≤ x := by simp [x,origin,b]
  have high : x < n := origin_lt l i
  have span : i = x+(k+1)*w := by
    have e := Nat.mod_add_div (i-n) w
    rw [Nat.mul_comm] at e
    unfold x origin
    rw [ite_eq_right b,Nat.succ_mul]
    change i = j + (i-n)%w + ((i-n)/w*w + w)
    omega
  simp only [lifted,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,Offset.source,
    (h.col j l.le).ht,(h.col n le_rfl).ht,Nat.add_left_cancel_iff,
    Nat.add_sub_add_right,ite_eq_right b]
  split
  next eq =>
    have id : i = n + k*w := by
      change x = j at eq
      rw [eq,Nat.succ_mul] at span
      omega
    conv => arg 1;rw [id]
    apply Over.stretch_eq (h.col _ le_rfl) _ _ _ _ l
    intro pos
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,Nat.mul_zero] at pos
    omega
  next ne =>
    have lt : j < x := lt_of_le_of_ne low (Ne.symm ne)
    rw [h.ascends_eq (i := origin n j i) high.le]
    conv => arg 1;rw [span]
    apply Over.stretch_eq (h.col _ high.le) _ _ _ _ lt
    intro pos
    split at pos
    next up =>
      rw [ascends] at up
      split at up
      · simp [ne] at up
      split at up
      next e =>
        unfold link at e
        split at e
        · assumption
        · omega
      · contradiction
    · omega

structure Result (n d : ℕ) (p q : Output) : Prop where
  root : q.root = 1+p.root
  sum : ∀ i, i < n+d*(n-p.root) → q.value (1+i) = p.value i + q.value i

theorem Match.last (h : Match m t n) (u : 0 < (m.col n).height) (d : ℕ) :
    Result n d (terminal m n d) (terminal t (1+n) d) := by
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have ht : (m.col n).height = r+1 := by omega
  have b := h.col n le_rfl
  have z : (t.col (1+n)).parent ((t.col (1+n)).height-1) = 1+j := by
    rw [b.ht,Nat.add_sub_cancel,ht]
    exact b.par r (by omega)
  refine ⟨z,fun i hi => ?_⟩
  have same : Diagram (m.diagram n) (t.diagram (1+n)) (n+1) := by
    intro x hx
    unfold Layer.diagram
    rw [read_tab hx,read_tab (by omega)]
    exact h.col _ (Nat.le_of_lt_succ hx)
  have c : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have l : j < n := m.backward n _ (by omega)
  have copy := expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [c,ht]) (by rw [c]) l d
  simp only [terminal,z]
  apply sum copy _ hi
  intro x _
  rw [Offset.source]
  exact h.roof _ (origin_lt l x).le

theorem Match.rebuild (h : Match m t n) (l : p.root < n) (e : Offset.Result 1 n d p q) :
    Result n d (One.rebuild m n d p) (One.rebuild t (1+n) d q) := by
  refine ⟨e.root,fun i hi => ?_⟩
  simp only [One.rebuild,e.root,Nat.add_sub_add_left]
  refine sum ?_ e.values hi
  intro x hx
  rw [read_tab hx,read_tab (by omega)]
  exact h.lift l x

theorem Match.resolve (h : Match m t n) (a : Anchored m n)
    (out : ∀ i, n < i → m.roof i = 1 ∧ t.roof (1+i) = 1)
    (e : One.resolve m n d = some p) (l : p.root < n) :
    ∃ q, One.resolve t (1+n) d = some q ∧ Result n d p q := by
  rw [One.resolve] at e
  rw [One.resolve,dite_eq_left (by rw [(h.col n le_rfl).ht];omega),h.roof n le_rfl]
  split at e
  next u =>
    split at e
    next one =>
      obtain rfl := Option.some.inj e
      exact ⟨_,ite_eq_left one,h.last u d⟩
    next ne =>
      obtain ⟨x,ex,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,ey,b⟩ := Offset.resolve_eq (h.extract a out) ex
      exact ⟨One.rebuild t (1+n) d y,by rw [ite_eq_right ne,ey];rfl,h.rebuild l b⟩
  · contradiction

end Googology.Y.One.SumRow
