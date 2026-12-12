import GoogologyProofs.Y.One.Flat
import Googology.Ordinal.Sequence

namespace Googology.Y.One
open BM4

/-- Only units may end an inherited search chain. -/
structure Anchored (m : Layer) (n : ℕ) : Prop where
  pos : ∀ i, i ≤ n → 0 < m.value i
  prior : ∀ i, i ≤ n → 1 < m.value i → m.prior i < i

theorem seek_hit {m : Layer} {n} (h : Anchored m n) {i z} (hi : i ≤ n)
    (lo : 1 < z) (le : z ≤ m.value i) : ∃ p, m.seek i z = some p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have b := h.prior i hi (lo.trans_le le)
    rw [Layer.seek,dite_eq_left b]
    split
    · exact ⟨_,rfl⟩
    next notSmaller =>
      have pos := h.pos _ (b.le.trans hi)
      exact ih _ b (b.le.trans hi) (by omega)

theorem Layer.backward (m : Layer) (i r) (u : r < (m.col i).height) :
    (m.col i).parent r < i := by
  unfold col at u ⊢
  rw [climb] at u ⊢
  split at u
  next e => exact (Nat.not_lt_zero _ u).elim
  next p e =>
    have smaller := (decreases e).2
    cases r with
    | zero => exact (hit e).1
    | succ r => exact m.next.backward i r (Nat.lt_of_succ_lt_succ u)
termination_by m.value i
decreasing_by assumption

theorem ancestor_le (c r i) : ancestor c r i ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ancestor]
    split
    next b => exact (ih _ b).trans b.le
    · exact le_rfl

theorem Layer.extract_prior {m : Layer} {i} (u : 0 < (m.col i).height) :
    m.extract.prior i < i := by
  change (match (m.col i).height with
    | 0 => i
    | r+1 => ancestor m.col r i) < i
  cases e : (m.col i).height with
  | zero => omega
  | succ r =>
    have k : r < (m.col i).height := by omega
    have before : link m.col r i < i := by
      rw [link,ite_eq_left k]
      exact m.backward _ _ k
    change ancestor m.col r i < i
    rw [ancestor,dite_eq_left before]
    exact (ancestor_le _ _ _).trans_lt before

namespace Anchored
variable {m : Layer} {n i : ℕ} (h : Anchored m n)
include h

theorem active (b : i ≤ n) (lo : 1 < m.value i) : 0 < (m.col i).height := by
  obtain ⟨p,e⟩ := seek_hit h b lo le_rfl
  change m.parent i = some p at e
  unfold Layer.col
  rw [Layer.climb,e]
  exact Nat.zero_lt_succ _

theorem extract : Anchored m.extract n := by
  constructor
  · exact fun i b => (m.climb_le _).2.2 (h.pos i b)
  · intro i b l
    exact Layer.extract_prior (h.active b (l.trans_le (m.climb_le i).1))

end Anchored

theorem resolve_ok {m : Layer} {n} (d : ℕ) (h : Anchored m n) (lo : 1 < m.value n) :
    ∃ o, resolve m n d = some o ∧ o.root < n := by
  have u := h.active le_rfl lo
  rw [resolve,dite_eq_left u]
  split
  · exact ⟨_,rfl,m.backward n _ (by omega)⟩
  next ne =>
    have pos : 0 < m.roof n := (m.climb_le n).2.2 (h.pos _ le_rfl)
    have smaller := Layer.extract_lt (m := m) (i := n) u
    have next : 1 < m.extract.value n := show 1 < m.roof n by omega
    obtain ⟨o,e,lt⟩ := resolve_ok d h.extract next
    rw [e]
    exact ⟨_,rfl,lt⟩
termination_by m.value n
decreasing_by assumption

theorem anchored {w : List ℕ} {n} (legal : Sequence.Legal w) (len : w.length = n+1) :
    Anchored (initial w) n := by
  refine ⟨?_,?_⟩
  · intro i hi
    have b : i < w.length := by omega
    change 0 < w[i]?.getD 1
    rw [List.getElem?_eq_getElem b]
    exact legal.1 _ (List.getElem_mem b)
  · intro i hi lo
    change i-1 < i
    cases i with
    | zero =>
      have first := legal.2.resolve_left (by intro e; simp [e] at len)
      change 1 < w[0]?.getD 1 at lo
      rw [← List.head?_eq_getElem?,first] at lo
      exact (lt_irrefl 1 lo).elim
    | succ i => omega

theorem progress {w : List ℕ} (legal : Sequence.Legal w) (live : w ≠ []) (d : ℕ) :
    ∃ v, raw.exec w d v := by
  let n := w.length-1
  have l := List.length_pos_iff.mpr live
  have a := anchored (n := n) legal (by omega)
  suffices ∃ v, instruction w d = some v by
    obtain ⟨v,e⟩ := this
    exact ⟨v,live,e⟩
  unfold instruction
  dsimp only
  split
  · exact ⟨_,rfl⟩
  next ne =>
    have pos := a.pos n le_rfl
    have val : (initial w).value n ≠ 1 := ne
    obtain ⟨o,e,_⟩ := resolve_ok d a (by omega)
    exact ⟨_,congrArg (Option.map (emit n d)) e⟩

end Googology.Y.One
