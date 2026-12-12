import GoogologyProofs.Y.One.Correct
import GoogologyProofs.Y.One.Routes

namespace Googology.Y.One
open Sequence

private theorem shape {w v : List ℕ} {n d : ℕ} (h : Legal w)
    (len : w.length = n+1) (e : instruction w d = some v) :
    n ≤ v.length ∧ (∀ i, i < v.length → 0 < v[i]?.getD 0) ∧
    (∀ i, i < n → v[i]? = w[i]?) ∧
    (n < v.length → v[n]?.getD 0 + 1 = w[n]?.getD 0) := by
  unfold instruction at e
  simp only [len,Nat.add_sub_cancel] at e
  have a := anchored h len
  split at e
  · obtain rfl := Option.some.inj e
    have l : w.dropLast.length = n := by simp [len]
    refine ⟨l.ge,?_,?_,fun b => (by omega)⟩
    · intro i hi
      rw [List.getElem?_eq_getElem hi,List.getElem_dropLast]
      exact h.1 _ (List.getElem_mem _)
    · intro i hi
      rw [List.getElem?_dropLast,ite_eq_left (by omega)]
  next ne =>
    have pos := a.pos n le_rfl
    have lo : 1 < (initial w).value n := by
      change (initial w).value n ≠ 1 at ne
      omega
    obtain ⟨o,eq,_⟩ := resolve_ok d a lo
    have c := correct a lo eq
    rw [eq] at e
    obtain rfl := Option.some.inj e
    have l : (emit n d o).length = n+d*(n-o.root) := by simp [emit]
    have get (i) (hi : i < (emit n d o).length) : (emit n d o)[i]? = some (o.value i) := by
      rw [List.getElem?_eq_getElem hi]
      simp [emit]
    refine ⟨by omega,?_,?_,?_⟩
    · intro i hi
      rw [get i hi]
      exact c.pos _ (by omega)
    · intro i hi
      rw [get i (by omega),c.before i hi]
      simp [initial,List.getElem?_eq_getElem (by omega : i < w.length)]
    · intro hi
      have dpos : 0 < d := by
        by_contra! neg
        have z : d = 0 := by omega
        rw [l,z,Nat.zero_mul,Nat.add_zero] at hi
        exact (lt_irrefl _ hi)
      rw [get n hi,Option.getD_some,c.down dpos]
      simp [initial,List.getElem?_eq_getElem (by omega : n < w.length)]

theorem preserves {w v : List ℕ} (h : Legal w) (step : raw.Step v w) : Legal v := by
  obtain ⟨d,ne,e⟩ := step
  let n := w.length-1
  have len : w.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
  obtain ⟨_,pos,before,last⟩ := shape h len e
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    have p := pos i hi
    rwa [List.getElem?_eq_getElem hi] at p
  · by_cases z : v = []
    · exact .inl z
    have hv := List.length_pos_iff.mpr z
    have hw := h.2.resolve_left ne
    rw [List.head?_eq_getElem?] at hw
    right
    rw [List.head?_eq_getElem?]
    by_cases l : 0 < n
    · exact (before 0 l).trans hw
    · have a := pos 0 hv
      have b := last (by omega)
      rw [show n = 0 by omega,hw,Option.getD_some] at b
      omega

theorem step_lt {w v : List ℕ} (h : Legal w) (step : raw.Step v w) : v < w := by
  obtain ⟨d,ne,e⟩ := step
  let n := w.length-1
  have len : w.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
  obtain ⟨vl,_,before,last⟩ := shape h len e
  have pre : v.take n = w.take n := by
    apply List.ext_getElem
    · simp only [List.length_take];omega
    intro i hi hi'
    have u : i < n := by simp only [List.length_take] at hi;omega
    have cmp := before i u
    rw [List.getElem?_eq_getElem (by omega : i < v.length),
      List.getElem?_eq_getElem (by omega : i < w.length)] at cmp
    rw [List.getElem_take,List.getElem_take]
    exact Option.some.inj cmp
  rw [← List.take_append_drop n v,← List.take_append_drop n w,pre]
  change List.Lex (· < ·) _ _
  apply List.Lex.append_left
  have wn : n < w.length := by omega
  rw [List.drop_eq_getElem_cons wn]
  rcases vl.eq_or_lt with eq | lt
  · rw [List.drop_eq_nil_of_le eq.ge];exact .nil
  · rw [List.drop_eq_getElem_cons lt]
    have z := last lt
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem wn] at z
    exact .rel (Nat.lt_of_succ_le z.le)

def entry (w : List ℕ) := ∃ n : ℕ, w = [1,n+2]
abbrev Standard := raw.Generated entry
abbrev Term := {w // Standard w}
def program : VM Term ℕ := raw.generated entry
abbrev WordLt (a b : Term) := a.val < b.val

theorem legal {w} (s : Standard w) : Legal w := by
  induction s with
  | start h =>
    obtain ⟨n,rfl⟩ := h
    simp [Legal]
  | next _ e ih => exact preserves ih e

theorem sound : program.Sound WordLt :=
  fun _ y e => step_lt (legal y.property) e

theorem total (x : Term) (ne : x.val ≠ []) (d : ℕ) :
    ∃ y, program.exec x d y ∧ WordLt y x := by
  obtain ⟨v,e⟩ := progress (legal x.property) ne d
  exact ⟨⟨v,.next x.property ⟨d,e⟩⟩,e,step_lt (legal x.property) ⟨d,e⟩⟩

end Googology.Y.One
