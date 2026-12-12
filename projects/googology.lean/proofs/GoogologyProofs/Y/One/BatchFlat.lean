import GoogologyProofs.Y.One.BatchRank

namespace Googology.Y.One.Batch
open Period

def tile (v : List ℕ) := [2,5] ++ (v.map Nat.succ).map Nat.succ

theorem rooted {v : List ℕ} (h : ∀ i, i < v.length → 0 < (initial v).value i) :
    Rooted (tile v) 2 := by
  refine ⟨by decide,rfl,fun i hi l => ?_⟩
  cases i with
  | zero => contradiction
  | succ i =>
    cases i with
    | zero => exact show 2 < 5 by decide
    | succ i =>
      simp [tile] at l
      have b := h i l
      simp [initial,List.getElem?_eq_getElem l] at b
      simp [tile,List.getElem?_eq_getElem l,b]

theorem twice {v : List ℕ} (g : Flat.Standard v) {n} (len : v.length = n+1)
    (b : 1 < (initial v).value n) (p : List ℕ) (d : ℕ) :
    instruction (p ++ tile v) d = some (p ++ tile (Flat.instruction v d)) := by
  let u := push [] v
  have pos (k) (l : k < v.length) : 0 < (initial v).value k := by
    obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp g
    simp only [initial,List.getElem?_eq_getElem l,Zero.word_get,Option.getD_some]
    exact Zero.positive _ _ _
  have ht : ((initial v).col n).height = 1 ∧ (initial v).roof n = 1 := by
    obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp g
    rw [Zero.word_length] at len
    obtain ⟨c,r⟩ := flat_column x n (by omega)
    refine ⟨?_,r⟩
    have h := (BM4.below_seed_iff _ _).mp x.property n (by omega)
    have t := c.height
    by_contra no
    have z : ((initial (Zero.word x.val.val)).col n).height = 0 := by omega
    have f := (initial (Zero.word x.val.val)).cap n
    rw [z,r] at f
    change (initial (Zero.word x.val.val)).value n = 1 at f
    omega
  let m := initial v
  let j := (m.col n).parent 0
  have l : j < n := m.backward n _ (by rw [ht.1];decide)
  have edge : m.parent n = some j := m.edge n 0 (by rw [ht.1];decide)
  have val (i) (h : i < v.length) : (initial u).value i = m.value i + 1 := by
    simpa only [List.length_nil,Nat.zero_add] using value [] v h
  have q : (initial u).parent n = some j := by
    rw [Layer.parent,val _ (by omega)]
    simpa only [List.length_nil,Nat.zero_add] using seek [] v pos (i := n) (j := j) (by omega) _ edge
  have split := m.split_value n 0 (by rw [ht.1];decide)
  rw [show 0+1 = (m.col n).height from ht.1.symm,m.cap,ht.2] at split
  change m.value n = 1 + m.value j at split
  have same : (initial u).value n = 1 + (initial u).value j := by
    rw [val n (by omega),val j (by omega),split,Nat.add_assoc]
  obtain ⟨height,_,roof⟩ := tip q same
  have size : u.length = n+1 := by simp [u,push,len]
  have pp (i) (h : i < u.length) : 0 < (initial u).value i := by
    rw [size] at h
    rw [val _ (by omega)];omega
  have eq := shifted pp size height roof (p ++ [2,5]) d
  have first : instruction u d = some (push [] (Flat.instruction v d)) := flat g len b [] d
  rw [first,Option.map_some] at eq
  simpa [push,u,tile] using eq

end Googology.Y.One.Batch
