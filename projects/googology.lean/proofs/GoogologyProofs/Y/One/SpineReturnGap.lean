import GoogologyProofs.Y.One.SpineRootSeparation

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a b j q m l : ℕ}

/-- A nonperiodic return tests every column which has already settled
to the right of that root, including the other recurrent roots. -/
theorem Cut.return_gap (c : Cut x i r) (f : AboveFrom x b l) (pos : 0 < b)
    (many : Often (Settles x b)) (ret : Returns x j)
    (lt : j < q) (hi : q < (x m).dropLast.length) :
    (initial (x m)).value j + 1 < (initial (x m)).value q := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨k,le,_,hard,hit⟩ := c.high_returns pos f many ret m
  have h := hi.trans_le ((c.trace.keep z le).trans (List.dropLast_prefix _)).length_le
  have gap := (c.critical k).toNode.root_separation hit hard lt h
  rw [c.trace.column z le (by rw [List.length_dropLast] at hi;omega : j < (x m).length-1),
    c.trace.column z le (by rwa [← List.length_dropLast] : q < (x m).length-1)] at gap
  exact gap

theorem Cut.return_ceiling (c : Cut x i r) (f : AboveFrom x b l) (pos : 0 < b)
    (many : Often (Settles x b)) (ret : Returns x j) :
    (initial (x l)).value j + 1 < b := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨k,le,low⟩ := (c.trace.often_minimum_iff z f).mp many l
  have jlow := (c.root_band f many ret).1
  have lt : j < (x k).length-1 := by
    rw [← List.length_dropLast]
    exact jlow.trans_le (c.trace.keep z le).length_le
  have hi : (x k).length-1 < (x (k+1)).dropLast.length := by
    have grow : (x k).length < (x (k+1)).length := c.trace.grows z (Nat.lt_succ_self k)
    have live := List.length_pos_iff.mpr (c.critical k).single.1
    rw [List.length_dropLast];omega
  have gap := c.return_gap f pos many ret lt hi
  rw [c.trace.column z (Nat.le_succ_of_le le)
    (by rwa [← List.length_dropLast] : j < (x l).length-1)] at gap
  have settled := c.trace.fixed_tip z (Nat.lt_succ_self k)
  change (initial (x (k+1))).value ((x k).length-1) + 1 = tip (x k) at settled
  omega

/-- The supported anchor gives a lower bound for every recurrent
root, even if the actual recurrent digit is above the missing level. -/
theorem Cut.return_base (c : Cut x i r) (h : Missing x a m) (lo : 2 ≤ a)
    (ret : Returns x j) (live : j < (x l).dropLast.length) :
    a-1 ≤ (initial (x l)).value j := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨k,le,hit⟩ := ret (max m l)
  have mk : m ≤ k := by omega
  have lk : l ≤ k := by omega
  have g := (c.critical k).toNode
  have pre := c.trace.keep z (Nat.zero_le k)
  rw [z] at pre
  obtain ⟨p,s,form,high,ch⟩ := anchor_form g (h k mk).1 pre
  have before : p.length ≤ j := by
    rcases ch with rfl|ch
    · simp
    exact anchor_lower g form ch (fun y hy => by have := high y hy;omega)
      (by have := (h k mk).2.1;omega) hit
  have inside := live.trans_le (c.trace.keep z lk).length_le
  rw [← c.trace.column z lk (by rwa [← List.length_dropLast] : j < (x l).length-1),
    prefix_value_eq (List.dropLast_prefix _) inside,form]
  rw [form] at inside
  rcases before.eq_or_lt with eq|lt
  · rw [← eq];simp [initial]
  exact (Insert.above (p := p) (a := a-1) (s := s)
    (fun y hy => by have := high y hy;omega) lt inside).le

theorem Cut.unique_return (c : Cut x i r) (h : Missing x a m) (lo : 2 ≤ a)
    (f : AboveFrom x b l) (many : Often (Settles x b)) (ab : a < b) (near : b ≤ a+2)
    (rj : Returns x j) (rq : Returns x q) : j = q := by
  have pos : 0 < b := by omega
  have hj := (c.root_band f many rj).1
  have hq := (c.root_band f many rq).1
  have lj := c.return_base h lo rj hj
  have lq := c.return_base h lo rq hq
  have uj := c.return_ceiling f pos many rj
  have uq := c.return_ceiling f pos many rq
  rcases lt_trichotomy j q with lt|eq|gt
  · have := c.return_gap f pos many rj lt hq;omega
  · exact eq
  · have := c.return_gap f pos many rq gt hj;omega

end Googology.Y.One.Spine
