import GoogologyProofs.Y.One.SpineDepthTwo

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {n b j k l d u q : ℕ}

/-- A settled right column continues to pay for every later search
returning to its left, even if the tips tend to infinity. -/
theorem Trace.cost (t : Trace x i r) (z : x 0 = [1,n+3])
    (le : l ≤ k) (lo : j < q) (hi : q < (x l).dropLast.length)
    (h : Profile (x k) j d u) :
    (initial (x l)).value j + d + u + 1 ≤ (initial (x l)).value q := by
  have inside := hi.trans_le ((t.keep z le).trans (List.dropLast_prefix _)).length_le
  have s := (t.node z k).profile_bound h lo inside
  rw [List.length_dropLast] at hi
  rwa [t.column z le (lo.trans hi),t.column z le hi] at s

/-- Recurrence of a column forces recurrence of a single pair of
native search coordinates, without any boundedness hypothesis on the tips. -/
theorem Trace.fixed_profile (t : Trace x i r) (z : x 0 = [1,n+3]) (ret : Returns x j) :
    ∃ d u, Often (fun k => Profile (x k) j d u) := by
  let m := j+3
  have size : m ≤ (x m).length := (t.grows z).id_le m
  have inside : j+1 < (x m).dropLast.length := by rw [List.length_dropLast];unfold m at *;omega
  let a := (initial (x m)).value (j+1)
  have p : Often (fun k => ∃ d < a, ∃ u < a, Profile (x k) j d u) := by
    intro l
    obtain ⟨k,lo,hit⟩ := ret (max m l)
    obtain ⟨d,u,h⟩ := (t.node z k).profile hit
    have s := t.cost z (le_trans (le_max_left _ _) lo) (by omega : j < j+1) inside h
    exact ⟨k,by omega,d,by unfold a;omega,u,by unfold a;omega,h⟩
  obtain ⟨d,_,p⟩ := p.finite_choice
  obtain ⟨u,_,p⟩ := p.finite_choice
  exact ⟨d,u,p⟩

/-- An occurrence of the recurrent minimum after l supplies a
single permanent witness for all returns to all recurrent columns. -/
theorem Cut.floor_column (c : Cut x i r) (f : AboveFrom x b l)
    (many : Often (Settles x b)) :
    ∃ q ≥ l, ∀ k > q, (x l).dropLast.length ≤ (x q).length-1 ∧
      (x q).length-1 < (x k).length ∧ (initial (x k)).value ((x q).length-1) = b := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨q,le,hit⟩ := (c.trace.often_minimum_iff z f).mp many l
  refine ⟨q,le,fun k lt => ?_⟩
  have large : (x q).length < (x k).length := c.trace.grows z lt
  have eq := c.trace.fixed_tip z lt
  have len := (c.trace.keep z le).length_le
  rw [List.length_dropLast (xs := x q)] at len
  exact ⟨len,by omega,Nat.succ.inj (eq.trans hit)⟩

def Budget (w : Word) (j b d u : ℕ) : Prop :=
  0 < d+u ∧ (initial w).value j + d + u + 1 ≤ b ∧
  (b = (initial w).value j + 2 →
    (d = 0 ∧ u = 1 ∧ (initial w).next.value j = 1) ∨
    (d = 1 ∧ u = 0 ∧ (initial w).next.value j ≠ 1))

theorem Cut.late_budget (c : Cut x i r) (f : AboveFrom x b l) (many : Often (Settles x b)) :
    ∃ q ≥ l, ∀ k > q, ∀ j, Returns x j → ∀ d u, Profile (x k) j d u →
      Budget (x l) j b d u := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨q,le,atFloor⟩ := c.floor_column f many
  refine ⟨q,le,fun k lt j ret d u h => ?_⟩
  obtain ⟨lo,hi,val⟩ := atFloor k lt
  obtain ⟨live,below⟩ := c.root_band f many ret
  have lk := le.trans lt.le
  have g := (c.critical k).toNode
  have left := live.trans_le lo
  have same := c.trace.column z lk (by rwa [← List.length_dropLast] : j < (x l).length-1)
  have diff := (prefix_difference ((c.trace.keep z lk).trans (List.dropLast_prefix _)) live).trans
    (prefix_difference (List.dropLast_prefix (x l)) live).symm
  have hard : ¬Plain (x k) := by
    intro pl
    have eq := pl.root_value g (h.hit (legal g.std))
    have top := (f k lk).1
    omega
  have bound := g.profile_bound h left hi
  rw [same,val] at bound
  refine ⟨h.positive g hard,bound,fun two => ?_⟩
  rw [← diff]
  exact g.profile_two h hard left hi (by rw [same,val,two])

end Googology.Y.One.Spine
