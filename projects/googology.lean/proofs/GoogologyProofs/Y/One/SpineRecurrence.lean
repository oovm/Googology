import GoogologyProofs.Y.One.SpineRootGap

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m l a j : ℕ}

def Often (P : ℕ → Prop) := ∀ n, ∃ k ≥ n, P k

theorem Often.split {P Q : ℕ → Prop} (h : Often (fun k => P k ∨ Q k)) :
    Often P ∨ Often Q := by
  by_cases p : Often P
  · exact .inl p
  unfold Often at p
  push Not at p
  obtain ⟨n,no⟩ := p
  right
  intro m
  obtain ⟨k,lo,e⟩ := h (max n m)
  exact ⟨k,by omega,e.resolve_left (no k (by omega))⟩

theorem Often.bounded {f : ℕ → Option ℕ} (h : Often (fun k => ∃ j < a, f k = some j)) :
    ∃ j < a, Often (fun k => f k = some j) := by
  induction a with
  | zero =>
    obtain ⟨_,_,_,lt,_⟩ := h 0
    omega
  | succ a ih =>
    have e : Often (fun k => (∃ j < a, f k = some j) ∨ f k = some a) := by
      intro n
      obtain ⟨k,lo,j,lt,p⟩ := h n
      refine ⟨k,lo,?_⟩
      rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|b
      · exact .inr p
      · exact .inl ⟨j,b,p⟩
    rcases Often.split e with small|last
    · obtain ⟨j,b,g⟩ := ih small
      exact ⟨j,by omega,g⟩
    · exact ⟨a,by omega,last⟩

theorem Cut.recurrent_root (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (fun k => tip (x k) = a+1)) :
    ∃ j < (x m).dropLast.length, Often (fun k => RowScan.root (x k) = some j) := by
  obtain ⟨n,seed⟩ := c.seed
  apply Often.bounded (f := fun k => RowScan.root (x k))
  intro b
  obtain ⟨q,lo,low⟩ := many (max m b)
  obtain ⟨l,lt,again⟩ := many (q+1)
  have pq := c.trace.keep seed (show m ≤ q by omega)
  have ql := c.trace.keep seed (show q+1 ≤ l by omega)
  have fixed := (c.critical q).toNode.settle (c.trace.step q)
  rw [low,Nat.add_sub_cancel] at fixed
  obtain ⟨u,eu⟩ := pq
  obtain ⟨v,ev⟩ := fixed.trans ql
  have seen : ∃ t : Word, (x m).dropLast ++ t = (x l).dropLast ∧ a ∈ t :=
    ⟨u ++ [a] ++ v,by rw [← List.append_assoc,← List.append_assoc,eu,ev],by simp⟩
  obtain ⟨k,le,h⟩ := c.return_root pos f (by omega : m ≤ l) seen again
  exact ⟨k,by omega,h⟩

theorem Missing.floor (h : Missing x a m) : AboveFrom x (a+1) m :=
  fun k le => ⟨(h k le).2.1,(h k le).2.2⟩

theorem Cut.fixed_dichotomy (c : Cut x i r) (h : Missing x a m) :
    (∃ l, ∀ k ≥ l, a+2 < tip (x k)) ∨
    (∃ j < (x m).dropLast.length, Often (fun k => RowScan.root (x k) = some j)) := by
  by_cases many : Often (fun k => tip (x k) = a+2)
  · exact .inr (c.recurrent_root (Nat.succ_pos a) h.floor many)
  unfold Often at many
  push Not at many
  obtain ⟨l,no⟩ := many
  exact .inl ⟨max l m,fun k le => by
    have := (h k (by omega)).2.1
    have := no k (by omega)
    omega⟩

end Googology.Y.One.Spine
