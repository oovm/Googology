import GoogologyProofs.Y.One.SpineRootMinimum

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m j k : ℕ}

def Returns (x : ℕ → Word) (j : ℕ) :=
  Often (fun k => RowScan.root (x k) = some j)

theorem Cut.seen_later (c : Cut x i r) (many : Often (Settles x a)) (m : ℕ) :
    ∃ l ≥ m, ∀ k ≥ l, ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ a ∈ t := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨q,lo,t,eq,mem⟩ := many m
  obtain ⟨u,eu⟩ := c.trace.keep seed lo
  refine ⟨q+1,by omega,fun k le => ?_⟩
  obtain ⟨v,ev⟩ := c.trace.keep seed le
  exact ⟨u ++ t ++ v,by rw [← List.append_assoc,← List.append_assoc,eu,eq,ev],by simp [mem]⟩

theorem Cut.root_below (c : Cut x i r) (many : Often (Settles x a))
    (ret : Returns x j) (bound : j < (x m).dropLast.length) :
    (initial (x m)).value j < a := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨l,lo,seen⟩ := c.seen_later many m
  obtain ⟨k,le,hit⟩ := ret l
  obtain ⟨t,e,mem⟩ := seen k le
  obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp mem
  let b := (x m).dropLast.length+q
  have inside : b < (x k).dropLast.length := by rw [← e];simp [b,hq]
  have lt : j < b := by unfold b;omega
  have v := (c.critical k).toNode.root_minimum hit lt
    (inside.trans_le (List.dropLast_prefix _).length_le)
  rw [c.trace.column seed (lo.trans le) (by rwa [← List.length_dropLast] : j < (x m).length-1),
    prefix_value_eq (List.dropLast_prefix _) inside,← e] at v
  simpa [b,initial,List.getElem?_append_right,List.getElem?_eq_getElem hq] using v

/-- Every recurrent root lies in the same finite prefix, even when
intermediate steps select arbitrarily distant columns. -/
theorem Cut.root_band (c : Cut x i r) (f : AboveFrom x a m) (many : Often (Settles x a))
    (ret : Returns x j) : j < (x m).dropLast.length ∧ (initial (x m)).value j < a := by
  obtain ⟨n,seed⟩ := c.seed
  let l := m+j+2
  have len : l ≤ (x l).length := (c.trace.grows seed).id_le l
  have bound : j < (x l).dropLast.length := by rw [List.length_dropLast];unfold l at *;omega
  have lt := c.root_below many ret bound
  suffices h : j < (x m).dropLast.length from ⟨h,c.root_below many ret h⟩
  by_contra! ge
  obtain ⟨t,e,hi⟩ := f.extend (show m ≤ l by unfold l;omega)
  have ix : j-(x m).dropLast.length < t.length := by rw [← e,List.length_append] at bound;omega
  rw [prefix_value_eq (List.dropLast_prefix _) bound,← e] at lt
  simp only [initial,List.getElem?_append_right ge,List.getElem?_eq_getElem ix,Option.getD_some] at lt
  exact (hi _ (List.getElem_mem ix)).not_gt lt

theorem Cut.high_returns (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) (ret : Returns x j) :
    Often (fun k => a+1 < tip (x k) ∧ ¬Plain (x k) ∧ RowScan.root (x k) = some j) := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨l,lo,seen⟩ := c.seen_later many m
  obtain ⟨bound,lt⟩ := c.root_band f many ret
  intro b
  obtain ⟨k,le,hit⟩ := ret (max l b)
  have mk : m ≤ k := by omega
  have g := (c.critical k).toNode
  have val := c.trace.column seed mk (by rwa [← List.length_dropLast] : j < (x m).length-1)
  have top := (f k mk).1
  have noncopy : ¬Plain (x k) := by
    intro pl
    have h := pl.root_value g hit
    omega
  refine ⟨k,by omega,lt_of_le_of_ne top ?_,noncopy,hit⟩
  intro eq
  obtain ⟨v,e,bound⟩ := f.extend mk
  obtain ⟨w,h,mem⟩ := seen k (by omega)
  obtain rfl := List.append_cancel_left (e.trans h.symm)
  obtain ⟨u,t,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  apply noncopy
  refine ⟨(x m).dropLast ++ u,a,t,pos,?_,?_⟩
  · exact fun y hy => lt_of_le_of_ne (bound.2.2 y hy) (by rintro rfl;contradiction)
  rw [List.append_assoc (x m).dropLast u,e,eq];exact word_tip g

end Googology.Y.One.Spine
