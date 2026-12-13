import GoogologyProofs.Y.One.SpineCopyFault

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m : ℕ}

/-- The last floor marker can be required to lie beyond any prescribed
address. Earlier markers may remain in the prefix. -/
theorem Cut.far_mark (c : Cut x i r) (f : AboveFrom x a m)
    (many : Often (Settles x a)) (b : ℕ) :
    ∃ l ≥ m, ∃ u s : Word, b ≤ u.length ∧ (∀ y ∈ u, a ≤ y) ∧
      (∀ y ∈ s, a < y) ∧ x l = (x m).dropLast ++ u ++ (a :: s) ++ [a+1] := by
  obtain ⟨n,z⟩ := c.seed
  let e := (x m).dropLast.length + b + m + 1
  have me : m ≤ e := by unfold e;omega
  have size : (x m).dropLast.length + b ≤ (x e).dropLast.length := by
    have grow : e ≤ (x e).length := (c.trace.grows z).id_le e
    rw [List.length_dropLast (xs := x e)]
    unfold e at *
    omega
  obtain ⟨q,eq,seen⟩ := c.seen_later many e
  obtain ⟨l,ql,low⟩ := (c.trace.often_minimum_iff z f).mp many q
  obtain ⟨v,ev,hv⟩ := f.extend me
  obtain ⟨w,ew,hw⟩ := (f.later me).extend (eq.trans ql)
  obtain ⟨t,et,mem⟩ := seen l ql
  obtain rfl := List.append_cancel_left (ew.trans et.symm)
  obtain ⟨u,s,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at hw
  refine ⟨l,by omega,v ++ u,s,?_,List.forall_mem_append.mpr ⟨hv,hw.1⟩,?_,?_⟩
  · rw [← ev,List.length_append] at size
    rw [List.length_append]
    omega
  · exact fun y hy => lt_of_le_of_ne (hw.2.2 y hy) (by rintro rfl;contradiction)
  · rw [← List.append_assoc (x m).dropLast v,ev,List.append_assoc (x e).dropLast u,ew,← low]
    exact word_tip (c.critical l).toNode

/-- The threshold b controls both time and the first differing digit,
not just the length of the word at the return. -/
def FarFault (x : ℕ → Word) (i r : ℕ → ℕ) (a m b q d row : ℕ) : Prop :=
  ∃ l k j, m ≤ l ∧ b ≤ l ∧ l < k ∧ b < j ∧
    ∃ u s : Word, (∀ y ∈ u, a ≤ y) ∧ (∀ y ∈ s, a < y) ∧
      x l = (x m).dropLast ++ u ++ (a :: s) ++ [a+1] ∧
      CopyFault x i r ((x m).dropLast ++ u) s a l k j q d row

theorem Cut.far_fault (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) (b : ℕ) :
    ∃ q < (x m).dropLast.length, ∃ d < a, ∃ row < a, FarFault x i r a m b q d row := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨l,ml,u,s,size,ins,hi,form⟩ := c.far_mark f many (b+(x b).length)
  have bl : b ≤ l := by
    by_contra! lt
    have shorter : (x l).length < (x b).length := c.trace.grows z lt
    rw [form] at shorter
    simp only [List.length_append,List.length_cons] at shorter
    omega
  obtain ⟨k,lk,j,q,d,row,fault⟩ := c.copy_fault pos hi form (f.later (by omega))
  have old := fault.pinned ins
  obtain ⟨_,_,budget,_,dist,_⟩ := fault.bounds
  rw [List.length_append] at dist
  exact ⟨q,old,d,by omega,row,by omega,l,k,j,ml,bl,lk,by omega,u,s,ins,hi,form,fault⟩

theorem Cut.fixed_fault (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) :
    ∃ q < (x m).dropLast.length, ∃ d < a, ∃ row < a,
      Often (fun b => FarFault x i r a m b q d row) := by
  have all : Often (fun b => ∃ q < (x m).dropLast.length, ∃ d < a, ∃ row < a,
      FarFault x i r a m b q d row) := fun b => ⟨b,le_rfl,c.far_fault pos f many b⟩
  obtain ⟨q,hq,ret⟩ := Often.finite_choice (P := fun b q =>
    ∃ d < a, ∃ row < a, FarFault x i r a m b q d row) all
  obtain ⟨d,hd,rep⟩ := Often.finite_choice (P := fun b d =>
    ∃ row < a, FarFault x i r a m b q d row) ret
  exact ⟨q,hq,d,hd,Often.finite_choice (P := fun b row => FarFault x i r a m b q d row) rep⟩

end Googology.Y.One.Spine
