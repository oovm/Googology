import GoogologyProofs.Y.One.SpineProbeGap

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f s v z w : Word} {a b q d row : ℕ}

/-- A supported anchor two below the marker, with no intervening
entry below the marker. -/
def NearAnchor (p : Word) (a : ℕ) : Prop :=
  ∃ f s : Word, ∃ h, a = h+2 ∧ p = f ++ h :: s ∧ Chain f h ∧ ∀ y ∈ s, a ≤ y

theorem NearAnchor.extend (anchor : NearAnchor p a) (high : ∀ y ∈ s, a ≤ y) :
    NearAnchor (p ++ s) a := by
  obtain ⟨f,t,h,rfl,rfl,ch,hi⟩ := anchor
  exact ⟨f,t ++ s,h,rfl,by simp,ch,List.forall_mem_append.mpr ⟨hi,high⟩⟩

theorem NearAnchor.controls (anchor : NearAnchor p a)
    (g : Node (p ++ (a :: z) ++ [b+1])) (high : ∀ y ∈ z, a ≤ y) (big : a ≤ b)
    (plan : Profile (p ++ (a :: z) ++ [b+1]) q d row) (left : q < p.length) :
    d = 0 ∧ row = 1 ∧ (initial p).next.value q = 1 ∧ (initial p).value q + 2 = a := by
  let w := p ++ (a :: z) ++ [b+1]
  obtain ⟨f,s,h,ha,form,ch,hi⟩ := anchor
  have pre : p <+: w := ⟨_,List.append_assoc _ _ _ |>.symm⟩
  have first : f ++ [h] <+: p := ⟨s,by simp [form]⟩
  have fp : f.length < p.length := by rw [form];simp
  have eq : w.dropLast = f ++ h :: (s ++ a :: z) := by
    unfold w
    rw [List.dropLast_concat,form]
    simp
  have above : ∀ y ∈ s ++ a :: z, h < y := List.forall_mem_append.mpr
    ⟨fun y hy => by have := hi _ hy;omega,List.forall_mem_cons.mpr
      ⟨by omega,fun y hy => by have := high _ hy;omega⟩⟩
  have tipEq : tip w = b+1 := tip_end _ _
  have hit := plan.hit (legal g.std)
  have lo := anchor_lower (w := w) g eq ch above (by omega) hit
  have mark : p.length < w.length := by simp [w]
  have val : (initial w).value p.length = a := by
    rw [prefix_value_eq (List.dropLast_prefix w) (by simp [w])]
    simp [w,initial]
  have low := g.root_minimum hit left mark
  have id : q = f.length := by
    apply le_antisymm _ lo
    by_contra! lt
    have bound : a ≤ (initial p).value q := by
      rw [form] at left ⊢
      have ix : q-f.length-1 < s.length := by simp at left;omega
      have gt := hi _ (List.getElem_mem ix)
      have step : q-f.length = q-f.length-1+1 := by omega
      change a ≤ (f ++ h :: s)[q]?.getD 1
      rw [List.getElem?_append_right lt.le,step,List.getElem?_cons_succ,
        List.getElem?_eq_getElem ix,Option.getD_some]
      exact gt
    rw [prefix_value_eq pre left,val] at low
    omega
  have vq : (initial w).value q = h := by
    rw [id,prefix_value_eq (first.trans pre) (by simp)];simp [initial]
  have unit : (initial w).next.value q = 1 := by
    rw [id,prefix_difference (first.trans pre) (by simp)]
    exact ch.unit (prefix_standard g.std (first.trans pre))
  have hard : ¬Plain w := by
    intro pl
    have e : (initial w).value q + 1 = tip w := pl.root_value g hit
    omega
  have cases := g.profile_two plan hard left mark (val.trans (by rw [vq,ha]))
  obtain ⟨hd,hr,_⟩ := cases.resolve_right fun c => c.2.2 unit
  exact ⟨hd,hr,by rwa [← prefix_difference pre left],by rw [← prefix_value_eq pre left,vq,ha]⟩

theorem NearAnchor.forces (anchor : NearAnchor p a)
    (g : Node (p ++ (a :: z) ++ [b+1])) (high : ∀ y ∈ z, a < y) (big : a < b)
    (plan : Profile (p ++ (a :: z) ++ [b+1]) q d row) (left : q < p.length) :
    d = 0 ∧ row = 1 ∧ (initial p).next.value q = 1 := by
  obtain ⟨hd,hr,one,_⟩ := anchor.controls g (fun y hy => (high y hy).le) big.le plan left
  exact ⟨hd,hr,one⟩

end Googology.Y.One.Spine
