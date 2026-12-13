import GoogologyProofs.Y.One.FrameTower

namespace Googology.Y.One.Level
open Spine
open Nest (up)

abbrev Job := ℕ × Word

/-- A level n job has implicit header [1,...,n+2]. A delimiter can be
removed, and a trailing n+4 can be handled without generating copies. -/
inductive Edge : Job → Job → Prop
  | left {n p s} : Above (n+1) p → Above (n+2) s →
      Edge (n,p) (n,p ++ (n+3) :: s)
  | right {n p s} : Above (n+1) p → Above (n+2) s →
      Edge (n+1,s) (n,p ++ (n+3) :: s)
  | promote {n s} : Above (n+2) s → ∀ i, Edge (n+i,up i s) (n,s ++ [n+4])
  | native {n s t} : Above (n+2) s → n+4 < tip s → (vm (n+1)).Step t s →
      Edge (n,t) (n,s)

def machine : VM Job Unit where
  exec x _ y := Edge y x

def Ready (j : Job) := Acc (vm (j.1+1)).Step j.2

variable {n : ℕ} {p s t : Word}

theorem alternatives (h : Above (n+1) s) :
    Above (n+2) s ∨ ∃ p t, s = p ++ (n+3) :: t ∧ Above (n+1) p ∧ Above (n+2) t := by
  induction s using List.reverseRecOn with
  | nil => exact .inl (by simp [Above])
  | append_singleton s a ih =>
    have hs : Above (n+1) s := fun _ m => h _ (List.mem_append_left _ m)
    have ha := h a (by simp)
    rcases (show n+3 ≤ a by omega).eq_or_lt with rfl|lt
    · exact .inr ⟨s,[],rfl,hs,by simp [Above]⟩
    rcases ih hs with g|⟨p,t,rfl,l,r⟩
    · exact .inl (List.forall_mem_append.mpr ⟨g,by simpa using lt⟩)
    exact .inr ⟨p,t ++ [a],by simp,l,List.forall_mem_append.mpr ⟨r,by simpa using lt⟩⟩

theorem restore (h : Above (n+1) s) (a : Acc machine.Step (n,s)) :
    Acc (vm (n+1)).Step s := by
  suffices ∀ j : Job, Acc machine.Step j → Above (j.1+1) j.2 → Ready j from this _ a h
  intro j b
  induction b with
  | intro j _ ih =>
    obtain ⟨n,s⟩ := j
    intro live
    change Above (n+1) s at live
    change Acc (vm (n+1)).Step s
    rcases alternatives live with high|⟨p,t,rfl,left,right⟩
    · cases s using List.reverseRecOn with
      | nil => exact (stop _).choose
      | append_singleton s z =>
        have gz := high z (by simp)
        rcases (show n+4 ≤ z by omega).eq_or_lt with rfl|gt
        · have g : Above (n+2) s := fun _ m => high _ (List.mem_append_left _ m)
          apply (promotion g).mpr
          intro i
          rw [show n+1+i = n+i+1 by omega]
          have c : Above (n+i+1) (up i s) := by
            rw [show n+i+1 = n+1+i by omega];exact g.down.raise i
          exact ih (n+i,up i s) ⟨(),.promote g i⟩ c
        have big : n+4 < tip (s ++ [z]) := by rwa [tip_end]
        constructor
        rintro y ⟨d,e⟩
        obtain ⟨v,gv,r,_⟩ := call live (by omega) d
        obtain rfl := unique (by omega) e r
        exact ih (n,y) ⟨(),.native high big ⟨d,e⟩⟩ gv
    · exact (split left right).mpr
        ⟨ih (n,p) ⟨(),.left left right⟩ left,ih (n+1,t) ⟨(),.right left right⟩ right⟩

end Googology.Y.One.Level
