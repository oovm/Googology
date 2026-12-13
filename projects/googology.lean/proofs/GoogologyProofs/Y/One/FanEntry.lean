import GoogologyProofs.Y.One.FanStep

namespace Googology.Y.One.Fan
open Nest Track Ribbon Batch

structure At (m : Layer) (j t : ℕ) : Prop where
  gap : m.next.value j = t
  ht : (m.col j).height = 2
  cap : m.roof j = 1

variable {v w p : Word} {t z r i : ℕ} {P : Pred} {g : ℕ → Word}

theorem entry (a : Path t z r t v) (hz : 2 ≤ z) (ht : 2 ≤ t) (tail : Word)
    (u : (initial (p ++ v ++ [z+r] ++ tail)).next.value p.length + 1 = t) :
    At (initial (p ++ v ++ [z+r] ++ tail)) (p ++ v).length t := by
  let m := initial (p ++ v ++ [z+r] ++ tail)
  let j := (p ++ v).length
  obtain ⟨q,_,e,b,c⟩ := locate (p := p) a hz ht ([z+r] ++ tail) (by rw [List.append_assoc]) u
  have mid : m.value j = z+r := by
    simp only [m,j,List.append_assoc (p ++ v),initial,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have par : m.parent j = some (p.length+q) := by
    rw [Layer.parent,mid,show j = _ from List.length_append];exact e
  obtain ⟨d,f⟩ := back ht u par (mid.trans b.symm) c
  have upper : m.next.parent j = some p.length := by rw [Layer.parent,d];exact f
  obtain ⟨h,_,cap⟩ := Period.tip upper (by rw [d,Nat.add_comm 1,u])
  refine ⟨d,?_,?_⟩
  change (m.col j).height = 2
  unfold Layer.col
  rw [Layer.climb,par];exact congrArg Nat.succ h
  change m.roof j = 1
  unfold Layer.roof
  rw [Layer.climb,par];exact cap

theorem at_start (a : Path t z r t v) (hz : 2 ≤ z) (ht : 2 ≤ t)
    (x : Batch.Rooted w 1)
    (u : (initial (p ++ v ++ up (z+r-1) w)).next.value p.length + 1 = t) :
    At (initial (p ++ v ++ up (z+r-1) w)) (p ++ v).length t := by
  obtain ⟨s,e⟩ : ∃ s, w = 1 :: s := by
    have y := x.2.1
    cases w with
    | nil => simp at y
    | cons k l => simp at y;subst k;exact ⟨_,rfl⟩
  have h : up (z+r-1) w = [z+r] ++ up (z+r-1) s := by simp [e,up];omega
  rw [h,← List.append_assoc] at u ⊢
  exact entry a hz ht _ u

noncomputable section

def RunsAt (t : ℕ) (w : Word) (g : ℕ → Word) :=
  ∀ s p, Sequence.Legal (p ++ up (s+1) w) →
    At (initial (p ++ up (s+1) w)) p.length t → ∀ d,
    instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (g d))

theorem limit (m : Good i P) (a : Rooted w 1) (run : RunsAt (i+2) w g)
    (sub : ∀ d, Stable P (g d)) : Stable P w := by
  intro p c
  refine m.1.check (append_positive (m.1.positive c) (Nest.positive a)) ?_
  intro r b f t z view
  subst b
  have h := m.1.positive c
  have ok := pos t (by omega) (append_positive h (Nest.positive a))
  cases i with
  | zero =>
    refine Scope.ranked_limit (g := fun d => f (p ++ g d)) ok ?_ (fun d => view _ (sub d _ c))
    intro k s q ctx hw d
    rw [up,← Ribbon.raised,translate t,suffix,← List.append_assoc] at hw ⊢
    rw [show up s (block k (f (p ++ g d))) = block (k+s) (f (p ++ g d)) from
      (Ribbon.raised _ _ _).symm,translate t,suffix,← List.append_assoc]
    have e : k+s+3+r = k+s+2+r+1 := by omega
    rw [e] at hw ⊢
    refine run (k+s+2+r) _ hw ?_ d
    rw [show k+s+2+r+1 = k+s+2+(2+r)-1 by omega]
    refine at_start (block_path t h _) (by omega) le_rfl a ?_
    obtain ⟨ht,cap⟩ := Tower.root_shape (Ribbon.rooted _ (pos t le_rfl h)) ctx hw
    rw [← Layer.cap,ht] at cap
    rw [show k+s+2+(2+r)-1 = k+s+2+r+1 by omega]
    exact congrArg Nat.succ cap
  | succ i =>
    refine ⟨ok,fun Q l => local_limit (flatten l.1) (root_wrap (by omega) _)
      (g := fun d => wrap (i+3) (f (p ++ g d))) ?_ (fun d => (view _ (sub d _ c)).2 _ l)⟩
    intro s q hw u d
    have e (x) : up (s+1) (wrap (i+3) (f (p ++ x))) =
        up (s+1) (wrap (i+3) (f p)) ++ up (s+(i+3+r)+1) x := by
      rw [translate t,wrap_plus,show up (s+1) (wrap (i+3) (f p) ++ up (i+3) (up r x)) =
        up (s+1) (wrap (i+3) (f p)) ++ up (s+1) (up (i+3) (up r x)) from List.map_append,
        Even.shifted,Even.shifted,show s+1+(i+3)+r = s+(i+3+r)+1 by omega]
    rw [e,← List.append_assoc] at hw u ⊢
    rw [e,← List.append_assoc]
    refine run (s+(i+3+r)) _ hw ?_ d
    rw [show s+(i+3+r)+1 = s+1+1+(i+3+r)-1 by omega] at u ⊢
    exact at_start (wrap_path t (by omega) h _ (by omega)) (by omega) (by omega) a (congrArg Nat.succ u)

end
end Googology.Y.One.Fan
