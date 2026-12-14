import GoogologyProofs.Z.Read

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2
open scoped Ordinal

structure Window where
  start : Height
  size : Height

def Window.top (w : Window) : Height := w.start + ω ^ w.size
def Window.Inside (u w : Window) : Prop := w.start ≤ u.start ∧ u.top ≤ w.top

theorem Window.refl (w : Window) : w.Inside w := ⟨le_rfl,le_rfl⟩

theorem Window.Inside.trans {u v w : Window} (a : u.Inside v) (b : v.Inside w) :
    u.Inside w := ⟨b.1.trans a.1,a.2.trans b.2⟩

theorem Window.room (w : Window) : w.start < w.top :=
  lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem Window.left {w : Window} {b} (l : b < w.size) :
    (Window.mk w.start b).Inside w :=
  ⟨le_rfl,(add_lt_add_of_le_of_lt le_rfl ((isNormal_opow one_lt_omega0).strictMono l)).le⟩

theorem Window.split {w : Window} {b} (l : b < w.size) :
    (Window.mk (w.start + ω ^ b) b).Inside w := by
  have u := (isNormal_opow one_lt_omega0).strictMono l
  refine ⟨le_self_add,?_⟩
  change w.start + ω ^ b + ω ^ b ≤ w.start + ω ^ w.size
  rw [add_assoc]
  exact (add_lt_add_of_le_of_lt le_rfl (isPrincipal_add_omega0_opow _ u u)).le

/-- A literal is refuted on the entire interval of possible thresholds.
    A conjunction lets us refine the threshold before answering a branch. -/
def Bad (r : Nat → Height) (w : Window) : Expr → Prop
  | .const b => b = false
  | .lit _ x true => r x < w.start
  | .lit _ x false => w.top ≤ r x
  | .disj f => ∀ i, Bad r w (f i)
  | .conj f => ∀ u : Window, u.Inside w → ∀ b : Nat → Height, (∀ i, b i < u.size) →
      ∃ i, ∃ t : Window, t.Inside u ∧ t.size = b i ∧ Bad r t (f i)

variable {r : Nat → Height} {w u : Window} {a : Expr}

theorem Bad.restrict (d : Bad r w a) (h : u.Inside w) : Bad r u a := by
  induction a generalizing w u with
  | const => exact d
  | lit i x b =>
    cases b
    · exact h.2.trans d
    · exact lt_of_lt_of_le d h.1
  | disj f ih => exact fun i => ih i (d i) h
  | conj => exact fun t g => d t (g.trans h)

theorem Bad.either {a b} (l : Bad r w a) (h : Bad r w b) :
    Bad r w (disj (fork a b)) := by
  intro i; cases i
  · exact l
  · exact h

theorem Bad.one {f : Nat → Expr} (i : Nat) (h : Bad r w (f i)) :
    Bad r w (conj f) :=
  fun u g b l => ⟨i,⟨u.start,b i⟩,Window.left (l i),rfl,h.restrict ((Window.left (l i)).trans g)⟩

theorem Bad.left {a b} (d : Bad r w a) : Bad r w (conj (fork a b)) :=
  Bad.one 0 d

theorem Bad.right {a b} (d : Bad r w b) : Bad r w (conj (fork a b)) :=
  Bad.one 1 d

theorem impossible {α Γ} (d : Der 0 α Γ) (e : w.size = α)
    (h : ∀ a ∈ Γ, Bad r w a) : False := by
  induction d generalizing w with
  | truth m => exact Bool.noConfusion (show true = false from h _ m)
  | @clash _ _ i x b m n =>
    have u := h _ m
    have v := h _ n
    cases b
    · exact (lt_of_le_of_lt u v).not_ge w.room.le
    · exact (lt_of_le_of_lt v u).not_ge w.room.le
  | @all _ _ f t m l _ ih =>
    have b := h _ m
    have lt : ∀ i, t i < w.size := e.symm ▸ l
    obtain ⟨i,v,g,q,p⟩ := b w w.refl t lt
    apply ih i q
    intro a m
    rcases Set.mem_insert_iff.mp m with rfl|k
    · exact p
    · exact (h _ k).restrict g
  | @any _ _ f i b m l _ ih =>
    have sub := Window.left (w := w) (b := b) (e.symm ▸ l)
    apply ih (w := ⟨w.start,b⟩) rfl
    intro a g
    rcases Set.mem_insert_iff.mp g with rfl|p
    · exact (show Bad r w (f i) from h _ m i).restrict sub
    · exact (h _ p).restrict sub
  | cut k => exact (Nat.not_lt_zero _ k).elim

end Googology.Z.First.Omega
