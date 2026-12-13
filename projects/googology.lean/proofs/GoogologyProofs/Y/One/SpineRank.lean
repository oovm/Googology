import GoogologyProofs.Y.One.SpineCost

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal

variable {w : Word} {α : O}

theorem Node.digit_large (g : Node w) (n) : 1 < digit w (n+1) := by
  have h := g.single_read (Nat.succ_pos (n+1))
  rw [next g.std g.active (n+1)] at h
  have l := List.length_pos_iff.mpr (g.single_read (Nat.succ_pos n)).1
  have p := h.2 _ l (by simp)
  simpa [initial] using p

def Realizes {w : Word} (f : Children w) := ∀ v, ∀ e : machine.Step v w, ∀ β,
    Indexed (read v 1) β → Indexed v (β + f v e)

theorem column {f : Children w} (g : Node w) (sub : Realizes f) (n b)
    (a : Indexed (read w (n+1)) α) (l : b+2 ≤ digit w (n+1)) :
    Indexed (read w (n+1) ++ [b+2]) (α + slots f n b) := by
  induction b with
  | zero => exact a.two (contains g.std g.active (by decide) l)
  | succ b ih =>
    have e := edge n b l
    have u := sub _ e (α + slots f n b)
    have k : Standard (read w (n+1) ++ [b+2+1]) := (g.child e).std
    rw [one k (by omega)] at u
    rw [slots,dite_eq_left (show b+3 ≤ digit w (n+1) from l),← add_assoc]
    exact u (ih (by omega))

theorem partial_sum {f : Children w} (g : Node w) (sub : Realizes f)
    (a : Indexed (read w 1) α) (n) :
    Indexed (read w (n+1)) (α + total f n) := by
  induction n with
  | zero => simpa [total] using a
  | succ n ih =>
    have h := g.digit_large n
    have l := column g sub n (digit w (n+1)-2) ih (by omega)
    rw [Nat.sub_add_cancel h] at l
    rw [next g.std g.active (n+1),total,← add_assoc]
    exact l

theorem sup_index (g : Node w) (a : Ready w) (f : ℕ → O)
    (hf : ∀ i, Indexed (read w (i+1)) (f i)) : Indexed w (⨆ i, f i) := by
  let x : Prime.State := ⟨⟨w,g.std⟩,g.single⟩
  have k : Acc program.Step x.val := (ready_iff g.std).mp a
  refine ⟨x,rfl,k,le_antisymm ((Prime.index_le k _).mpr ?_) (Ordinal.iSup_le ?_)⟩
  · rintro y ⟨d,e⟩
    have t := original g.std g.active e.2
    let i := y.val.val.length - (w.length-1)
    have l : y.val.val < read w (i+1) :=
      lt_of_eq_of_lt t.symm (rise g.std g.active (Nat.lt_succ_self i))
    have old : Indexed y.val.val (Prime.index y (k.inv (show program.Step y.val x.val from ⟨d,e⟩))) :=
      ⟨y,rfl,_,rfl⟩
    exact (old.lt (hf i) l).trans_le (Ordinal.le_iSup f i)
  · intro i
    have whole : Indexed w (Prime.index x k) := ⟨x,rfl,k,rfl⟩
    exact ((hf i).lt whole (descends g.std g.active (i+1))).le

theorem cost_exact (g : Node w) (a : Acc machine.Step w) (h : Indexed (read w 1) α) :
    Indexed w (α + cost a) := by
  induction a generalizing α with
  | intro w sub ih =>
    let a : Acc machine.Step w := Acc.intro w sub
    have ok : Realizes (costs a) := fun v e β b => ih v e (g.child e) b
    have t := restore g a h.ready
    rw [cost_eq,Ordinal.add_iSup]
    exact sup_index g t _ (partial_sum g ok h)

end Googology.Y.One.Spine
