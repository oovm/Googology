import Googology.VM

/-! A relation can be sound for every instruction without describing
all reachable comparisons. Coverage is a local test for the converse. -/
namespace Googology.VM
universe u v
variable {S : Type u} {I : Type v} (M : VM S I) (r : S → S → Prop)

def Sound : Prop := ∀ ⦃a b⦄, M.Step a b → r a b

def Covers : Prop := ∀ ⦃a b⦄, r a b → ∃ c, M.Step c b ∧ (a = c ∨ r a c)

theorem sound_paths (sound : M.Sound r) (trans : ∀ {a b c}, r a b → r b c → r a c)
    {a b} (path : M.Steps a b) : r a b := by
  induction path with
  | single h => exact sound h
  | tail _ h ih => exact trans ih (sound h)

theorem covers_iff_paths (wf : M.Terminates) (sound : M.Sound r)
    (trans : ∀ {a b c}, r a b → r b c → r a c) :
    M.Covers r ↔ M.Steps = r := by
  constructor
  · intro cover
    funext a b
    exact propext ⟨M.sound_paths r sound trans, M.steps_of_cover wf (lt := r) (fun h => cover h)⟩
  · intro eq a b h
    have path : M.Steps a b := eq.symm ▸ h
    cases path with
    | single edge => exact ⟨_, edge, .inl rfl⟩
    | tail p edge => exact ⟨_, edge, .inr (M.sound_paths r sound trans p)⟩

end Googology.VM
