import Googology.VM

/-! 一个关系可以对每条指令都可靠，却并不描述
全部可达的比较。覆盖性是对反向蕴含的局部检验。 -/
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
