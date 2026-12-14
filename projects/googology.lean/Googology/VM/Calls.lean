import Googology.VM.Descent

/-! 递归体只能调用由某条指令到达的子状态。
该关系可以过度近似返回值，但绝不能过度近似递归调用点。 -/
namespace Googology.VM

universe u v w
variable {S : Type u} {I : Type v} {R : Type w} (M : VM S I)

abbrev Body (Result : Type w) :=
  (s : S) → ((t : S) → M.Step t s → Result) → Result

noncomputable def evaluate (wf : M.Terminates) (body : M.Body R) : S → R :=
  wf.fix body

theorem evaluate_eq (wf : M.Terminates) (body : M.Body R) (s : S) :
    M.evaluate wf body s = body s (fun t _ => M.evaluate wf body t) :=
  wf.fix_eq body s

end Googology.VM
