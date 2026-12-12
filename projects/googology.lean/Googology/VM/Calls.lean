import Googology.VM.Descent

/-! A recursive body can only call children reached by an instruction.
The relation may overapproximate return values, never recursive call sites. -/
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
