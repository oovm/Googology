import Googology.VM

/-!
种子（seed）是一个允许的入口状态，而不是对运行长度的界。
一个状态可以有多个见证，并且每个当前的见证都必须支持
每一种可能的下一指令。不需要选择某个规范见证。
-/

namespace Googology.VM
universe u v w z
variable {S : Type u} {I : Type v} {L : Type w} {B : Type z}
variable (M : VM S I)

/-- 从某个入口出发，由有限多条实际指令生成的状态。 -/
inductive Generated (entry : S → Prop) : S → Prop where
  | start {s} : entry s → Generated entry s
  | next {s t} : Generated entry s → M.Step t s → Generated entry t

/-- 只声称可达域终止。 -/
def generated (entry : S → Prop) : VM {s // M.Generated entry s} I where
  exec s i t := M.exec s.val i t.val

/-- 与证明相关的表示可以隐藏在这个关系之后；
标签不必是状态的函数。 -/
structure Descent (lt : L → L → Prop) where
  holds : S → L → Prop
  lower : ∀ {s t a}, holds s a → M.Step t s → ∃ b, lt b a ∧ holds t b

namespace Descent
variable {M} {lt : L → L → Prop} (D : M.Descent lt)

theorem accessible {a : L} (ha : Acc lt a) {s : S} (hs : D.holds s a) :
    Acc M.Step s := by
  induction ha generalizing s with
  | intro a _ ih =>
    constructor
    intro t step
    obtain ⟨b, below, witness⟩ := D.lower hs step
    exact ih b below witness

/-- 只需要初始的界是可访问的。标签类型甚至可以
包含所选图表之外互不相干的非良基分量。 -/
theorem generated_terminates {entry : S → Prop}
    (start : ∀ s, entry s → ∃ a, Acc lt a ∧ D.holds s a) :
    (M.generated entry).Terminates := by
  constructor
  rintro ⟨s, hs⟩
  have h : Acc M.Step s := by
    induction hs with
    | start h =>
      obtain ⟨a, ha, rep⟩ := start _ h
      exact D.accessible ha rep
    | next _ step ih => exact ih.inv step
  exact InvImage.accessible (r := M.Step) (a := (⟨s, hs⟩ : {x // M.Generated entry x}))
    Subtype.val h

theorem terminates (wf : WellFounded lt) (total : ∀ s, ∃ a, D.holds s a) :
    M.Terminates := by
  constructor
  intro s
  obtain ⟨a, ha⟩ := total s
  exact D.accessible (wf.apply a) ha

/-- 在不选择全局编码的情况下复合两个关系模拟。 -/
def compose {J : Type z} {N : VM L J} (first : M.Descent N.Step)
    {rel : B → B → Prop} (second : N.Descent rel) : M.Descent rel where
  holds s b := ∃ a, first.holds s a ∧ second.holds a b
  lower := by
    rintro s t b ⟨a, sa, ab⟩ step
    obtain ⟨a', ha', ta'⟩ := first.lower sa step
    obtain ⟨b', hb', ab'⟩ := second.lower ab ha'
    exact ⟨b', hb', a', ta', ab'⟩

end Descent

/-- 符号可以由一族机器状态来模拟，包括同一符号的
不同历史。每一次比较都从我们手头的那个具体状态出发消耗一次
非空运行，而不是从新挑选的某次运行出发。 -/
theorem wellFounded_of_realizations (wf : M.Terminates) {lt : L → L → Prop}
    (realizes : L → S → Prop) (start : ∀ a, ∃ s, realizes a s)
    (advance : ∀ {a b s}, realizes b s → lt a b →
      ∃ t, M.Steps t s ∧ realizes a t) : WellFounded lt := by
  let comparison : VM L Unit := ⟨fun b _ a => lt a b⟩
  let proof : comparison.Descent M.Steps := {
    holds := realizes
    lower := by
      rintro b a s hs ⟨_, hab⟩
      exact advance hs hab }
  exact Subrelation.wf (fun hab => ⟨(), hab⟩) (proof.terminates wf.transGen start)

end Googology.VM
