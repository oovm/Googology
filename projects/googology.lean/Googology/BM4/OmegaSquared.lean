import Googology.VM

/-!
BM4 片段 (0)(1) 重复 m 次，其后跟随 n 个零列。
零行的列在此以一个零项（填充）展示。空
词表示零。预期的读法是 ω · m + n，但下文的序
定义在列上，与这一解释无关。

最后的 (1) 以紧邻其前的 (0) 为父。因此坏部
分由一列构成；取样 i 得到 i + 1 个零列。
删除末尾的零是一条单独的前驱指令，而不是
基本列取样。无需对更高的矩阵作任何断言。
-/

namespace Googology.BM4.OmegaSquared

abbrev State := Nat × Nat

def columns : Nat → Nat → List Nat
  | 0, n => List.replicate n 0
  | m + 1, n => 0 :: 1 :: columns m n

def Smaller (a b : State) : Prop :=
  List.Lex (· < ·) (columns a.1 a.2) (columns b.1 b.2)

inductive Instruction where
  | pred
  | expand (index : Nat)

inductive Exec : State → Instruction → State → Prop where
  | pred (m n : Nat) : Exec (m, n + 1) .pred (m, n)
  | expand (m i : Nat) : Exec (m + 1, 0) (.expand i) (m, i + 1)

def machine : VM State Instruction := ⟨Exec⟩

private theorem columns_append (m n : Nat) :
    columns m n = columns m 0 ++ List.replicate n 0 := by
  induction m with
  | zero => simp [columns]
  | succ m ih => simp [columns, ih]

/-- 父是边界之前的最后一个零；被复制的部分
不包含边界本身。两个等式都使用同一个良前缀。 -/
theorem expand_columns (m i : Nat) :
    columns (m + 1) 0 = columns m 0 ++ [0, 1] ∧
    columns m (i + 1) = columns m 0 ++ List.replicate (i + 1) 0 := by
  refine ⟨?_, columns_append m (i + 1)⟩
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun xs => 0 :: 1 :: xs) ih

private abbrev RankLT := Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)

private theorem decreases {s t : State} {i : Instruction} (h : machine.exec s i t) :
    RankLT t s := by
  cases h with
  | pred m n => exact .right m (Nat.lt_succ_self n)
  | expand m i => exact .left _ _ (Nat.lt_succ_self m)

theorem terminates : machine.Terminates :=
  machine.terminates_of_rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf id decreases

/-- 即便是固定的词 (0)(1) 也没有一致的有限步数上界：
在看到所提议的自然数秩之后再选取取样下标。 -/
theorem no_nat_rank :
    ¬ ∃ f : State → Nat, ∀ {s t}, machine.Step t s → f t < f s := by
  rintro ⟨f, drops⟩
  have lower (n : Nat) : n ≤ f (0, n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h := drops ⟨_, Exec.pred 0 n⟩
      exact Nat.lt_of_le_of_lt ih h
  let i := f (1, 0)
  have h : f (0, i + 1) < i := drops ⟨_, Exec.expand 0 i⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ i) (lower (i + 1))) h

private theorem zeros_lt (n k : Nat) :
    List.Lex (· < ·) (columns 0 n) (columns 0 k) ↔ n < k := by
  induction n generalizing k with
  | zero => cases k <;> simp [columns, List.replicate_succ]
  | succ n ih =>
    cases k with
    | zero => simp [columns]
    | succ k =>
      simpa [columns, List.replicate_succ, List.cons_lex_cons_iff] using ih k

/-- 秩反映填充后各词实际的字典序。 -/
private theorem smaller_iff_rank (a b : State) : Smaller a b ↔ RankLT a b := by
  obtain ⟨m, n⟩ := a
  obtain ⟨j, k⟩ := b
  unfold Smaller
  simp only [RankLT, Prod.lex_def]
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simpa using zeros_lt n k
    | succ j =>
      match n with
      | 0 | 1 | _ + 2 => simp [columns, List.replicate_succ, List.cons_lex_cons_iff]
  | succ m ih =>
    cases j with
    | zero =>
      match k with
      | 0 | 1 | _ + 2 => simp [columns, List.replicate_succ, List.cons_lex_cons_iff]
    | succ j =>
      simpa [columns, List.cons_lex_cons_iff] using ih j

/-- 选取一条落在所请求目标处或其上方的首条指令。 -/
private theorem cover {a b : State} (h : RankLT a b) :
    ∃ c, machine.Step c b ∧ (a = c ∨ RankLT a c) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨m, n⟩ := b
  simp only [RankLT, Prod.lex_def] at h
  cases n with
  | succ n =>
    refine ⟨(m, n), ⟨_, Exec.pred m n⟩, ?_⟩
    simp only [Prod.mk.injEq, RankLT, Prod.lex_def]
    omega
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨(m, y + 1), ⟨_, Exec.expand m y⟩, Or.inr ?_⟩
      simp only [RankLT, Prod.lex_def]
      omega

/-- 每个严格比较都由一段非空的运行实现，反之亦然。 -/
theorem smaller_iff_steps (a b : State) : Smaller a b ↔ machine.Steps a b := by
  rw [smaller_iff_rank]
  constructor
  · exact machine.steps_of_cover terminates cover
  · intro path
    induction path with
    | single step =>
      obtain ⟨_, h⟩ := step
      exact decreases h
    | tail _ step ih =>
      obtain ⟨_, h⟩ := step
      have lt := decreases h
      simp only [RankLT, Prod.lex_def] at ih lt ⊢
      omega

theorem wellFounded : WellFounded Smaller :=
  machine.wellFounded_of_simulation terminates id (fun h => (smaller_iff_steps _ _).mp h)

end Googology.BM4.OmegaSquared
