import GoogologyProofs.Z.Digits

open Googology Googology.Z2 Googology.Z.Arithmetic Googology.Z.Trial
open Googology.Z.Uniform (Bound)

private def base : Ticket := ⟨natural,none⟩

-- 每个正的有限界与极限都允许同一个初始点。
example (n x : Nat) :
    run (.inl (.finite (n+1))) (.start base x) = some (.inr (base,⟨x,[]⟩)) := by
  have e : base.rows = some 1 := rfl
  simp [run,e,Bound.fits]
example (x : Nat) :
    run (.inl .omega) (.start base x) = some (.inr (base,⟨x,[]⟩)) := by rfl

-- 一个不匹配的证明、一个虚假的自由变量和一个格式错误的切。
example : (Ticket.mk natural (some (.ax (.refl .zero)))).rows = none := by decide
example : arith 2 (.lt (.var 0) (.var 2)) = false := by decide
example : (Tree.mp (.ax (.refl .zero)) (.ax (.refl .zero))).check = none := by decide

-- 阶 2 上的内涵需要阶 3，即使其主体是平凡的。
example : (Tree.ax (.comprehension 1 .bot)).accepts 2 (collect 1 .bot) = false := by decide
example : (Tree.ax (.comprehension 1 .bot)).accepts 3 (collect 1 .bot) = true := by decide

-- 即使新的比较不断到来，挂起的假全称断言也会被捕获。
private def allSmall := Formula.all (.lt (.var 0) (.succ .zero))
example : sweep [⟨allSmall,[],true,0⟩] [0] =
    some [⟨.lt (.var 0) (.succ .zero),[0],true,0⟩,⟨allSmall,[],true,1⟩] := by decide
example : sweep [claim natural 0 1,⟨.lt (.var 0) (.succ .zero),[1],true,0⟩,
    ⟨allSmall,[],true,2⟩] [0,0,0] = none := by decide

-- 检验编码后的指令与两个公开解码器。
private def start := instruction (.start base 4)
private def down := instruction (.move 2 [0])
private def fail := instruction (.move 4 [0])

#guard [1,2,3,9].all fun n =>
  zss.expand [1,n] start == some (word (.inr (base,⟨4,[]⟩)))
#guard (zss.expand [1] start).bind (fun w => zss.expand w down) ==
  some (word (.inr (base,⟨2,[]⟩)))
#guard (zms.expand (.seed (.finite 3)) start).bind (fun m => zms.expand m down) ==
  some (matrix (.inr (base,⟨2,[]⟩)))
#guard ((zss.expand [1,1] start).bind (fun w => zss.expand w fail)).isNone
#guard (zss.expand (0 :: 2 :: row base ⟨4,[]⟩) down).isNone
#guard (zms.expand (.rows [[9],row base ⟨4,[]⟩]) down).isNone

-- 长度不等的行，然后是最后一行中缺失或多余的选择。
private def waits : Job := ⟨allSmall,[],true,0⟩
private def small : Job := claim natural 1 3
private def tasks := [small,waits,small,small,waits]
#guard (batches 2 tasks).map List.length == [2,2,1]
#guard sweepRows (batches 2 tasks) [0,0,0,0,0] ==
  some [⟨.lt (.var 0) (.succ .zero),[0],true,0⟩,⟨allSmall,[],true,1⟩,
    ⟨.lt (.var 0) (.succ .zero),[0],true,0⟩,⟨allSmall,[],true,1⟩]
#guard (sweepRows (batches 2 tasks) [0,0,0,0]).isNone
#guard (sweepRows (batches 2 tasks) [0,0,0,0,0,0]).isNone
#guard (sweepRows [[small],[claim natural 4 3],[small]] [0,0,0]).isNone
