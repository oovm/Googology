import GoogologyProofs.Z.SeedRank

namespace Googology.Z.Trial
open Z2

/-- 划分为若干连续批。每一行取剩余负载除以剩余行数后的
    上整。 -/
def batches : Nat → List Job → List (List Job)
  | 0, js => [js]
  | n+1, js =>
    let w := (js.length + (n+1)) / (n+2)
    js.take w :: batches n (js.drop w)

@[simp] theorem batches_length (n js) : (batches n js).length = n+1 := by
  induction n generalizing js <;> simp [batches, *]

@[simp] theorem batches_flatten (n js) : (batches n js).flatten = js := by
  induction n generalizing js <;> simp [batches, *]

/-- 把未使用的选项交给下一行。空尾部会拒绝
    多余的选项，正如非空行会拒绝缺失的选项一样。 -/
def sweepRows : List (List Job) → List Nat → Option (List Job)
  | [], ns => sweep [] ns
  | js :: rest, ns => do
    let head ← sweep js (ns.take js.length)
    let tail ← sweepRows rest (ns.drop js.length)
    return head ++ tail

theorem sweep_split (xs ys : List Job) (ns : List Nat) :
    sweep (xs ++ ys) ns = (do
      let a ← sweep xs (ns.take xs.length)
      let b ← sweep ys (ns.drop xs.length)
      return a ++ b) := by
  induction xs generalizing ns with
  | nil => simp [sweep]
  | cons x xs ih =>
    cases ns with
    | nil => rfl
    | cons n ns =>
      simp only [List.cons_append,List.length_cons,List.take_succ_cons,List.drop_succ_cons,
        sweep,ih]
      cases expand x n <;> simp
      cases sweep xs (ns.take xs.length) <;> simp [List.append_assoc]
      cases sweep ys (ns.drop xs.length) <;> rfl

theorem sweepRows_eq (rows ns) : sweepRows rows ns = sweep rows.flatten ns := by
  induction rows generalizing ns with
  | nil => rfl
  | cons r rows ih =>
    rw [List.flatten_cons,sweep_split,sweepRows,ih]

/-- 新的比较先于较旧的行，并且只使用一个选项。
    本轮的任何输出都不会被测试两次。 -/
def advanceRows (c : Ticket) (x y : Nat) (rows : List (List Job)) (ns : List Nat) :
    Option Node := do
  let _ ← c.rows
  let t ← sweepRows ([claim c.code y x] :: rows) ns
  return .inr (c,⟨y,t⟩)

theorem advanceRows_eq (c x y rows ns) :
    advanceRows c x y rows ns = run (.inr (c,⟨x,rows.flatten⟩)) (.move y ns) := by
  simp only [advanceRows,sweepRows_eq,List.flatten_cons,List.singleton_append,run,next]
  cases c.rows <;> simp
  cases sweep (claim c.code y x :: rows.flatten) ns <;> rfl

end Googology.Z.Trial
