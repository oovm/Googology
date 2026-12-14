import GoogologyProofs.Y.One.SpineSevenReturn

namespace Googology.Y.One.Spine

variable {p u v w z f : Word} {a b q d row : ℕ}
variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}

/-- 合法的输入就已足够：当尖端以一个单位的下降关闭一个块时，
零副本长度与单副本长度已经确定了根。 -/
theorem unit_root (pos : 0 < b) (high : ∀ y ∈ v, b < y)
    (leg : Sequence.Legal (p ++ (b :: v) ++ [b+1]))
    (hit : RowScan.root (p ++ (b :: v) ++ [b+1]) = some q) : q = p.length := by
  let n := (p ++ b :: v).length
  have len : (p ++ (b :: v) ++ [b+1]).length = n+1 := by
    rw [List.length_append,List.length_singleton]
  have live : 1 < (initial (p ++ (b :: v) ++ [b+1])).value n := by
    simp [n,initial,pos]
  obtain ⟨j,e,lt,out⟩ := RowScan.active leg len live
  have id : j = q := Option.some.inj (e.symm.trans hit)
  obtain ⟨s,h,sz⟩ := out 1
  rw [plain_output pos high] at h
  obtain rfl := Option.some.inj h.symm
  simp only [n,Prime.copies,List.length_append,List.length_cons,one_mul] at sz lt
  omega

/-- 较早的 b 可能与尖端之间隔着 b 的其他副本。
如果其间没有任何数字更低，根就不能越过它。 -/
theorem restart_descent (pos : 0 < b)
    (leg : Sequence.Legal (p ++ (b :: v) ++ [b+1]))
    (hit : RowScan.root (p ++ (b :: v) ++ [b+1]) = some q) (before : q < p.length) :
    ∃ y ∈ v, y < b := by
  by_contra! all
  obtain ⟨u,w,split,missing⟩ := last_mark (show b ∈ b :: v by simp)
  have high : ∀ y ∈ w, b < y := by
    intro y hy
    have mem : y ∈ b :: v := by rw [split];simp [hy]
    have ne : y ≠ b := fun e => missing (e ▸ hy)
    exact lt_of_le_of_ne (all y ((List.mem_cons.mp mem).resolve_left ne)) ne.symm
  rw [split,← List.append_assoc p] at leg hit
  have id := unit_root pos high leg hit
  rw [List.length_append] at id
  omega

/-- 在稳定尾部中，被降低的数字 b 的两次出现（其中第二次来自
标记左侧的搜索）之间夹着一个严格位于被禁止的后继与 b
之间的数字。 -/
theorem Cut.restart_between (cut : Cut x i r) (chain : TailChain x a time tail)
    (early : StablePrefix tail (u ++ [b])) (late : StablePrefix tail (z ++ [b]))
    (later : u.length < z.length) (left : q < p.length)
    (leg : Sequence.Legal (p ++ (a :: z) ++ [b+1]))
    (plan : Profile (p ++ (a :: z) ++ [b+1]) q d row) :
    ∃ v : Word, z = u ++ b :: v ∧ ∃ y ∈ v, a+1 < y ∧ y < b := by
  have high := (cut.shield_law chain).floor_gap chain late
  have pos := high b (by simp)
  obtain ⟨k,hk⟩ := early
  obtain ⟨l,hl⟩ := late
  have sub := shorter_prefix (hk (max k l) (le_max_left _ _))
    ((show z <+: z ++ [b] from ⟨_,rfl⟩).trans (hl (max k l) (le_max_right _ _)))
    (by simp;omega)
  obtain ⟨v,eq⟩ := sub
  rw [List.append_assoc,List.singleton_append] at eq
  have form : p ++ (a :: z) ++ [b+1] = (p ++ a :: u) ++ (b :: v) ++ [b+1] := by
    simp [← eq]
  have hit := plan.hit leg
  rw [form] at leg hit
  obtain ⟨y,mem,lt⟩ := restart_descent (by omega) leg hit (by simp;omega)
  exact ⟨v,eq.symm,y,mem,high _ (by rw [← eq];simp [mem]),lt⟩

end Googology.Y.One.Spine
