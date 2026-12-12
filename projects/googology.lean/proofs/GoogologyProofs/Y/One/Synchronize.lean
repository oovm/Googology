import GoogologyProofs.Y.One.Triangle

namespace Googology.Y.One.Triangle
open BM4

variable {n j i r : ℕ} {m : Layer} {f : ℕ → ℕ}

namespace Input
variable (h : Input m f n)
include h

theorem chain (lo : j ≤ i) (hi : i ≤ n) : ascends m j j i = true := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends]
    split
    next l => simp [show i = j by omega]
    next l =>
      have e : link m.col j i = i-1 := by
        rw [link,h.height hi,ite_eq_left (by omega),h.parent hi (by omega)]
      rw [e,dite_eq_left (by omega)]
      exact ih _ (by omega) (by omega) (by omega)

theorem shifted (lt : j < n) (i : ℕ) :
    (lifted m n j i).height = i ∧
    ∀ r, r < i → (lifted m n j i).parent r = i-1 := by
  by_cases b : i < n
  · rw [lifted,ite_eq_left b]
    exact ⟨h.height b.le,fun _ hr => h.parent b.le hr⟩
  let x := origin n j i
  let w := n-j
  let k := (i-n)/w
  have lx : j ≤ x := by simp [x,origin,b]
  have ux : x < n := origin_lt lt i
  have span : i = x + (k+1)*w := by
    have e := Nat.mod_add_div (i-n) w
    rw [Nat.mul_comm] at e
    unfold x origin
    rw [ite_eq_right b,Nat.succ_mul]
    change i = j + (i-n)%w + ((i-n)/w*w + w)
    omega
  rw [lifted,ite_eq_right b]
  simp only [h.height lt.le,h.height le_rfl]
  by_cases eq : x = j
  · rw [ite_eq_left eq]
    have len : i = n+k*w := by rw [eq,Nat.succ_mul] at span;omega
    change (stretch (m.col n) j (k*w) j (k*w)).height = i ∧ _
    refine ⟨by rw [stretch,h.height le_rfl];exact len.symm,?_⟩
    intro r hr
    change (stretch (m.col n) j (k*w) j (k*w)).parent r = _
    simp only [stretch]
    rw [h.parent le_rfl (by split <;> omega),bump,ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right eq,ite_eq_left (h.chain lx ux.le)]
    change (stretch (m.col x) j ((k+1)*w) j ((k+1)*w)).height = i ∧
      ∀ r, r < i → (stretch (m.col x) j ((k+1)*w) j ((k+1)*w)).parent r = _
    refine ⟨by rw [stretch,h.height ux.le];exact span.symm,?_⟩
    intro r hr
    simp only [stretch]
    rw [h.parent ux.le (by split <;> omega),bump,ite_eq_right (by omega)]
    omega

theorem rebuild_read {i d : ℕ} {o : Output} (lt : o.root < n)
    (hi : i < n+d*(n-o.root)) (r : ℕ) :
    integrate (tab (n+d*(n-o.root)) (lifted m n o.root)) o.value i r =
      read (initial (emit n d o)).value i r := by
  obtain ⟨height,parent⟩ := h.shifted lt i
  rw [integrate,read_tab hi,height,read]
  by_cases hr : r < i
  · rw [parent r hr,dite_eq_left ⟨hr,by omega⟩,ite_eq_left hr,
      rebuild_read lt hi (r+1),rebuild_read (i := i-1) lt (by omega) r]
  · rw [dite_eq_right (fun t => hr t.1),ite_eq_right hr]
    simp [initial,emit,List.getElem?_range hi]
termination_by (i,i-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem emit_rebuild {d} {o : Output} (lt : o.root < n) :
    emit n d (rebuild m n d o) = encode (emit n d o) := by
  unfold encode
  rw [show (emit n d o).length = n+d*(n-o.root) by simp [emit]]
  change (List.range (n+d*(n-o.root))).map (rebuild m n d o).value = _
  apply List.map_congr_left
  intro i hi
  exact h.rebuild_read lt (List.mem_range.mp hi) 0

end Input

theorem commute {w : List ℕ} (a : Sequence.Legal w) (l : w.length = n+1)
    (hi : 1 < (initial w).value n) (d : ℕ) :
    instruction (encode w) d = (instruction w d).map encode := by
  let m := initial (encode w)
  have h := input a l
  have an := anchored a l
  have pos := an.prior _ le_rfl hi
  have u : 0 < (m.col n).height := by rw [h.height le_rfl];omega
  have old : m.roof n ≠ 1 := by rw [h.roof le_rfl];omega
  have ne : m.value n ≠ 1 := by
    have e : m.roof n < m.value n := (m.climb_le n).2.1 u
    rw [h.roof le_rfl] at e
    omega
  obtain ⟨o,eq,lt⟩ := resolve_ok d an hi
  unfold instruction
  simp only [length,l,Nat.add_sub_cancel]
  change (if m.value n = 1 then _ else (resolve m n d).map _) =
    (if (initial w).value n = 1 then _ else (resolve (initial w) n d).map _).map encode
  rw [ite_eq_right ne,ite_eq_right hi.ne',resolve,dite_eq_left u,ite_eq_right old,
    recover_resolve a,eq,Option.map_some,Option.map_some,Option.map_some,Option.map_some,
    h.emit_rebuild lt]

theorem seed (k : ℕ) : encode [1,k+2] = [1,k+3] := by
  have l : read (initial [1,k+2]).value 0 0 = 1 := by
    rw [read,ite_eq_right (lt_irrefl _)];rfl
  have r : read (initial [1,k+2]).value 1 0 = k+3 := by
    rw [read,ite_eq_left (by decide),l,read,ite_eq_right (lt_irrefl _)];rfl
  change [read (initial [1,k+2]).value 0 0,read (initial [1,k+2]).value 1 0] = _
  rw [l,r]

theorem geometric_succ (k d : ℕ) : encode (geometric (k+1) d) = geometric (k+2) d := by
  have eq := commute (n := 1) (w := [1,k+2]) (by simp [Sequence.Legal]) rfl
    (by change 1 < k+2;omega) d
  rw [seed,seed_instruction (k+1),seed_instruction,Option.map_some] at eq
  exact (Option.some.inj eq).symm

theorem read_eq {f g : ℕ → ℕ} {i} (e : ∀ a, a ≤ i → f a = g a) (r) :
    read f i r = read g i r := by
  rw [read,read.eq_1 g i r]
  split
  next h =>
    rw [read_eq e (r+1),read_eq (i := i-1) (fun a ha => e a (by omega)) r]
  · exact e _ le_rfl
termination_by (i,i-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem drop (w : List ℕ) : encode w.dropLast = (encode w).dropLast := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [length,List.length_dropLast] at hi
  rw [List.getElem_dropLast]
  simp only [encode,List.getElem_map,List.getElem_range]
  apply read_eq
  intro a ha
  simp only [initial,List.getElem?_dropLast,ite_eq_left (by omega : a < w.length-1)]

theorem legal {w} (a : Sequence.Legal w) : Sequence.Legal (encode w) := by
  by_cases z : w = []
  · simp [z,encode,Sequence.Legal]
  have l := List.length_pos_iff.mpr z
  have h := input (n := w.length-1) a (by omega)
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    rw [length] at hi
    simp only [encode,List.getElem_map,List.getElem_range]
    exact positive (h.pos _ (by omega)) _
  · right
    have e := a.2.resolve_left z
    rw [List.head?_eq_getElem?] at e ⊢
    have p : 0 < (encode w).length := by rwa [length]
    rw [List.getElem?_eq_getElem p]
    simp only [encode,List.getElem_map,List.getElem_range]
    rw [read,ite_eq_right (lt_irrefl _)]
    simp [initial,e]

theorem step {w v : List ℕ} (a : Sequence.Legal w) (e : raw.Step v w) :
    raw.Step (encode v) (encode w) := by
  obtain ⟨d,live,eq⟩ := e
  have pos := List.length_pos_iff.mpr live
  have ne : encode w ≠ [] := List.length_pos_iff.mp (by rwa [length])
  let n := w.length-1
  have len : w.length = n+1 := by omega
  rcases (show 1 ≤ (initial w).value n from (anchored a len).pos n le_rfl).eq_or_lt with one | more
  · have unit : (initial w).value n = 1 := by omega
    have out : instruction w d = some w.dropLast := by
      unfold instruction
      exact ite_eq_left unit
    rw [out] at eq
    obtain rfl := Option.some.inj eq
    exact ⟨0,ne,(zero (legal a) ne).trans (congrArg some (drop w).symm)⟩
  · exact ⟨d,ne,by rw [commute a len more,eq];rfl⟩

theorem standard {w} (a : Standard w) : Standard (encode w) := by
  induction a with
  | start h =>
    obtain ⟨k,rfl⟩ := h
    rw [seed]
    exact .start ⟨k+1,rfl⟩
  | next h e ih => exact .next ih (step (One.legal h) e)

end Googology.Y.One.Triangle
