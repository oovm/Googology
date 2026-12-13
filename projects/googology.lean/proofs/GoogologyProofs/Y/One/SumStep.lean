import GoogologyProofs.Y.One.SumResolve

namespace Googology.Y.One.SumRow
open Spine

/-- After the initial 1, accumulate the source digits, keeping the
fixed 2 implicit. The relation includes the empty suffix for [1]. -/
structure Tracks (w s : Word) : Prop where
  len : w.length = s.length+1
  sum : ∀ i, i < w.length → (initial (1 :: 2 :: s)).value (1+i) =
    (initial w).value i + (initial (1 :: 2 :: s)).value i

variable {w s v : Word} {i d : ℕ}

theorem Tracks.large (h : Tracks w s) (g : Sequence.Legal w) (b : i < w.length) :
    i+2 ≤ (initial (1 :: 2 :: s)).value (1+i) := by
  have a := anchored g h.len
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [h.sum _ b,Nat.add_comm i 1]
    have p := a.pos (1+i) (by rw [h.len] at b;omega)
    have u := ih (by omega)
    omega

theorem Tracks.tail (h : Tracks w s) (g : Sequence.Legal w) : Tail s := by
  intro x mem
  obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp mem
  have q := h.large g (i := j+1) (by rw [h.len];omega)
  rw [show 1+(j+1) = j+2 by omega] at q
  simp only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem l,Option.getD_some] at q
  omega

theorem Tracks.first (h : Tracks w s) (g : Sequence.Legal w) :
    First (initial w) (initial (1 :: 2 :: s)) s.length := by
  let t := initial (1 :: 2 :: s)
  have a := anchored g h.len
  have edge (i) (l : i ≤ s.length) : t.parent (1+i) = some i := by
    have p : t.prior (1+i) = i := by simp [t,initial]
    have val : t.value (1+i) = (initial w).value i + t.value i := h.sum _ (by rw [h.len];omega)
    have pos : 0 < t.value i := (anchored (h.tail g).legal (n := s.length+1) rfl).pos _ (by omega)
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),val,
      ite_eq_left ⟨pos,Nat.lt_add_of_pos_left (a.pos _ l)⟩]
  refine ⟨edge,?_,fun _ _ _ => rfl,?_,?_⟩
  · intro i l
    change t.next.value (1+i) = _
    simp only [Layer.next,edge i l]
    exact Nat.sub_eq_of_eq_add (h.sum _ (by rw [h.len];omega))
  · simp [initial,← List.head?_eq_getElem?,g.2.resolve_left (List.length_pos_iff.mp
      (show 0 < w.length by rw [h.len];omega))]
  · intro i l
    have e : (initial w).value i = 1 := by simp [initial,List.getElem?_eq_none (by rw [h.len];omega : w.length ≤ i)]
    have f : t.value (1+i) = 1 := by
      have b : (1 :: 2 :: s).length ≤ 1+i := by simp;omega
      simp only [t,initial,List.getElem?_eq_none b,Option.getD_none]
    refine ⟨Layer.stop e.le,Layer.stop ?_⟩
    change t.next.value (1+i) ≤ 1
    simp [Layer.next,Layer.stop f.le]

theorem Tracks.high (h : Tracks w s) (g : Sequence.Legal w)
    (big : 1 < (initial w).value s.length) : 3 < tip s := by
  have p : 0 < s.length := by
    by_contra! z
    rw [show s.length = 0 by omega,(h.first g).one] at big;omega
  have l := h.large g (i := s.length-1) (by rw [h.len];omega)
  rw [show 1+(s.length-1) = s.length by omega] at l
  have v := h.sum s.length (by rw [h.len];omega)
  rw [show 1+s.length = s.length-1+2 by omega] at v
  change tip s = _ at v
  omega

theorem Tracks.active (h : Tracks w s) (g : Sequence.Legal w)
    (big : 1 < (initial w).value s.length) (e : instruction w d = some v) :
    ∃ u, Suffix.machine.exec s d u ∧ Tracks v u := by
  let n := s.length
  let t := initial (1 :: 2 :: s)
  have a := anchored g h.len
  have high := h.high g big
  obtain ⟨u,_,run,_⟩ := Suffix.exposed (h.tail g) high d
  obtain ⟨p,r,l⟩ := resolve_ok d a big
  have out (i) (b : s.length < i) : (initial w).roof i = 1 ∧ t.roof (1+i) = 1 := by
    unfold t Layer.roof
    rw [Triangle.outside (by rw [h.len];omega : w.length ≤ i),
      Triangle.outside (by simp;omega : (1 :: 2 :: s).length ≤ 1+i)]
    exact ⟨rfl,rfl⟩
  obtain ⟨q,f,z⟩ := (h.first g).matching.resolve a out r l
  have eq : v = emit n d p := by
    apply Option.some.inj
    change 1 < w[s.length]?.getD 1 at big
    rw [← e,instruction,h.len,Nat.add_sub_cancel,ite_eq_right big.ne',r];rfl
  have eq' : 1 :: 2 :: u = emit (1+n) d q := by
    have b : 1 < t.value (1+n) := by
      have m := h.large g (i := n) (by rw [h.len];omega)
      exact lt_of_lt_of_le (by omega) m
    apply Option.some.inj
    change 1 < (1 :: 2 :: s)[1+n]?.getD 1 at b
    unfold n at b ⊢
    rw [← run,instruction,show (1 :: 2 :: s).length-1 = 1+s.length by simp;omega,
      ite_eq_right b.ne',f];rfl
  refine ⟨u,.inr ⟨high,run⟩,?_,?_⟩
  · have len := congrArg List.length eq'
    simp only [emit,List.length_cons,List.length_map,List.length_range,z.root,
      Nat.add_sub_add_left] at len
    rw [eq];simp only [emit,List.length_map,List.length_range];omega
  · intro i b
    rw [eq] at b
    simp only [emit,List.length_map,List.length_range] at b
    rw [eq,eq']
    have k : 1+i < 1+n+d*(1+n-q.root) := by rw [z.root,Nat.add_sub_add_left];omega
    simp only [initial,emit,List.getElem?_map,List.getElem?_range k,
      List.getElem?_range (show i < 1+n+d*(1+n-q.root) by omega),
      List.getElem?_range b,Option.map_some,Option.getD_some]
    exact z.sum i b

theorem Tracks.pop (h : Tracks w s) (g : Sequence.Legal w) (live : w.dropLast ≠ []) :
    Suffix.machine.exec s 0 s.dropLast ∧ Tracks w.dropLast s.dropLast := by
  have pos := List.length_pos_iff.mpr live
  rw [List.length_dropLast,h.len] at pos
  have ne : s ≠ [] := List.length_pos_iff.mp (by omega)
  have eq : (1 :: 2 :: s).dropLast = 1 :: 2 :: s.dropLast := by
    change ([1,2] ++ s).dropLast = [1,2] ++ s.dropLast
    exact List.dropLast_append_of_ne_nil ne
  constructor
  · have t := h.tail g
    have run := (One.zero t.legal (by simp)).trans (congrArg some eq)
    cases s using List.reverseRecOn with
    | nil => contradiction
    | append_singleton s a =>
      have b := t a (by simp)
      rcases (show a = 3 ∨ 3 < a by omega) with rfl|big
      · exact .inl ⟨by rw [List.dropLast_concat],rfl⟩
      · exact .inr ⟨by rwa [tip_end],run⟩
  · refine ⟨by simp [h.len];omega,?_⟩
    intro i l
    rw [List.length_dropLast,h.len] at l
    rw [← eq]
    have k : 1+i < (1 :: 2 :: s).length-1 := by simp;omega
    simpa only [initial,List.getElem?_dropLast,ite_eq_left k,
      ite_eq_left (show i < (1 :: 2 :: s).length-1 by omega),
      ite_eq_left (show i < w.length-1 by rw [h.len];omega)]
      using h.sum i (by rw [h.len];omega)

theorem Tracks.step (h : Tracks w s) (g : Sequence.Legal w) (e : raw.Step v w) (ne : v ≠ []) :
    ∃ u, Suffix.machine.Step u s ∧ Tracks v u := by
  obtain ⟨d,_,r⟩ := e
  have p := (anchored g h.len).pos _ le_rfl
  rcases (show (initial w).value s.length = 1 ∨ 1 < (initial w).value s.length by omega)
    with z|big
  · change w[s.length]?.getD 1 = 1 at z
    rw [instruction,h.len,Nat.add_sub_cancel,ite_eq_left z] at r
    obtain rfl := Option.some.inj r
    exact ⟨_,⟨0,(h.pop g ne).1⟩,(h.pop g ne).2⟩
  · obtain ⟨u,f,a⟩ := h.active g big r
    exact ⟨u,⟨d,f⟩,a⟩

theorem seed (n : ℕ) : Tracks (One.seed (n+1)).val [n+5] := by
  refine ⟨rfl,fun i b => ?_⟩
  change i < 2 at b
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

end Googology.Y.One.SumRow
