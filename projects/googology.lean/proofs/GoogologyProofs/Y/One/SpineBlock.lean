import GoogologyProofs.Y.One.SpineWindow

noncomputable section
namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p t v w y : Word} {r : O} {a k d : ℕ}

theorem shorter_prefix (e : v <+: y) (f : w <+: y) (l : v.length ≤ w.length) :
    v <+: w := by
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have h := List.prefix_iff_getElem?.mp f i (hi.trans_le l)
  rw [← List.getElem?_eq_getElem (hi.trans_le l)] at h
  exact h.symm.trans (List.prefix_iff_getElem?.mp e i hi)

theorem Pays.middle (h : Pays k r (p ++ t)) (hi : ∀ x ∈ t, 2 < x)
    (sub : v <+: p ++ t) (len : p.length ≤ v.length) : Pays k r v := by
  induction t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at h sub
    rwa [sub.eq_of_length_le len]
  | append_singleton t a ih =>
    rw [List.forall_mem_append] at hi
    rw [← List.append_assoc] at h sub
    by_cases l : (p ++ t).length ≤ v.length ∧ v.length ≠ (p ++ t).length
    · have ge : (p ++ t ++ [a]).length ≤ v.length := by rw [List.length_append,List.length_singleton];omega
      rwa [sub.eq_of_length_le ge]
    exact ih (h.of_prefix (track_extend _ (hi.2 a (by simp)))) hi.1
      (shorter_prefix sub ⟨[a],rfl⟩ (by omega))

theorem Pays.reset (h : Pays k r t) (hi : ∀ x ∈ t, 2 < x)
    (sub : v <+: p ++ copies (2 :: t) d) (len : (p ++ (2 :: t)).length ≤ v.length) :
    Pays k r v := by
  have endBlock (q : Word) (lo : (q ++ [2]).length ≤ v.length)
      (g : v <+: q ++ (2 :: t)) : Pays k r v := by
    have a : Pays k r (q ++ (2 :: t)) := by
      unfold Pays track;rw [window_two];exact h
    rw [show q ++ (2 :: t) = q ++ [2] ++ t by simp] at a g
    exact a.middle hi g lo
  induction d with
  | zero => exact endBlock p (by simp at len ⊢;omega) sub
  | succ d ih =>
    rw [copies_succ,← List.append_assoc] at sub
    rcases le_or_gt v.length (p ++ copies (2 :: t) d).length with le|gt
    · exact ih (shorter_prefix sub ⟨_,rfl⟩ le)
    · exact endBlock _ (by rw [List.length_append,List.length_singleton];exact gt) sub

theorem many_above {c : ℕ} (h : ∀ x ∈ t, c < x) (d : ℕ) :
    ∀ x ∈ copies t d, c < x := by
  induction d with
  | zero => exact h
  | succ d ih => rw [copies,List.forall_mem_append];exact ⟨h,ih⟩

theorem Pays.block (h : Pays k r (p ++ (a :: t) ++ [a+1]))
    (l : 2 < a) (hi : ∀ x ∈ t, a < x) (d : ℕ) :
    Pays k r (p ++ copies (a :: t) d) := by
  have all : ∀ x ∈ a :: t, 2 < x :=
    List.forall_mem_cons.mpr ⟨l,fun x e => l.trans (hi x e)⟩
  have endHigh : ∀ x ∈ (a :: t) ++ [a+1], 2 < x :=
    List.forall_mem_append.mpr ⟨all,by simp;omega⟩
  rw [List.append_assoc] at h
  unfold Pays track at h ⊢
  cases f : (window p).2 with
  | true =>
    rw [window_closed f endHigh] at h
    rw [window_closed f (many_above all d)];exact h
  | false =>
    rcases (show a = 3 ∨ 3 < a by omega) with rfl|big
    · have u : ∀ x ∈ t ++ [4], 2 < x :=
        List.forall_mem_append.mpr ⟨fun x g => (by decide : 2 < 3).trans (hi x g),by decide⟩
      rw [List.cons_append,show p ++ 3 :: (t ++ [3+1]) = p ++ [3] ++ (t ++ [4]) by simp,
        window_three p u] at h
      have e : ∃ y : Word, copies (3 :: t) d = 3 :: y ∧ ∀ x ∈ y, 2 < x := by
        cases d with
        | zero => exact ⟨t,rfl,fun x g => (by decide : 2 < 3).trans (hi x g)⟩
        | succ d =>
          exact ⟨t ++ copies (3 :: t) d,rfl,List.forall_mem_append.mpr
            ⟨fun x g => (by decide : 2 < 3).trans (hi x g),many_above all d⟩⟩
      obtain ⟨y,e,b⟩ := e
      rw [e,show p ++ 3 :: y = p ++ [3] ++ y by simp,window_three p b]
      exact h
    · have high : ∀ x ∈ a :: t, 3 < x :=
        List.forall_mem_cons.mpr ⟨big,fun x e => big.trans (hi x e)⟩
      have last : ∀ x ∈ (a :: t) ++ [a+1], 3 < x :=
        List.forall_mem_append.mpr ⟨high,by simp;omega⟩
      rw [window_open f last] at h
      rw [window_open f (many_above high d)]
      let q := track p
      change Bounded k (q ++ ((a :: t) ++ [a+1])) ∧ score k 0 (q ++ ((a :: t) ++ [a+1])) ≤ r at h
      rw [← List.append_assoc] at h
      have top := h.1 (a+1) (by simp)
      have bd : Bounded k (q ++ (a :: t)) := h.1.prefix ⟨_,rfl⟩
      have bb : Bounded k (a :: t) := fun x g => bd x (List.mem_append_right _ g)
      exact ⟨fun x g => (List.mem_append.mp g).elim
        (fun g => bd x (List.mem_append_left _ g)) (bb.copies d x),
        (score_copy q (Nat.zero_le _) (Nat.lt_succ_self _) (by omega) hi d).le.trans h.2⟩

theorem Plain.pays (g : Node w) (pl : Plain w) (pay : Pays k r w) (e : machine.Step v w) :
    Pays k r v := by
  obtain ⟨p,a,t,pos,hi,rfl⟩ := pl
  let w := p ++ (a :: t) ++ [a+1]
  have top : 1 < a := by
    have h := g.high
    simp [High,initial] at h
    omega
  obtain ⟨⟨n,b⟩,hn,hb,u,rfl⟩ := e
  change b ≤ digit w n at u
  obtain ⟨y,out,sub,len⟩ := observed g.std g.active (n+1)
  have oe := out.2
  rw [plain_output pos hi] at oe
  have id : y = p ++ copies (a :: t) (n+1) := Option.some.inj oe.symm
  apply Pays.lower (b := digit w n) _ hb u
  change Pays k r (read w n ++ [digit w n])
  rw [← next g.std g.active]
  rw [id] at sub
  have low : (p ++ (a :: t)).length ≤ (read w (n+1)).length := by
    rw [len];simp only [List.length_append,List.length_singleton];omega
  rcases (show a = 2 ∨ 2 < a by omega) with rfl|lt
  · have old : Pays k r t := by
      unfold Pays at pay ⊢
      rw [track_three] at pay
      unfold track at pay
      rw [window_two] at pay
      exact pay
    exact old.reset hi sub low
  · have all : ∀ x ∈ a :: t, 2 < x :=
      List.forall_mem_cons.mpr ⟨lt,fun x f => lt.trans (hi x f)⟩
    exact (pay.block lt hi (n+1)).middle (many_above all _) sub
      ((show p <+: p ++ (a :: t) from ⟨_,rfl⟩).length_le.trans low)

theorem four_decreases (g : Node (p ++ (2 :: t) ++ [4])) (hi : ∀ x ∈ t, 3 < x)
    (bd : Bounded k (track (p ++ (2 :: t) ++ [4])))
    (e : machine.Step v (p ++ (2 :: t) ++ [4])) :
    Bounded k (track v) ∧ score k 0 (track v) < score k 0 (track (p ++ (2 :: t) ++ [4])) := by
  obtain ⟨u,rfl,b⟩ := four_suffix g hi e
  have eq : track (p ++ (2 :: t) ++ [4]) = t ++ [4] := by
    unfold track
    rw [window_end,window_high p hi];rfl
  have eq' : track (p ++ (2 :: t) ++ [3] ++ u) = t := by
    unfold track
    rw [window_three _ b];simp only [track,window_high p hi]
  rw [eq] at bd ⊢
  rw [eq']
  have l := bd 4 (by simp)
  exact ⟨bd.prefix ⟨_,rfl⟩,score_append t (by decide) (by omega)⟩

end Googology.Y.One.Spine
