import GoogologyProofs.GrahamCube.Upper
import GoogologyProofs.GrahamCube.Lower

/-! Three specified bit translations have threshold seven. For the lower
bound, adjoin complementary bits to obtain three coordinate transpositions. -/

namespace GoogologyProofs.GrahamCube
variable {n : Nat} {s : Fin 3 → Fin n}

def toggle (i : Fin n) (x : Vertex n) : Vertex n := fun j => if j = i then !(x j) else x j

def Translations (c : Coloring n) (s : Fin 3 → Fin n) : Prop :=
  ∀ i x y, c (toggle (s i) x) (toggle (s i) y) = c x y

private def double (s : Fin 3 → Fin n) (x : Vertex n) : Vertex (n+3) :=
  Fin.addCases (motive := fun _ => Bool) x (fun i => !(x (s i)))

private theorem double_box {x y z w : Vertex n} (h : Box x y z w) :
    Box (double s x) (double s y) (double s z) (double s w) := by
  have inj : Function.Injective (double s) := by
    intro u v e
    funext i
    simpa [double] using congrFun e (i.castAdd 3)
  refine ⟨fun e => h.1 (inj e),fun e => h.2.1 (inj e),?_⟩
  intro i
  induction i using Fin.addCases with
  | left j => simpa [double] using h.2.2 j
  | right j => simpa [double,Pattern] using h.2.2 (s j)

private theorem double_swap (inj : Function.Injective s) (i : Fin 3) (x : Vertex n) :
    double s (toggle (s i) x) = double s x ∘ Equiv.swap ((s i).castAdd 3) (i.natAdd n) := by
  funext j
  have ne (t : Fin n) (u : Fin 3) : t.castAdd 3 ≠ u.natAdd n := by
    simp [Fin.ext_iff]; omega
  rw [Function.comp_apply,Equiv.swap_apply_def]
  induction j using Fin.addCases with
  | left k =>
    by_cases h : k = s i
    · subst k; simp [double,toggle]
    · have hk : k.castAdd 3 ≠ (s i).castAdd 3 := fun e => h (Fin.ext (congrArg (fun j : Fin (n+3) => j.val) e))
      simp [double,toggle,h,hk,ne]
  | right k =>
    by_cases h : k = i
    · subst k; simp [double,toggle,(ne _ _).symm]
    · have hk : k.natAdd n ≠ i.natAdd n := by simp [Fin.ext_iff] at h ⊢; exact h
      simp [double,toggle,(ne _ _).symm,hk,inj.eq_iff,h]

theorem translation_lower (inj : Function.Injective s) (hn : n ≤ 6) :
    ∃ c : Coloring n, Undirected c ∧ Translations c s ∧ ¬ HasPlane c := by
  let c : Coloring n := fun x y => nineColor (double s x) (double s y)
  have sym : Undirected c := fun _ _ => nine_undirected _ _
  refine ⟨c,sym,?_,?_⟩
  · intro i x y
    unfold c
    rw [double_swap inj,double_swap inj]; exact nine_invariant _ _ _
  · intro e
    obtain ⟨x,y,z,w,b,h,m⟩ := (hasPlane_iff_boxes sym).mp e
    exact nine_avoids (n := n+3) (by omega)
      ((hasPlane_iff_boxes nine_undirected).mpr ⟨_,_,_,_,b,double_box (s := s) h,m⟩)

private def readBits (x : Vertex 10) : Vertex 7 := fun i => x (i.castAdd 3)

private theorem seven_box {x y z w : Nat} (h : Slice.Valid x y z w) :
    Box (readBits (Slice.embed x)) (readBits (Slice.embed y))
      (readBits (Slice.embed z)) (readBits (Slice.embed w)) := by
  have inj {a b : Nat} (ha : a < 128) (hb : b < 128)
      (e : readBits (Slice.embed a) = readBits (Slice.embed b)) : a = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · simpa [readBits,Slice.embed,hi] using congrFun e ⟨i,hi⟩
    · have bound : 128 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) (show 7 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le bound),Nat.testBit_lt_two_pow (hb.trans_le bound)]
  have pat := (Slice.valid_box h).2.2
  obtain ⟨hx,hy,hz,_,xy,xz,_⟩ := h
  exact ⟨fun e => xy (inj hx hy e),fun e => xz (inj hx hz e),fun i => pat (i.castAdd 3)⟩

theorem seven {c : Coloring 7} (sym : Undirected c)
    (tr : Translations c (fun i => i.castAdd 4)) : HasPlane c := by
  let d : Coloring 10 := fun x y => c (readBits x) (readBits y)
  have sd : Undirected d := fun _ _ => sym _ _
  have changeBit (i : Fin 3) (k : Nat) : readBits (Slice.embed (k ^^^ 2^i.val)) =
      toggle (i.castAdd 4) (readBits (Slice.embed k)) := by
    funext j
    simp [readBits,Slice.embed,toggle,j.isLt,Fin.ext_iff,Nat.testBit_xor]
    split <;> simp_all [eq_comm]
  have hd : Slice.Local d := by
    intro i x y
    unfold d
    rw [changeBit,changeBit]; exact tr i _ _
  obtain ⟨x,y,z,w,b,ok,xy,xz,xw,yz,yw,zw⟩ := Slice.orbit_plane (Slice.raw d)
  have box := seven_box ok
  obtain ⟨hx,hy,hz,hw,_⟩ := ok
  have lift {u t : Nat} (hu : u < 128) (ht : t < 128) (e : Slice.raw d (Slice.orbit u t) = b) :
      c (readBits (Slice.embed u)) (readBits (Slice.embed t)) = b := (Slice.factor sd hd hu ht).symm.trans e
  exact ⟨_,_,_,_,b,box.distinct,box.coplanar,lift hx hy xy,lift hx hz xz,
    lift hx hw xw,lift hy hz yz,lift hy hw yw,lift hz hw zw⟩

private theorem face_toggle {slot : Fin 7 → Fin n} (inj : Function.Injective slot)
    (i : Fin 7) (x : Vertex 7) : face slot (toggle i x) = toggle (slot i) (face slot x) := by
  funext j
  by_cases hi : ∃ k, slot k = j
  · obtain ⟨k,rfl⟩ := hi
    simp [face,inj.extend_apply,toggle,inj.eq_iff]
  · have ne : j ≠ slot i := fun e => hi ⟨i,e.symm⟩
    simp [toggle,ne,face,Function.extend_apply' _ _ _ hi]

theorem translation_threshold (inj : Function.Injective s) :
    (∀ c : Coloring n, Undirected c → Translations c s → HasPlane c) ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,sym,tr,fail⟩ := translation_lower inj (by omega)
    exact fail (h c sym tr)
  · intro hn c sym tr
    let inc : Fin 7 → Fin n := fun j => ⟨j.val,by omega⟩
    have hi : Function.Injective inc := fun _ _ e => Fin.ext (congrArg (fun j : Fin n => j.val) e)
    let ix := fun i : Fin 3 => i.castAdd 4
    have hx : Function.Injective ix := fun _ _ e => Fin.ext (congrArg (fun j : Fin 7 => j.val) e)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (inc ∘ ix) s (hi.comp hx) inj
    let slot := σ ∘ inc
    have hs : Function.Injective slot := σ.injective.comp hi
    let d : Coloring 7 := fun x y => c (face slot x) (face slot y)
    have sd : Undirected d := fun _ _ => sym _ _
    have td : Translations d ix := by
      intro i x y
      unfold d
      rw [face_toggle hs,face_toggle hs,show slot (ix i) = s i from hσ i]
      exact tr i _ _
    obtain ⟨x,y,z,w,b,h,m⟩ := (hasPlane_iff_boxes sd).mp (seven sd td)
    exact (hasPlane_iff_boxes sym).mpr ⟨_,_,_,_,b,face_box hs h,m⟩

end GoogologyProofs.GrahamCube
