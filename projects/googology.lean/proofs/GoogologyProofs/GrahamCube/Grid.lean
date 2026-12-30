module

public import GoogologyProofs.GrahamCube.Blocks

/-! The last two blocks. Choose three equal rows per column, repeat the
whole record in another column, then keep two rows of the same cross colour. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid

set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096

abbrev Inner := Vertex 4
abbrev Row := Vertex 258
abbrev Col := Vertex 1800
abbrev Table := Inner × Inner → Bool
abbrev Triple := Row × Row × Row
abbrev Record := Triple × Table × Table × Table × Table

private theorem three (f : Row → Table) : ∃ t : Triple,
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ f t.1 = f t.2.1 ∧ f t.1 = f t.2.2 := by
  classical
  obtain ⟨a,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by
    simp only [Row,Table,Inner,Vertex,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    decide +kernel)
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hy hz
  exact ⟨(x,y,z),xy,xz,yz,hx.trans hy.symm,hx.trans hz.symm⟩

variable {n : Nat} {c : Coloring n}
abbrev Sheet (c : Coloring n) := Stage c 4 (258+1800)

def atCell (s : Sheet c) (r : Row) (j : Col) (x : Inner) := s.map x (join r j)

def tab (s : Sheet c) (r t : Row) (j : Col) : Table := fun a =>
  c (atCell s r j a.1) (atCell s t j a.2)

def black : Inner := fun _ => false

def across (s : Sheet c) (j k : Col) (r : Row) := c (atCell s r j black) (atCell s r k black)

structure Match (s : Sheet c) (x y : Row) (j k : Col) : Prop where
  rows : x ≠ y
  cols : j ≠ k
  first : tab s x x j = tab s y y j
  second : tab s x x k = tab s y y k
  common : tab s x x j = tab s x x k
  horizontal : tab s x y j = tab s x y k
  vertical : across s j k x = across s j k y

theorem grid (s : Sheet c) : ∃ x y j k, Match s x y j k := by
  classical
  choose t h using fun j => three (fun r => tab s r r j)
  let record : Col → Record := fun j =>
    let (x,y,z) := t j
    (t j,tab s x x j,tab s x y j,tab s x z j,tab s y z j)
  obtain ⟨j,k,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt record (by
    simp only [Record,Triple,Table,Col,Row,Inner,Vertex,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    decide +kernel)
  have hj := h j
  have hk := h k
  have tt : t j = t k := congrArg Prod.fst eq
  unfold record at eq
  rw [← tt] at hk eq
  generalize t j = p at hj hk eq
  obtain ⟨x,y,z⟩ := p
  simp only [Prod.mk.injEq,true_and] at eq
  obtain ⟨xy,xz,yz,ab,ac⟩ := hj
  obtain ⟨_,_,_,de,df⟩ := hk
  obtain ⟨base,ax,ay,az⟩ := eq
  by_cases a : across s j k x = across s j k y
  · exact ⟨x,y,j,k,xy,ne,ab,de,base,ax,a⟩
  by_cases b : across s j k x = across s j k z
  · exact ⟨x,z,j,k,xz,ne,ac,df,base,ay,b⟩
  have last : across s j k y = across s j k z := by
    revert a b
    cases across s j k x <;> cases across s j k y <;> cases across s j k z <;> decide
  exact ⟨y,z,j,k,yz,ne,ab.symm.trans ac,de.symm.trans df,ab.symm.trans (base.trans de),az,last⟩

end GoogologyProofs.GrahamCube.Grid
