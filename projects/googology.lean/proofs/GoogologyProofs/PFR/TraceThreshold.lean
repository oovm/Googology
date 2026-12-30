module
public import GoogologyProofs.PFR.ShortMargin
public import GoogologyProofs.PFR.TerminalGap

@[expose] public section

namespace Googology.PFR

/-! ## A high sum on an actual path forces a large second output -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem firstTwelve : 12 ∣ after 52969 0 ∧ (after 52969 0).factorization 3 = 1 := by
  have he : after 52969 0 % 1440 = 444 := feedback1440
  have h1 : 3^1 ∣ after 52969 0 := by omega
  have h2 : ¬ 3^2 ∣ after 52969 0 := by omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (afterPos 0).ne'] at h1 h2
  constructor <;> omega

theorem traceForcesLarge {u : ℕ} {l : List ℕ} (h : PrimeTrace (after 52969 0) l)
    (he : after 52969 0+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u)
    (hi : 2*(graham 1+1+1)*(u-(1+traceWeight l)) ≤ u) :
    2*graham 2 ≤ after 52969 1 := by
  rcases secondGap with hl | hw
  · have ht : ¬ Tall (graham 1+1) (after 52969 0) := fun h' => (not_lt.mpr hl.le) (oneChainEnough h')
    obtain ⟨w,g,b,hw,hs,hz⟩ := traceSlot h (afterPos 0) (RootSlot.root (n:=after 52969 0))
    rw [Nat.one_mul,firstTwelve.2] at hz
    have hh := shortMargin hs firstTwelve.1 hw he hu (Nat.ordProj_dvd (g*w) 3) ht
    rw [hz] at hh
    exact (not_lt.mpr hi hh).elim
  · exact hw

theorem hitSquare {n u p : ℕ} (hn : 12 ∣ n) (hn0 : 6 < n) (hp : p ∈ Reach n)
    (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) :
    orderAt 3 p < u ∧ 6*3^(2*orderAt 3 p) < n := by
  have hpr := reachPrime (by omega : 0 < n) hp
  have h2 := hpr.two_le
  by_cases hp3 : 3 < p
  · obtain ⟨g,b,hg⟩ := slotPrime (by omega : 0 < n) .root p hp
    have hb : 0 < b := by
      have hle : p ≤ n := by
        have hc : Covers 1 n ((Reach n).filter (fun x => x ≤ n)) := by
          refine ⟨fun r hr hd hh => Finset.mem_filter.mpr ⟨(reachSpec (by omega : 0 < n)).1 r hr hd hh,
            Nat.le_of_dvd (by omega) hd⟩,?_⟩
          intro r hr q hq hd hh
          obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hr
          have h1 := (reachPrime (by omega : 0 < n) hm).one_lt
          have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hd
          exact Finset.mem_filter.mpr ⟨(reachSpec (by omega : 0 < n)).2 r hm q hq hd hh,by omega⟩
        exact (Finset.mem_filter.mp (hitsMinimal (c:=1) (by omega : 0 < n) hc hp)).2
      rcases slotShape hg with ⟨hw,_,_⟩ | ⟨_,_,_,hb⟩ <;> omega
    have hm : 2*u+6 ≤ 3^u := by
      have hh := squareRoom u (by omega)
      have hh' := Nat.mul_le_mul_right u (show 2 ≤ u by omega)
      unfold E at hh;omega
    exact slotSquare hg hn (by omega) hb he hm
  · have hh : orderAt 3 p = 0 := Nat.factorization_eq_zero_of_lt (by omega)
    rw [hh];simp;omega

end Googology.PFR
