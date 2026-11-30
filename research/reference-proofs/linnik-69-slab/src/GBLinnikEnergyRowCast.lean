import GBLinnikEnergyRowReplay
import GBLinnikFejerLagFormula

open Finset
namespace GBLinnikEnergyRowData
open GBLinnikFejerLag GBLinnikFejerLagExact

theorem cwInt_eq {K s : ℕ} (hK : 7≤K) (hs : 0<s) (hs' : s<K) :
    cwInt K s=2*W9 K s := by
  unfold cwInt W9
  by_cases h : s=1
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    by_cases h' : s+4≤K
    · simp only [if_pos h',if_pos (show s≤K-4 by omega)]
      omega
    · simp only [if_neg h',if_neg (show ¬s≤K-4 by omega)]
      by_cases he : s+3=K
      · simp only [if_pos he,if_pos (show s=K-3 by omega)]
      · simp only [if_neg he,if_neg (show s≠K-3 by omega)]
        by_cases he' : s+2=K
        · simp only [if_pos he',if_pos (show s=K-2 by omega)]
        · simp only [if_neg he',if_neg (show s≠K-2 by omega)]

theorem cwRat_pos {K s : ℕ} (hK : 7≤K) (hs : 0<s) (hs' : s<K) :
    cw K s = (cwInt K s:ℝ)/(dwInt K:ℝ) := by
  rw [cw_exact hK hs hs',cwInt_eq hK hs hs']
  unfold dwInt
  push_cast
  rfl

theorem cwRat_zero {K : ℕ} (hK : 7≤K) :
    cw K 0 = (cwZeroInt K:ℝ)/(dwInt K:ℝ) := by
  rw [cw_exact_zero hK]
  unfold dwInt cwZeroInt
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem energy_cast {K lo hi q : ℕ} (hK : 7≤K) (c : ℚ) :
    (energy K lo hi q c:ℝ) =
      cw K 0*(diag lo hi q:ℝ) +
      (∑ s∈Ico 1 K,cw K s*((c-1:ℚ)*SU s+TU s:ℚ)) + (radiusTerm K lo:ℝ) := by
  unfold energy
  rw [cwRat_zero hK]
  have he : ∀ s∈Ico 1 K, cw K s = (cwInt K s:ℝ)/(dwInt K:ℝ) := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_Ico.mp hs
    exact cwRat_pos hK h1 h2
  push_cast
  rw [Finset.sum_div]
  have hm : (∑ s∈Ico 1 K,
      (cwInt K s:ℝ)*(((c:ℝ)-1)*(SU s:ℝ)+(TU s:ℝ))/(dwInt K:ℝ)) =
      ∑ s∈Ico 1 K,cw K s*(((c:ℝ)-1)*(SU s:ℝ)+(TU s:ℝ)) := by
    apply sum_congr rfl
    intro s hs
    rw [he s hs]
    ring
  rw [hm]
  ring

theorem energy_cast_le {x : RowItem} (hx : x∈rows) :
    let K := x.1.1; let r := x.1.2; let c := x.2.1
    cw K 0*(diag r.lo r.hi (lowerQ K r):ℝ) +
      (∑ s∈Ico 1 K,cw K s*((c.cap-1:ℚ)*SU s+TU s:ℚ)) + (radiusTerm K r.lo:ℝ) +
        (14/100:ℝ) ≤ (x.2.2.energy:ℝ) := by
  intro K r c
  have hg := checked x hx
  unfold rowGood at hg
  dsimp only at hg
  obtain ⟨hK,_,_,_,_,_,_,_,_,_,_,hE⟩ := hg
  rw [←energy_cast (K:=K) (by dsimp [K]; omega)]
  have hh := (Rat.cast_le (K:=ℝ)).mpr hE
  push_cast at hh
  exact hh

#print axioms energy_cast_le
end GBLinnikEnergyRowData
