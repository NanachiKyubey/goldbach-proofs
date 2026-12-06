import Goldbach.DoubleSieve2MeanData
import Goldbach.DoubleSieve2SignData
import Goldbach.DoubleSieve2ProfileMass
import Goldbach.DoubleSieve2ProfileMassFive

/-!
# Double sieve 2: the finite certificate at `11/84` (module D2-data)

`Goldbach.ds2_certificate : ds2Certificate dsTau2Minus dsTau2Plus (1/3000)`, with no hypotheses.

* tables, signs, overshoot mass: S2-data (`ds2TableOK_dsTau2Minus`, `ds2TableOK_dsTau2Plus`,
  `ds2SignMinus_dsTau2Minus`, `ds2SignPlus_dsTau2Plus`, `ds2RMass_dsTau2Minus_le`);
  `0 ≤ ds2RMass` from A2m (`Ds2Am.rmass2_nonneg`, `Ds2Am.rmass5_nonneg`);
* the grid `f = gridF ds2GridRows` (`ds2GridOK`: `gridOK`), `f 43008 = 4287508790697788098385048`;
* `ds2MeanLB dsTau2Minus f ≥ (1764843316568897143907168557477 - 5986800911518365453511563085368)/10^30`
  `= -4.2219575949…` (`meanM`) and
  `ds2MeanLB (dsNeg dsTau2Plus) f ≥ (3074435091763377565458426499611 - 827878545428418015232843059273)/10^30`
  `= 2.2465565463…` (`meanP`): sums of the floors at scale `10^30` of the exact box terms, one per uncut box
  and one per sub-box of a cut box (`Goldbach/DoubleSieve2MeanData*.lean`);
* net `≥ 0.0003952236 ≥ 1/3000` (`net_ge`, `norm_num`).
-/

namespace Goldbach

open DS2Mean DS2Sign

theorem ds2_certificate : ds2Certificate dsTau2Minus dsTau2Plus (1 / 3000) := by
  refine ⟨ds2TableOK_dsTau2Minus, ds2TableOK_dsTau2Plus, ds2SignMinus_dsTau2Minus,
    ds2SignPlus_dsTau2Plus, gridF ds2GridRows, gridOK, ?_⟩
  have hM : (((((1764843316568897143907168557477 : ℕ) : ℚ) - ((5986800911518365453511563085368 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds2MeanLB dsTau2Minus (gridF ds2GridRows) := meanM
  have hP : (((((3074435091763377565458426499611 : ℕ) : ℚ) - ((827878545428418015232843059273 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds2MeanLB (dsNeg dsTau2Plus) (gridF ds2GridRows) := meanP
  have hZ : ((ds2Gv (gridF ds2GridRows) 43008 : ℚ) : ℝ) = (4287508790697788098385048 : ℝ) / 10 ^ 24 := by
    rw [gv_top ds2GridRows _ gridTop]
    push_cast
    ring
  have hR0 : 0 ≤ ds2RMass dsTau2Minus := add_nonneg (Ds2Am.rmass2_nonneg _) (Ds2Am.rmass5_nonneg _)
  exact net_ge dsTau2Minus dsTau2Plus (gridF ds2GridRows) (1 / 3000) _ _ _ _ hZ hM hP
    ds2RMass_dsTau2Minus_le hR0 (by norm_num) (by norm_num)

end Goldbach
