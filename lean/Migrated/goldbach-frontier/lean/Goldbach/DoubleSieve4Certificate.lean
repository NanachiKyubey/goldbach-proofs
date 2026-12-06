import Goldbach.DoubleSieve4MeanData
import Goldbach.DoubleSieve4SignData
import Goldbach.DoubleSieve4ProfileMass
import Goldbach.DoubleSieve4ProfileMassFive

/-! The certificate on 641/83/362. The rounded lower bound for the net is 0.0000870431334. -/

namespace Goldbach

open DS4Mean DS4Sign

theorem ds4_certificate : ds4Certificate dsTau4Minus dsTau4Plus (1 / 12000) := by
  refine ⟨ds4TableOK_dsTau4Minus, ds4TableOK_dsTau4Plus, ds4SignMinus_dsTau4Minus,
    ds4SignPlus_dsTau4Plus, gridF ds4GridRows, gridOK, ?_⟩
  have hM : (((((1961684181916952444205829893506 : ℕ) : ℚ) - ((6054818157490179631049809169041 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds4MeanLB dsTau4Minus (gridF ds4GridRows) := meanM
  have hP : (((((3141664019552244093258217376680 : ℕ) : ℚ) - ((852347853628388215763638225066 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds4MeanLB (dsNeg dsTau4Plus) (gridF ds4GridRows) := meanP
  have hZ : ((ds4Gv (gridF ds4GridRows) 82048 : ℚ) : ℝ) = (4336090713527763306017701 : ℝ) / 10 ^ 24 := by
    rw [gv_top ds4GridRows _ gridTop]
    push_cast
    ring
  have hR0 : 0 ≤ ds4RMass dsTau4Minus := add_nonneg (Ds4Am.rmass2_nonneg _) (Ds4Am.rmass5_nonneg _)
  exact net_ge dsTau4Minus dsTau4Plus (gridF ds4GridRows) (1 / 12000) _ _ _ _ hZ hM hP
    ds4RMass_dsTau4Minus_le hR0 (by norm_num) (by norm_num)

end Goldbach
