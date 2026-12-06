import Goldbach.DoubleSieve3MeanData
import Goldbach.DoubleSieve3SignData
import Goldbach.DoubleSieve3ProfileMass
import Goldbach.DoubleSieve3ProfileMassFive

/-! The certificate on 524/68/296. The rounded lower bound for the net is 0.0006667408321. -/

namespace Goldbach

open DS3Mean DS3Sign

theorem ds3_certificate_1500 : ds3Certificate dsTau3Minus dsTau3Plus (1 / 1500) := by
  refine ⟨ds3TableOK_dsTau3Minus, ds3TableOK_dsTau3Plus, ds3SignMinus_dsTau3Minus,
    ds3SignPlus_dsTau3Plus, gridF ds3GridRows, gridOK, ?_⟩
  have hM : (((((1945278616240456494421960169564 : ℕ) : ℚ) - ((6040162908722221548477946000886 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds3MeanLB dsTau3Minus (gridF ds3GridRows) := meanM
  have hP : (((((3125645320654700210824118917206 : ℕ) : ℚ) - ((844298423893838795780652202996 : ℕ) : ℚ)) /
      10 ^ 30 : ℚ) : ℝ) ≤ ds3MeanLB (dsNeg dsTau3Plus) (gridF ds3GridRows) := meanP
  have hZ : ((ds3Gv (gridF ds3GridRows) 67072 : ℚ) : ℝ) = (4326540730151358387498109 : ℝ) / 10 ^ 24 := by
    rw [gv_top ds3GridRows _ gridTop]
    push_cast
    ring
  have hR0 : 0 ≤ ds3RMass dsTau3Minus := add_nonneg (Ds3Am.rmass2_nonneg _) (Ds3Am.rmass5_nonneg _)
  exact net_ge dsTau3Minus dsTau3Plus (gridF ds3GridRows) (1 / 1500) _ _ _ _ hZ hM hP
    ds3RMass_dsTau3Minus_le hR0 (by norm_num) (by norm_num)

theorem ds3_certificate : ds3Certificate dsTau3Minus dsTau3Plus (1 / 3000) := by
  obtain ⟨hm, hp, hsm, hsp, f, hf, hn⟩ := ds3_certificate_1500
  exact ⟨hm, hp, hsm, hsp, f, hf, (by norm_num : (1 / 3000 : ℝ) ≤ 1 / 1500).trans hn⟩

end Goldbach
