import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve5TypeI2Shell

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5TypeI2Shell

noncomputable section

/-- When the large-side estimate is unavailable, the strict quarter cap
and the fixed box product give the retained scale bounds. -/
theorem retainedSides_of_quarter_cutoff {X : ℕ} {b : TwoSmoothBox} {a σ r K : ℝ}
    (hx : 1 ≤ x X) (hK : 1 ≤ K) (hbox : FixedBox X b K) (hr' : r < 1 / 400)
    (har : 12 * r ≤ a) (hσ : 0 ≤ σ) (hsize : K ≤ x X ^ (1 / 8 : ℝ))
    (hshort : b.short ≤ x X ^ (1 / 4 - σ))
    (hlong : max b.left b.right ≤ x X ^ ((1 - a) / 2 + r)) :
    RetainedSides X b r ∧ x X ^ (a - 2 * r) ≤ K * b.short ∧
      x X ^ (1 / 4 + a / 2 + σ - r) ≤ K * min b.left b.right := by
  have hp := zero_lt_one.trans_le hx
  have hK₀ := zero_lt_one.trans_le hK
  have hy : 0 ≤ b.short := zero_le_one.trans hbox.1
  obtain ⟨hleft, hright⟩ := max_le_iff.mp hlong
  have hv := zero_lt_one.trans_le hbox.2.1
  have hw := zero_lt_one.trans_le hbox.2.2.1
  have hbase : x X ≤ K * b.short * b.left * b.right := by
    exact ((div_le_iff₀ hK₀).mp hbox.2.2.2.1).trans_eq (by ring)
  have hDiv (t : ℝ) : x X / x X ^ t = x X ^ (1 - t) := by
    nth_rw 1 [← Real.rpow_one (x X)]
    exact (Real.rpow_sub hp _ _).symm
  have hshortLo : x X ^ (a - 2 * r) ≤ K * b.short := by
    have hProd : x X ≤ (K * b.short) * x X ^ (1 - a + 2 * r) := calc
      _ ≤ _ := hbase
      _ ≤ (K * b.short) * x X ^ ((1 - a) / 2 + r) * x X ^ ((1 - a) / 2 + r) := by
        gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; congr 2; ring
    have H := (div_le_iff₀ (Real.rpow_pos_of_pos hp (1 - a + 2 * r))).mpr hProd
    rwa [hDiv, show 1 - (1 - a + 2 * r) = a - 2 * r by ring] at H
  have hsideLo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
      (ht' : t ≤ x X ^ ((1 - a) / 2 + r)) (hm : x X ≤ (K * s) * (b.short * t)) :
      x X ^ (1 / 4 + a / 2 + σ - r) ≤ K * s := by
    have hst : b.short * t ≤ x X ^ (1 / 4 - σ + ((1 - a) / 2 + r)) := by
      rw [Real.rpow_add hp]
      exact mul_le_mul hshort ht' ht.le (by positivity)
    have H := (div_le_iff₀ (Real.rpow_pos_of_pos hp (1 / 4 - σ + ((1 - a) / 2 + r)))).mpr
      (hm.trans (mul_le_mul_of_nonneg_left hst (by positivity)))
    rwa [hDiv, show 1 - (1 / 4 - σ + ((1 - a) / 2 + r)) = 1 / 4 + a / 2 + σ - r by ring] at H
  have hleftLo := hsideLo hv hw hright (hbase.trans_eq (by ring))
  have hrightLo := hsideLo hw hv hleft (hbase.trans_eq (by ring))
  have hminLo : x X ^ (1 / 4 + a / 2 + σ - r) ≤ K * min b.left b.right := by
    rcases le_total b.left b.right with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hlo : x X ^ (20 * r) ≤ min b.left b.right := by
    apply (mul_le_mul_iff_right₀ hK₀).mp
    calc
      K * x X ^ (20 * r) ≤ x X ^ (1 / 8 : ℝ) * x X ^ (20 * r) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = x X ^ (1 / 8 + 20 * r) := by rw [Real.rpow_add hp]
      _ ≤ x X ^ (1 / 4 + a / 2 + σ - r) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := hminLo
  have hu : x X ^ ((1 - a) / 2 + r) ≤ x X ^ (1 / 2 - 5 * r) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact ⟨⟨hleft.trans hu, hright.trans hu, hlo⟩, hshortLo, hminLo⟩

end

end Goldbach.DS7
