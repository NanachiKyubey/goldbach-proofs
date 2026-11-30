import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace GBLinnikLaplaceParameter

noncomputable def z (N : ℕ) (δ v : ℝ) : ℂ :=
  ((6/5:ℂ) - 2*(Real.pi:ℂ)*((δ+v:ℝ):ℂ)*Complex.I)/(N:ℂ)

theorem re_z (N : ℕ) (δ v : ℝ) :
    (z N δ v).re = (6/5:ℝ)/N := by
  unfold z
  rw [← Complex.ofReal_natCast]
  simp [Complex.mul_re, Complex.mul_im]

theorem re_z_pos {N : ℕ} (hN : 0 < N) (δ v : ℝ) :
    0 < (z N δ v).re := by
  rw [re_z]
  positivity

theorem norm_z_le {N : ℕ} (_hN : 0 < N) (δ v : ℝ) :
    ‖z N δ v‖ ≤ ((6/5:ℝ)+2*Real.pi*|δ+v|)/N := by
  rw [z, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans_eq ?_
  simp [Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]

theorem norm_z_le_one {N : ℕ} (hN : 0 < N) (δ v : ℝ)
    (h : (6/5:ℝ)+2*Real.pi*|δ+v| ≤ N) :
    ‖z N δ v‖ ≤ 1 := by
  exact (norm_z_le hN δ v).trans ((div_le_iff₀ (by positivity)).mpr (by simpa using h))

theorem outside_unit_implies_tail {N : ℕ} (hN : 5 ≤ N) (δ v : ℝ)
    (hδ : |δ| ≤ (N:ℝ)/32) (hz : 1 < ‖z N δ v‖) : (N:ℝ)/16 < |v| := by
  by_contra! hv
  have hdist : |δ+v| ≤ (N:ℝ)/32+(N:ℝ)/16 :=
    (abs_add_le δ v).trans (add_le_add hδ hv)
  have hπ : 2*Real.pi*|δ+v| ≤ 8*|δ+v| :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _)
  have hnreal : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hcut : (6/5:ℝ)+2*Real.pi*|δ+v| ≤ N := by linarith
  exact (not_le_of_gt hz) (norm_z_le_one (by omega) δ v hcut)

end GBLinnikLaplaceParameter
