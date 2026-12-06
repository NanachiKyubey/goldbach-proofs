import Goldbach.LinnikDeviationAuxCover

/-!
# Module B, part 5: the interior nesting of the regions, proved locally

`region_subset_interior : 0 < γ → γ < γ' → γ' < 1 → region γ ⊆ interior (region γ')`.
This is the second half of `lk_region`; proving it here makes module B independent of A.

* `norm_le_of_mem_region`: `‖z‖ ≤ γ` on `region γ` (direction `w = z/‖z‖`, where
  `moment w z = (1 + Re z)/2 ≤ 1`).
* On `region γ` every `moment w z ≥ (1-γ)/2`, so each constraint has slack at least
  `(γ'² - γ²)(1-γ)/2` at level `γ'`. Both `projection w` and `moment w` are Lipschitz in `z`
  uniformly over unit `w`, so a ball of radius `η = min (1-γ) ((γ'²-γ²)(1-γ)/8)` stays inside.
-/

namespace Goldbach.Linnik.Deviation

open Topology

noncomputable section

lemma abs_projection_le {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) : |projection w z| ≤ ‖z‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  have hz2 := norm_sq_re_im z
  have hsq : projection w z ^ 2 ≤ ‖z‖ ^ 2 := by
    unfold projection
    rw [hz2]
    nlinarith [sq_nonneg (w.re * z.im - w.im * z.re)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg z))

lemma projection_sub (w z₁ z₂ : ℂ) :
    projection w z₁ - projection w z₂ = projection w (z₁ - z₂) := by
  unfold projection
  simp only [Complex.sub_re, Complex.sub_im]
  ring

lemma moment_sub (w z₁ z₂ : ℂ) : moment w z₁ - moment w z₂ = lin2 w (z₁ - z₂) / 2 := by
  rw [moment_eq, moment_eq, lin2_sub]
  ring

/-- Points of `region γ` have modulus at most `γ`. -/
lemma norm_le_of_mem_region {γ : ℝ} (h0 : 0 ≤ γ) {z : ℂ} (hz : z ∈ region γ) : ‖z‖ ≤ γ := by
  obtain ⟨hz1, hcon⟩ := hz
  rcases eq_or_ne z 0 with h | h
  · rw [h, norm_zero]
    exact h0
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h
  have hz2 : z.re ^ 2 + z.im ^ 2 = r ^ 2 := (norm_sq_re_im z).symm
  set w : ℂ := ⟨z.re / r, z.im / r⟩ with hwdef
  have hw : ‖w‖ = 1 := by
    have : ‖w‖ ^ 2 = 1 := by
      rw [norm_sq_re_im]
      simp only [hwdef]
      field_simp
      linarith
    have hn := norm_nonneg w
    nlinarith
  have hP : projection w z = r := by
    unfold projection
    simp only [hwdef]
    field_simp
    linarith
  have hM : moment w z = (1 + z.re) / 2 := by
    unfold moment
    simp only [hwdef]
    field_simp
    linear_combination (1 + z.re) * hz2
  have h1 := hcon w hw
  rw [hP, hM] at h1
  have hre : z.re ≤ r := Complex.re_le_norm z
  have hg2 : r ^ 2 ≤ γ ^ 2 := by
    have : γ ^ 2 * ((1 + z.re) / 2) ≤ γ ^ 2 := by
      have : (1 + z.re) / 2 ≤ 1 := by linarith
      exact mul_le_of_le_one_right (sq_nonneg γ) this
    linarith
  nlinarith

/-- Strict interior nesting of the regions. -/
lemma region_subset_interior {γ γ' : ℝ} (h0 : 0 < γ) (h1 : γ < γ') (h2 : γ' < 1) :
    region γ ⊆ interior (region γ') := by
  intro z hz
  have hzn : ‖z‖ ≤ γ := norm_le_of_mem_region h0.le hz
  have hgap : 0 < γ' ^ 2 - γ ^ 2 := by nlinarith
  set η := min (1 - γ) ((γ' ^ 2 - γ ^ 2) * (1 - γ) / 8) with hη
  have hη0 : 0 < η := lt_min (by linarith) (div_pos (mul_pos hgap (by linarith)) (by norm_num))
  have hη1 : η ≤ 1 - γ := min_le_left _ _
  have hη2 : η ≤ (γ' ^ 2 - γ ^ 2) * (1 - γ) / 8 := min_le_right _ _
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨η, hη0, fun z' hz' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  refine ⟨?_, fun w hw => ?_⟩
  · calc ‖z'‖ = ‖z + (z' - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  · set P := projection w z
    set M := moment w z
    set d := projection w z' - projection w z with hd
    set l := moment w z' - moment w z with hl
    have hdb : |d| ≤ η := by
      rw [hd, projection_sub]
      exact (abs_projection_le hw _).trans hz'.le
    have hlb : |l| ≤ η / 2 := by
      rw [hl, moment_sub, abs_div, abs_two]
      have := (abs_lin2_le hw (z' - z)).trans hz'.le
      linarith
    have hPb : |P| ≤ 1 := (abs_projection_le hw z).trans (by linarith)
    have hMb : (1 - γ) / 2 ≤ M := by
      have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
      have := abs_lin2_le hw z
      have := neg_abs_le (lin2 w z)
      simp only [M]
      rw [moment_eq, hw2]
      linarith
    have hcon : P ^ 2 ≤ γ ^ 2 * M := hz.2 w hw
    have hP' : projection w z' = P + d := by rw [hd]; ring
    have hM' : moment w z' = M + l := by rw [hl]; ring
    rw [hP', hM']
    have hPd : P * d ≤ η := by
      have h3 : P * d ≤ |P| * |d| := by rw [← abs_mul]; exact le_abs_self _
      have h4 : |P| * |d| ≤ 1 * η := mul_le_mul hPb hdb (abs_nonneg _) zero_le_one
      linarith
    have hdd : d ^ 2 ≤ η := by
      have h3 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      have h4 : |d| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdb 2
      have h5 : η ^ 2 ≤ η := by nlinarith
      linarith
    have hγ'l : -(η / 2) ≤ γ' ^ 2 * l := by
      have h3 : -(η / 2) ≤ l := (abs_le.mp hlb).1
      have hγ'2 : γ' ^ 2 ≤ 1 := by nlinarith
      have hγ'0 : 0 ≤ γ' ^ 2 := sq_nonneg _
      rcases le_total 0 l with hl0 | hl0
      · nlinarith
      · nlinarith
    have hslack : 4 * η ≤ (γ' ^ 2 - γ ^ 2) * M := by
      have : (γ' ^ 2 - γ ^ 2) * ((1 - γ) / 2) ≤ (γ' ^ 2 - γ ^ 2) * M :=
        mul_le_mul_of_nonneg_left hMb hgap.le
      linarith
    nlinarith

end

end Goldbach.Linnik.Deviation
