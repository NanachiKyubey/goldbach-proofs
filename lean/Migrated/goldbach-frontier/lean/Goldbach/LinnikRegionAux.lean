import Goldbach.LinnikDefs

/-!
# Linnik module A, auxiliary geometry of `Linnik.region`

Elementary facts about `projection`, `moment` and `region γ`: homogeneity in the
direction, the eigenvalue bounds `(1 ∓ ‖z‖)/2` for unit directions, closedness,
boundedness, convexity, the radial bound `‖z‖ ≤ γ` and the strict interior nesting.
Helpers live in `Goldbach.Linnik.RegionA` to avoid clashes with the other modules.
-/

namespace Goldbach.Linnik.RegionA

open Set Metric Filter
open scoped Topology

noncomputable section

/-- Cauchy–Schwarz in the plane. -/
lemma cs_two (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma abs_le_norm_of_sq_le {t : ℝ} {z : ℂ} (h : t ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : |t| ≤ ‖z‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg z)
  rw [norm_sq_eq]; exact h

lemma unit_sq {w : ℂ} (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  rw [← norm_sq_eq, hw]; norm_num

/-- The deviation of twice the moment from one, for a unit direction. -/
def dev (w z : ℂ) : ℝ := z.re * (w.re ^ 2 - w.im ^ 2) + z.im * (2 * w.re * w.im)

lemma two_moment_eq {w : ℂ} (z : ℂ) (hw : ‖w‖ = 1) : 2 * moment w z = 1 + dev w z := by
  have h1 := unit_sq hw
  unfold moment dev
  linear_combination h1

lemma dev_abs_le {w : ℂ} (z : ℂ) (hw : ‖w‖ = 1) : |dev w z| ≤ ‖z‖ := by
  have h1 := unit_sq hw
  apply abs_le_norm_of_sq_le
  have h := cs_two z.re z.im (w.re ^ 2 - w.im ^ 2) (2 * w.re * w.im)
  have h2 : (w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
    ring
  rw [h2, h1] at h
  unfold dev
  linarith

/-- Lower eigenvalue bound of `M(z)`. -/
lemma moment_lower {w : ℂ} (z : ℂ) (hw : ‖w‖ = 1) : (1 - ‖z‖) / 2 ≤ moment w z := by
  have h := two_moment_eq z hw
  have h2 := (abs_le.1 (dev_abs_le z hw)).1
  linarith

/-- Upper eigenvalue bound of `M(z)`. -/
lemma moment_upper {w : ℂ} (z : ℂ) (hw : ‖w‖ = 1) : moment w z ≤ (1 + ‖z‖) / 2 := by
  have h := two_moment_eq z hw
  have h2 := (abs_le.1 (dev_abs_le z hw)).2
  linarith

lemma projection_abs_le (w z : ℂ) : |projection w z| ≤ ‖w‖ * ‖z‖ := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg w) (norm_nonneg z))
  rw [mul_pow, norm_sq_eq, norm_sq_eq]
  unfold projection
  exact cs_two _ _ _ _

lemma projection_ofReal_mul (c : ℝ) (w z : ℂ) :
    projection ((c : ℂ) * w) z = c * projection w z := by
  unfold projection
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

lemma moment_ofReal_mul (c : ℝ) (w z : ℂ) :
    moment ((c : ℂ) * w) z = c ^ 2 * moment w z := by
  unfold moment
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

/-- The defining inequality of `region γ` holds for every direction, not only unit ones. -/
lemma region_forall {γ : ℝ} {z : ℂ} (hz : z ∈ region γ) (w : ℂ) :
    projection w z ^ 2 ≤ γ ^ 2 * moment w z := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [projection, moment]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hc : 0 < ‖w‖⁻¹ := inv_pos.2 hn
    have hu : ‖((‖w‖⁻¹ : ℝ) : ℂ) * w‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact inv_mul_cancel₀ hn.ne'
    have h := hz.2 _ hu
    rw [projection_ofReal_mul, moment_ofReal_mul] at h
    have hc2 : 0 < (‖w‖⁻¹) ^ 2 := by positivity
    have h' : (‖w‖⁻¹) ^ 2 * projection w z ^ 2 ≤ (‖w‖⁻¹) ^ 2 * (γ ^ 2 * moment w z) := by
      calc (‖w‖⁻¹) ^ 2 * projection w z ^ 2 = (‖w‖⁻¹ * projection w z) ^ 2 := by ring
        _ ≤ γ ^ 2 * ((‖w‖⁻¹) ^ 2 * moment w z) := h
        _ = (‖w‖⁻¹) ^ 2 * (γ ^ 2 * moment w z) := by ring
    exact le_of_mul_le_mul_left h' hc2

/-- Radial bound: the direction `w = z` gives `‖z‖ ≤ γ`. -/
lemma region_norm_le {γ : ℝ} (hγ : 0 ≤ γ) {z : ℂ} (hz : z ∈ region γ) : ‖z‖ ≤ γ := by
  have h := region_forall hz z
  have hp : projection z z = ‖z‖ ^ 2 := by rw [norm_sq_eq]; unfold projection; ring
  have hm : moment z z = ‖z‖ ^ 2 * ((1 + z.re) / 2) := by
    rw [norm_sq_eq]; unfold moment; ring
  rw [hp, hm] at h
  have hx : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h1 : ‖z‖ ≤ 1 := hz.1
  have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hhalf : (1 + z.re) / 2 ≤ 1 := by linarith
  have h2 : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 * γ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (sq_nonneg γ) hs)
    nlinarith
  have key : ‖z‖ ^ 2 ≤ γ ^ 2 := by
    rcases eq_or_lt_of_le hs with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left h2 hpos
  exact (sq_le_sq₀ (norm_nonneg z) hγ).1 key

lemma continuous_projection (w : ℂ) : Continuous fun z : ℂ => projection w z := by
  unfold projection
  exact (continuous_const.mul Complex.continuous_re).add
    (continuous_const.mul Complex.continuous_im)

lemma continuous_moment (w : ℂ) : Continuous fun z : ℂ => moment w z := by
  unfold moment
  have h1 : Continuous fun z : ℂ => (1 + z.re) * w.re ^ 2 :=
    (continuous_const.add Complex.continuous_re).mul continuous_const
  have h2 : Continuous fun z : ℂ => 2 * z.im * w.re * w.im :=
    ((continuous_const.mul Complex.continuous_im).mul continuous_const).mul continuous_const
  have h3 : Continuous fun z : ℂ => (1 - z.re) * w.im ^ 2 :=
    (continuous_const.sub Complex.continuous_re).mul continuous_const
  exact ((h1.add h2).add h3).div_const 2

lemma region_eq (γ : ℝ) : region γ = closedBall (0 : ℂ) 1 ∩
    ⋂ w : ℂ, ⋂ (_ : ‖w‖ = 1), {z | projection w z ^ 2 ≤ γ ^ 2 * moment w z} := by
  ext z
  simp [region]

lemma isClosed_region (γ : ℝ) : IsClosed (region γ) := by
  rw [region_eq]
  refine isClosed_closedBall.inter (isClosed_iInter fun w => isClosed_iInter fun _ => ?_)
  exact isClosed_le ((continuous_projection w).pow 2) (continuous_const.mul (continuous_moment w))

lemma isBounded_region (γ : ℝ) : Bornology.IsBounded (region γ) :=
  isBounded_closedBall.subset fun _ hz => mem_closedBall_zero_iff.2 hz.1

lemma isCompact_region (γ : ℝ) : IsCompact (region γ) :=
  isCompact_of_isClosed_isBounded (isClosed_region γ) (isBounded_region γ)

lemma projection_combo (w z₁ z₂ : ℂ) (a b : ℝ) :
    projection w (a • z₁ + b • z₂) = a * projection w z₁ + b * projection w z₂ := by
  unfold projection
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

lemma moment_combo (w z₁ z₂ : ℂ) (a b : ℝ) (hab : a + b = 1) :
    moment w (a • z₁ + b • z₂) = a * moment w z₁ + b * moment w z₂ := by
  unfold moment
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  ring

lemma convex_region (γ : ℝ) : Convex ℝ (region γ) := by
  intro z₁ h₁ z₂ h₂ a b ha hb hab
  refine ⟨?_, fun w hw => ?_⟩
  · calc ‖a • z₁ + b • z₂‖ ≤ ‖a • z₁‖ + ‖b • z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
        have := h₁.1; have := h₂.1
        gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  · have e1 := h₁.2 w hw
    have e2 := h₂.2 w hw
    rw [projection_combo, moment_combo w z₁ z₂ a b hab]
    obtain rfl : b = 1 - a := by linarith
    have k1 := mul_le_mul_of_nonneg_left e1 ha
    have k2 := mul_le_mul_of_nonneg_left e2 hb
    have k3 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (projection w z₁ - projection w z₂))
    nlinarith

lemma projection_sub (w z z' : ℂ) :
    projection w z' = projection w z + projection w (z' - z) := by
  unfold projection
  simp only [Complex.sub_re, Complex.sub_im]
  ring

lemma moment_sub (w z z' : ℂ) :
    moment w z' = moment w z + dev w (z' - z) / 2 := by
  unfold moment dev
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- The explicit separation radius `min (1-γ) ((γ'^2-γ^2)(1-γ)/8)` of `region γ` inside
`region γ'`. -/
def sepRadius (γ γ' : ℝ) : ℝ := min (1 - γ) ((γ' ^ 2 - γ ^ 2) * (1 - γ) / 8)

lemma sepRadius_pos {γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ') (hγ' : γ' < 1) :
    0 < sepRadius γ γ' := by
  have hgap : 0 < γ' ^ 2 - γ ^ 2 := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  exact lt_min h1γ (by positivity)

/-- Uniform strict nesting with an explicit radius: the ball of radius `sepRadius γ γ'`
around each point of `region γ` lies in `region γ'`. -/
lemma region_ball_subset {γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ') (hγ' : γ' < 1)
    {z : ℂ} (hz : z ∈ region γ) : ball z (sepRadius γ γ') ⊆ region γ' := by
  have hzγ : ‖z‖ ≤ γ := region_norm_le hγ.le hz
  have hgap : 0 < γ' ^ 2 - γ ^ 2 := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  set δ : ℝ := (γ' ^ 2 - γ ^ 2) * (1 - γ) / 2 with hδ
  set ε : ℝ := sepRadius γ γ' with hε
  have hεpos : 0 < ε := sepRadius_pos hγ hγγ' hγ'
  have hε1 : ε ≤ 1 - γ := min_le_left _ _
  have hε2 : ε ≤ δ / 4 := by
    have : ε ≤ (γ' ^ 2 - γ ^ 2) * (1 - γ) / 8 := min_le_right _ _
    rw [hδ]; linarith
  intro z' hz'
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  refine ⟨?_, fun w hw => ?_⟩
  · calc ‖z'‖ = ‖z + (z' - z)‖ := by congr 1; ring
      _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  · rw [projection_sub w z z', moment_sub w z z']
    have hPabs : |projection w z| ≤ 1 := by
      have := projection_abs_le w z
      rw [hw, one_mul] at this
      linarith
    have heabs : |projection w (z' - z)| ≤ ε := by
      have := projection_abs_le w (z' - z)
      rw [hw, one_mul] at this
      linarith
    have hfabs : |dev w (z' - z)| ≤ ε := by
      have := dev_abs_le (z' - z) hw
      linarith
    have hmlow : (1 - γ) / 2 ≤ moment w z := by
      have := moment_lower z hw
      linarith
    have hz0 : projection w z ^ 2 ≤ γ ^ 2 * moment w z := hz.2 w hw
    have hPe : projection w z * projection w (z' - z) ≤ ε := by
      calc projection w z * projection w (z' - z)
          ≤ |projection w z * projection w (z' - z)| := le_abs_self _
        _ = |projection w z| * |projection w (z' - z)| := abs_mul _ _
        _ ≤ 1 * ε := mul_le_mul hPabs heabs (abs_nonneg _) zero_le_one
        _ = ε := one_mul _
    have he2 : projection w (z' - z) ^ 2 ≤ ε := by
      have h1 : projection w (z' - z) ^ 2 ≤ ε ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_pos hεpos]; exact heabs)
      nlinarith [mul_nonneg hεpos.le (show 0 ≤ 1 - ε by linarith)]
    have hγ'1 : γ' ^ 2 ≤ 1 := by nlinarith
    have hf' : -ε ≤ dev w (z' - z) := (abs_le.1 hfabs).1
    have hγ'f : -ε ≤ γ' ^ 2 * dev w (z' - z) := by
      have k1 := mul_le_mul_of_nonneg_left hf' (sq_nonneg γ')
      have k2 : γ' ^ 2 * ε ≤ ε := mul_le_of_le_one_left hεpos.le hγ'1
      linarith
    have hgm : δ ≤ (γ' ^ 2 - γ ^ 2) * moment w z := by
      rw [hδ]
      have := mul_le_mul_of_nonneg_left hmlow hgap.le
      linarith
    nlinarith

/-- Strict nesting `region γ ⊆ interior (region γ')`. -/
lemma region_subset_interior {γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ') (hγ' : γ' < 1) :
    region γ ⊆ interior (region γ') := by
  intro z hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  exact ⟨_, sepRadius_pos hγ hγγ' hγ', region_ball_subset hγ hγγ' hγ' hz⟩

end

end Goldbach.Linnik.RegionA
