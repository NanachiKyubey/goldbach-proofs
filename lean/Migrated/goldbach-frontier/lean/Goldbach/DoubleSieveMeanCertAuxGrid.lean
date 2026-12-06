import Goldbach.DoubleSieveMeanCertAuxDensity

/-! Double sieve, module C: the integer density array `dsGridOK` approximates `dsF` on the mesh
`i/19200`, `2560 ≤ i ≤ 19200`, with error `≤ i/10^10 ≤ 1.92·10⁻⁶ ≤ dsGridErr = 2·10⁻⁵` (frozen
interface `ds_grid_error`).  Parameterized copy of `SieveRange4MeanCertAuxGrid` (`16016 → 19200`,
`2288 → 2560`): same induction, the previous node weight plus the trapezoid width is the new node
weight, so the inherited errors form a convex combination.  The budget inequality of the induction
step is `(3375/48)·19200⁻³ + 10⁻¹² ≤ (4/15)·10⁻¹⁰` (the step is taken at `s ≥ 2t = 4/15`). -/

namespace Goldbach.DoubleSieveMeanCert

open Set MeasureTheory
open scoped Interval

noncomputable section

def gridPoint (i : ℕ) : ℝ := (i : ℝ) / 19200

def gridApprox (z : ℕ → ℕ) (i : ℕ) : ℝ := (z i : ℝ) / (10^12 * gridPoint i)

private lemma point_theta : gridPoint 2560 = dsTheta := by norm_num [gridPoint, dsTheta]
private lemma point_double : gridPoint 5120 = 2*dsTheta := by norm_num [gridPoint, dsTheta]
private lemma point_last : gridPoint 19200 = 1 := by norm_num [gridPoint]

private lemma point_le {i j : ℕ} (h : i ≤ j) : gridPoint i ≤ gridPoint j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private lemma point_pos {i : ℕ} (h : 0 < i) : 0 < gridPoint i :=
  div_pos (Nat.cast_pos.mpr h) (by norm_num)

private lemma point_previous {i : ℕ} (h : 1 ≤ i) :
    gridPoint (i-1) = gridPoint i - 1/19200 := by
  simp only [gridPoint, Nat.cast_sub h, Nat.cast_one]
  ring

private lemma point_delay {i : ℕ} (h : 2560 ≤ i) :
    gridPoint (i-2560) = gridPoint i - dsTheta := by
  simp only [gridPoint, Nat.cast_sub h, Nat.cast_ofNat, dsTheta]
  ring

private lemma mul_gridApprox (z : ℕ → ℕ) {i : ℕ} (hi : 0 < i) :
    gridPoint i * gridApprox z i = (z i : ℝ)/10^12 := by
  unfold gridApprox
  field_simp [(point_pos hi).ne']

private lemma nat_div_error (n d : ℕ) (hd : 0 < d) :
    |((n/d : ℕ) : ℝ) - (n : ℝ)/d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlo : ((n/d : ℕ) : ℝ) * (d : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hhi : (n : ℝ) < (((n/d : ℕ) : ℝ)+1) * (d : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [abs_le]
  constructor
  · linarith only [(div_lt_iff₀ hd').mpr hhi]
  · linarith only [(le_div_iff₀ hd').mpr hlo]

private lemma grid_round {z : ℕ → ℕ} (hz : dsGridOK z) {i : ℕ} (hi : 5121 ≤ i) (hi' : i ≤ 19200) :
    let j := i-2560
    |gridPoint i * gridApprox z i - (gridPoint (i-1) * gridApprox z (i-1) +
      (1/(2*19200)) * (gridApprox z (j-1) + gridApprox z j))| ≤ 1/10^12 := by
  dsimp only
  let j := i-2560
  let n := j*z (j-1) + (j-1)*z j
  let d := 2*j*(j-1)
  have hj : 1 < j := by dsimp [j]; omega
  have hd : 0 < d := mul_pos (mul_pos (by decide) (by omega)) (by omega)
  have hZ : z i = z (i-1) + n/d := hz.2 i (Finset.mem_Icc.mpr ⟨hi, hi'⟩)
  have hApprox : (1/(2*19200) : ℝ) * (gridApprox z (j-1) + gridApprox z j) =
      ((n : ℝ)/(d : ℝ))/10^12 := by
    have hj₀ : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < j)).ne'
    have hj₁ : ((j-1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < j-1)).ne'
    simp only [n, d, gridApprox, gridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hj₀, hj₁]
  change |gridPoint i * gridApprox z i - (gridPoint (i-1) * gridApprox z (i-1) +
      (1/(2*19200)) * (gridApprox z (j-1) + gridApprox z j))| ≤ 1/10^12
  rw [mul_gridApprox z (by omega : 0 < i), mul_gridApprox z (by omega : 0 < i-1),
    hApprox, hZ, Nat.cast_add,
    show ((z (i-1) : ℝ) + ((n/d : ℕ) : ℝ))/10^12 -
        ((z (i-1) : ℝ)/10^12 + ((n : ℝ)/(d : ℝ))/10^12) =
        (((n/d : ℕ) : ℝ) - (n : ℝ)/(d : ℝ))/10^12 by ring,
    abs_div, abs_of_nonneg (by norm_num : 0 ≤ (10 : ℝ)^12)]
  exact div_le_div_of_nonneg_right (nat_div_error n d hd) (by norm_num)

/-- The denominator in the Buchstab update makes the inherited errors a convex
combination: the previous grid weight plus the panel width is the new weight. -/
private lemma grid_approx_linear (h : ds_delay) {z : ℕ → ℕ} (hz : dsGridOK z) (i : ℕ) :
    2560 ≤ i → i ≤ 19200 → |dsF (gridPoint i) - gridApprox z i| ≤ (i : ℝ)/10^10 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hlo hhi
    let s := gridPoint i
    have hs₀ : 0 < s := point_pos (by omega)
    have hs₁ : s ≤ 1 := (point_le hhi).trans_eq point_last
    by_cases hi : i ≤ 5120
    · have hI : s ∈ Icc dsTheta (2*dsTheta) :=
        ⟨point_theta ▸ point_le hlo, point_double ▸ point_le hi⟩
      have hZ := hz.1 i (Finset.mem_Icc.mpr ⟨hlo, hi⟩)
      have heq : dsF s = gridApprox z i := by
        rw [density_initial h hI, gridApprox, hZ]
        norm_num
        change s⁻¹ = 1000000000000/(1000000000000*s)
        field_simp [hs₀.ne']
      rw [heq, sub_self, abs_zero]
      positivity
    let j := i-2560
    let p := gridPoint (j-1)
    let q := gridPoint j
    let s' := gridPoint (i-1)
    let w : ℝ := 1/(2*19200)
    let e : ℝ := ((i : ℝ)-1)/10^10
    let g (k : ℕ) := dsF (gridPoint k)
    let G := gridApprox z
    have hj : 2561 ≤ j := by dsimp [j]; omega
    have hs'₀ : 0 ≤ s' := (point_pos (show 0 < i-1 by omega)).le
    have hs'₂ : 2*dsTheta ≤ s' := by
      exact point_double ▸ point_le (show 5120 ≤ i-1 by omega)
    have hs'le : s' ≤ s := point_le (Nat.sub_le _ _)
    have htime : s' + 2*w = s := by
      dsimp only [s', s, w]
      rw [point_previous (by omega : 1 ≤ i)]
      ring
    have hwidth : q-p = 1/19200 := by
      dsimp only [p, q]
      rw [point_previous (by omega : 1 ≤ j)]
      ring
    have hpq : p < q := by linarith only [hwidth]
    have hpθ : dsTheta ≤ p := by
      exact point_theta ▸ point_le (show 2560 ≤ j-1 by omega)
    have hq₁ : q ≤ 1 := (point_le (show j ≤ 19200 by dsimp [j]; omega)).trans_eq point_last
    have hpanel : q ≤ 2*dsTheta ∨ 2*dsTheta ≤ p := by
      rw [← point_double]
      by_cases hj' : j ≤ 5120
      · exact Or.inl (point_le hj')
      · exact Or.inr (point_le (show 5120 ≤ j-1 by omega))
    have hstep := density_step h hs'₂ hs'le hs₁
    have hdelay : q = s-dsTheta := point_delay (by omega : 2560 ≤ i)
    have hdelay' : p = s'-dsTheta := by
      dsimp only [p, s', j]
      rw [show i-2560-1 = (i-1)-2560 by omega, point_delay (by omega : 2560 ≤ i-1)]
    rw [← hdelay, ← hdelay'] at hstep
    let I : ℝ := ∫ v in p..q, dsF v
    have htrap : |I - w*(g (j-1) + g j)| ≤ (3375/4 : ℝ)/12*(1/19200)^3 := by
      have ht := density_trapezoid h hpθ hpq hq₁ hpanel
      rw [hwidth] at ht
      have hw : (1/19200 : ℝ)/2 = w := by norm_num [w]
      rw [hw] at ht
      exact ht
    have hround : |s'*G (i-1) + w*(G (j-1) + G j) - s*G i| ≤ 1/10^12 := by
      rw [abs_sub_comm]
      exact grid_round hz (by omega) hhi
    have hprior (k : ℕ) (hk : 2560 ≤ k) (hk' : k < i) : |g k - G k| ≤ e := by
      refine (ih k hk' hk (hk'.le.trans hhi)).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
      have ht : (k : ℝ)+1 ≤ i := by exact_mod_cast hk'
      linarith only [ht]
    have herrPrev : |s'*(g (i-1) - G (i-1))| ≤ s'*e := by
      rw [abs_mul, abs_of_nonneg hs'₀]
      exact mul_le_mul_of_nonneg_left (hprior _ (by omega) (by omega)) hs'₀
    have herrDelay : |w*((g (j-1)-G (j-1)) + (g j-G j))| ≤ w*(e+e) := by
      have hw₀ : 0 ≤ w := by norm_num [w]
      rw [abs_mul, abs_of_nonneg hw₀]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        (hprior _ (by omega) (by dsimp [j]; omega)) (hprior _ (by omega) (by dsimp [j]; omega)))) hw₀
    have hbudget : (3375/4 : ℝ)/12*(1/19200)^3 + 1/10^12 ≤ s * (1/10^10) :=
      (by norm_num [dsTheta] : _ ≤ (2*dsTheta)*(1/10^10)).trans
        (mul_le_mul_of_nonneg_right (hs'₂.trans hs'le) (by norm_num))
    change |g i - G i| ≤ (i : ℝ)/10^10
    apply (mul_le_mul_iff_of_pos_left hs₀).mp
    calc
      s * |g i - G i| = |s*g i - s*G i| := by rw [← mul_sub, abs_mul, abs_of_pos hs₀]
      _ = |s'*(g (i-1)-G (i-1)) + (I-w*(g (j-1)+g j)) +
          w*((g (j-1)-G (j-1)) + (g j-G j)) +
          (s'*G (i-1) + w*(G (j-1)+G j) - s*G i)| := by
        change s*g i = s'*g (i-1) + I at hstep
        rw [hstep]
        congr 1
        ring
      _ ≤ s'*e + (3375/4/12*(1/19200)^3) + w*(e+e) + 1/10^12 := by
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add herrPrev htrap)) herrDelay)) hround)
      _ = s*e + (3375/4/12*(1/19200)^3 + 1/10^12) := by rw [← htime]; ring
      _ ≤ s*e + s*(1/10^10) := add_le_add le_rfl hbudget
      _ = _ := by dsimp only [e]; ring

lemma grid_approx_error (h : ds_delay) {z : ℕ → ℕ} (hz : dsGridOK z) {i : ℕ}
    (hlo : 2560 ≤ i) (hhi : i ≤ 19200) : |dsF (gridPoint i) - gridApprox z i| ≤ dsGridErr := by
  exact (grid_approx_linear h hz i hlo hhi).trans
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hhi) (by norm_num)).trans (by norm_num [dsGridErr]))

end

end Goldbach.DoubleSieveMeanCert

namespace Goldbach

/-- Grid error of the integer density array on the residual mesh (frozen interface). -/
theorem ds_grid_error_of : ds_grid_error := by
  intro h f hf i hi
  have hi' := Finset.mem_Icc.mp hi
  have hE := DoubleSieveMeanCert.grid_approx_error h hf hi'.1 hi'.2
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hEq : DoubleSieveMeanCert.gridApprox f i = 19200 * (f i : ℝ) / (10^12 * (i : ℝ)) := by
    simp only [DoubleSieveMeanCert.gridApprox, DoubleSieveMeanCert.gridPoint]
    field_simp
  rw [hEq] at hE
  exact hE

end Goldbach
