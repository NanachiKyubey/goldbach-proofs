import Goldbach.PowerSavingDefs

/-! The Fejér detector and Parseval on the signed frequencies of the grid. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

private def detectorFourier (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) : ℂ :=
  ∑ k ∈ Θ, e ((h : ℝ) * gridPoint modulus k)

private lemma re_e (y : ℝ) : (e y).re = Real.cos (2 * Real.pi * y) := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * y)

private lemma detector_kernel_lower (K : ℕ) (hK : 0 < K) (y : ℝ)
    (hy : torusDist y ≤ detectorWidth K) : (K : ℝ) / 4 ≤ fejerKernel K y := by
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  let z : ℝ := y - round y
  change |z| ≤ 1 / (8 * (K : ℝ)) at hy
  have hterms (j : ℕ) (hj : j ∈ range K) : 1 / 2 ≤ (e ((j : ℝ) * y)).re := by
    have hshift : (j : ℝ) * y = (j : ℝ) * z + (((j : ℤ) * round y : ℤ) : ℝ) := by
      dsimp [z]
      push_cast
      ring
    have hjK : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    have hjz : (j : ℝ) * |z| ≤ 1 / 8 := calc
      _ ≤ (K : ℝ) * |z| := mul_le_mul_of_nonneg_right hjK (abs_nonneg _)
      _ ≤ (K : ℝ) * (1 / (8 * (K : ℝ))) := mul_le_mul_of_nonneg_left hy hKr.le
      _ = _ := by field_simp
    have hangle : |2 * Real.pi * ((j : ℝ) * z)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg j)]
      linarith only [Real.pi_pos, mul_le_mul_of_nonneg_left hjz (by positivity : 0 ≤ 2 * Real.pi)]
    rw [hshift, Exc.e_add_int, re_e, ← Real.cos_abs, ← Real.cos_pi_div_three]
    have hthird : Real.pi / 3 ≤ Real.pi := by linarith only [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hangle.trans hthird⟩
      ⟨by positivity, hthird⟩ hangle
  have hreal : (K : ℝ) / 2 ≤ (∑ j ∈ range K, e ((j : ℝ) * y)).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _ ∈ range K, (1 / 2 : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum hterms
  rw [fejerKernel_eq_norm_sq_div K hK]
  calc
    _ = ((K : ℝ) / 2) ^ 2 / (K : ℝ) := by
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hreal.trans (Complex.re_le_norm _)) 2) hKr.le

private lemma detector_parseval (modulus : ℕ) (hmod : 0 < modulus)
    (Θ : Finset ℕ) (hΘ : Θ ⊆ grid modulus) :
    ∑ u ∈ range modulus, ‖detectorFourier modulus Θ u‖ ^ 2 = (modulus : ℝ) * Θ.card := by
  have h := Fourier.parseval_gen modulus hmod Θ (fun _ => (1 : ℂ)) (fun k => (k : ℤ)) (by
    intro i hi j hj hdvd
    have hi' := mem_range.mp (hΘ hi)
    have hj' := mem_range.mp (hΘ hj)
    have hlt : |(i : ℤ) - (j : ℤ)| < (modulus : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have heq := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    omega)
  simpa only [detectorFourier, gridPoint, Int.cast_natCast, one_mul, norm_one, one_pow,
    sum_const, nsmul_eq_mul, mul_one, mul_div_assoc, mul_comm] using h

private lemma detector_fourier_congr {modulus : ℕ} (hmod : 0 < modulus)
    (Θ : Finset ℕ) {u v : ℤ} (h : (modulus : ℤ) ∣ u - v) :
    detectorFourier modulus Θ u = detectorFourier modulus Θ v := by
  obtain ⟨q, hq⟩ := h
  have hu : u = v + (modulus : ℤ) * q := by omega
  have hm : (modulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmod.ne'
  refine sum_congr rfl fun k _ => ?_
  have hshift : (u : ℝ) * gridPoint modulus k =
      (v : ℝ) * gridPoint modulus k + ((q * (k : ℤ) : ℤ) : ℝ) := by
    simp only [gridPoint, hu, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [hshift, Exc.e_add_int]

private lemma detector_signed_energy {modulus : ℕ} (hmod : 0 < modulus)
    (Θ : Finset ℕ) (hΘ : Θ ⊆ grid modulus) (U : Finset ℤ) (bound : ℤ)
    (hsize : 2 * bound < (modulus : ℤ)) (hU : ∀ u ∈ U, |u| ≤ bound) :
    ∑ u ∈ U, ‖detectorFourier modulus Θ u‖ ^ 2 ≤ (modulus : ℝ) * Θ.card := by
  let residue (u : ℤ) := (u % (modulus : ℤ)).toNat
  have hmodz : 0 < (modulus : ℤ) := by exact_mod_cast hmod
  have hres (u : ℤ) : (residue u : ℤ) = u % (modulus : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmodz.ne')
  have hrange : U.image residue ⊆ range modulus := by
    intro j hj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hj
    have hlt := Int.emod_lt_of_pos u hmodz
    rw [← hres] at hlt
    exact mem_range.mpr (by exact_mod_cast hlt)
  have hinj : Set.InjOn residue U := by
    intro u hu v hv heq
    have hmodEq : v ≡ u [ZMOD (modulus : ℤ)] := by
      change v % (modulus : ℤ) = u % (modulus : ℤ)
      rw [← hres, ← hres, heq]
    have hu' := abs_le.mp (hU u hu)
    have hv' := abs_le.mp (hU v hv)
    have hlt : |u - v| < (modulus : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hmodEq) hlt)
  have hfrequency (u : ℤ) :
      detectorFourier modulus Θ u = detectorFourier modulus Θ (residue u) := by
    apply detector_fourier_congr hmod Θ
    refine Int.modEq_iff_dvd.mp ?_
    change (residue u : ℤ) % (modulus : ℤ) = u % (modulus : ℤ)
    rw [hres, Int.emod_emod]
  calc
    _ = ∑ j ∈ U.image residue, ‖detectorFourier modulus Θ j‖ ^ 2 := by
      rw [sum_image hinj]
      exact sum_congr rfl fun u _ => by rw [hfrequency]
    _ ≤ ∑ j ∈ range modulus, ‖detectorFourier modulus Θ j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hrange (fun _ _ _ => sq_nonneg _)
    _ = _ := detector_parseval modulus hmod Θ hΘ

/-- Bound all signed periods with the required fraction of exact-grid witnesses. -/
theorem ps_pi_grid_of : ps_pi_grid := by
  intro modulus X Θ fraction hf hf₁ hΘ hΘne hsize
  let K := detectorLength fraction
  let R : ℝ := Θ.card
  let periods := periodSet modulus X Θ fraction
  let modes := Icc (-(K : ℤ)) (K : ℤ)
  let modes' := modes.erase 0
  let Z := detectorFourier modulus Θ
  have hR : 0 < R := Nat.cast_pos.mpr hΘne.card_pos
  have hmod : 0 < modulus := (Nat.zero_le _).trans_lt hsize
  have hceil : 8 / fraction ≤ (K : ℝ) := Nat.le_ceil _
  have hKf : 8 ≤ (K : ℝ) * fraction := (div_le_iff₀ hf).mp hceil
  have hK₈ : 8 ≤ (K : ℝ) := hKf.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hf₁)
  have hK : 0 < K := Nat.cast_pos.mp (by linarith only [hK₈] : 0 < (K : ℝ))
  have hzero : (0 : ℤ) ∈ modes := mem_Icc.mpr ⟨by omega, by omega⟩
  have hmodeCard : modes'.card = 2 * K := by
    dsimp [modes', modes]
    rw [card_erase_of_mem hzero, Int.card_Icc]
    omega
  have hrow (h : ℤ) (hh : h ∈ periods) :
      R ^ 2 ≤ (modes'.card : ℝ) * ∑ l ∈ modes', ‖Z (l * h)‖ ^ 2 := by
    let witnesses := Θ.filter fun k => torusDist ((h : ℝ) * gridPoint modulus k) ≤ detectorWidth K
    have hw : fraction * R ≤ (witnesses.card : ℝ) := (mem_filter.mp hh).2
    have hlower : 2 * R ≤ ∑ k ∈ Θ, fejerKernel K ((h : ℝ) * gridPoint modulus k) := calc
      _ ≤ ((K : ℝ) / 4) * (fraction * R) := by
        have h := mul_le_mul_of_nonneg_right hKf hR.le
        linarith only [h]
      _ ≤ ((K : ℝ) / 4) * (witnesses.card : ℝ) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = ∑ _ ∈ witnesses, (K : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ witnesses, fejerKernel K ((h : ℝ) * gridPoint modulus k) :=
        sum_le_sum fun k hk => detector_kernel_lower K hK _ (mem_filter.mp hk).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fejerKernel_nonneg _ _)
    have hexpand : (∑ k ∈ Θ, fejerKernel K ((h : ℝ) * gridPoint modulus k)) =
        ∑ l ∈ modes, fejerW K l * (Z (l * h)).re := by
      simp only [fejerKernel]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp only [Z, detectorFourier, Complex.re_sum, mul_sum, Int.cast_mul, mul_assoc]
    have hzeroTerm : fejerW K 0 * (Z (0 * h)).re = R := by
      simp [fejerW, Z, detectorFourier, R, e]
    rw [hexpand, ← add_sum_erase _ _ hzero, hzeroTerm] at hlower
    have hsum : R ≤ ∑ l ∈ modes', ‖Z (l * h)‖ := calc
      _ ≤ ∑ l ∈ modes', fejerW K l * (Z (l * h)).re := by linarith only [hlower]
      _ ≤ _ := sum_le_sum fun l _ => calc
        _ ≤ fejerW K l * ‖Z (l * h)‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (le_max_left _ _)
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _)
          (max_le zero_le_one (sub_le_self _ (by positivity)))
    calc
      _ ≤ (∑ l ∈ modes', ‖Z (l * h)‖) ^ 2 := pow_le_pow_left₀ hR.le hsum 2
      _ ≤ _ := by
        simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
          sum_mul_sq_le_sq_mul_sq modes' (fun _ => (1 : ℝ)) (fun l => ‖Z (l * h)‖)
  have henergy (l : ℤ) (hl : l ∈ modes') :
      ∑ h ∈ periods, ‖Z (l * h)‖ ^ 2 ≤ (modulus : ℝ) * R := by
    obtain ⟨hl0, hlm⟩ := mem_erase.mp hl
    have hlK : |l| ≤ (K : ℤ) := abs_le.mpr (mem_Icc.mp hlm)
    let U := periods.image (fun h => l * h)
    have hU (u : ℤ) (hu : u ∈ U) : |u| ≤ (K : ℤ) * X := by
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hu
      have hX : |h| ≤ (X : ℤ) := abs_le.mpr (mem_Icc.mp (mem_filter.mp hh).1)
      rw [abs_mul]
      exact mul_le_mul hlK hX (abs_nonneg _) (Int.natCast_nonneg _)
    have hsize' : 2 * ((K : ℤ) * X) < (modulus : ℤ) := by
      exact_mod_cast (show 2 * (K * X) < modulus by simpa only [← mul_assoc] using hsize)
    have he := detector_signed_energy hmod Θ hΘ U ((K : ℤ) * X) hsize' hU
    rw [show U = periods.image (fun h => l * h) from rfl,
      sum_image (fun _ _ _ _ heq => mul_left_cancel₀ hl0 heq)] at he
    exact he
  have hcard : (periods.card : ℝ) * R ^ 2 ≤ (modes'.card : ℝ) ^ 2 * ((modulus : ℝ) * R) := calc
    _ = ∑ _ ∈ periods, R ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ periods, (modes'.card : ℝ) * (∑ l ∈ modes', ‖Z (l * h)‖ ^ 2) := sum_le_sum hrow
    _ = (modes'.card : ℝ) * ∑ l ∈ modes', ∑ h ∈ periods, ‖Z (l * h)‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (modes'.card : ℝ) * ∑ _ ∈ modes', (modulus : ℝ) * R :=
      mul_le_mul_of_nonneg_left (sum_le_sum henergy) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hscale : (modes'.card : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
    rw [hmodeCard, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 4 * (K : ℝ) ^ 2 := by ring
      _ ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hK₈]) (sq_nonneg _)
      _ = _ := by ring
  change (periods.card : ℝ) ≤ (K : ℝ) ^ 3 * modulus / R
  apply (le_div_iff₀ hR).mpr
  apply le_of_mul_le_mul_right _ hR
  calc
    _ = (periods.card : ℝ) * R ^ 2 := by ring
    _ ≤ (K : ℝ) ^ 3 * ((modulus : ℝ) * R) :=
      hcard.trans (mul_le_mul_of_nonneg_right hscale (by positivity))
    _ = _ := by ring

end
end Goldbach
