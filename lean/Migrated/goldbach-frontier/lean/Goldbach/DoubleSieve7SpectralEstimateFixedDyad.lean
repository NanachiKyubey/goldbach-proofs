import Goldbach.DoubleSieve7SpectralEstimateNonzero

namespace Goldbach.DS7

open Finset Function DS5Plan
open scoped ContDiff

noncomputable section

/-- Uniform scales and elementary bounds for one enlarged modulus dyad.
The common loss `Z` is used before the final choice of exponents. -/
structure SpectralDyadScales (X c K N : ℕ) (I : Finset ℕ) (H F Z ε : ℝ) : Prop where
  modulus : 1 ≤ H
  short : 1 ≤ F
  shortSq : F ^ 2 ≤ H
  loss : 1 ≤ Z
  primitive : 0 < c ∧ (c : ℝ) ≤ Z
  frequency : 0 < K ∧ (K : ℝ) ≤ Z * F
  residual : I ⊆ Icc 1 N
  residualMax : (N : ℝ) ≤ 2 * F
  residualMin : ∀ n ∈ I, F ≤ (n : ℝ)
  numeratorScale : (X : ℝ) / H ^ 2 ≤ 4 * Z
  divisorBound : ∀ n : ℕ, 0 < n → n ≤ max (max X N) (K * (2 * N)) → (n.divisors.card : ℝ) ≤ Z
  dyadCount : ∀ n₁ ∈ I, ∀ n₂ ∈ I, (((K * (n₁ + n₂)).log2 + 2 : ℕ) : ℝ) ≤ Z
  epsilonLoss : ∀ m : ℕ, m ≤ X → ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ J : ℝ, 0 ≤ J →
    J ≤ (K * (n₁ + n₂) : ℕ) → let R := c * n₁ * n₂
      ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε ≤ Z

private theorem norm_determinantWeight_le {K : ℕ} {Z : ℝ}
    {W : (ℤ × ℤ) → ℝ → ℂ} (hZ : 1 ≤ Z)
    (hW : ∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ∀ u ∈ Set.Icc (0 : ℝ) 4, ‖W p u‖ ≤ Z)
    {p : ℤ × ℤ} (hp : p ∈ shortNumerators K ×ˢ shortNumerators K) (u : ℝ) :
    ‖poissonModulusWeight u * W p u‖ ≤ 4 * Z := by
  by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · rw [norm_mul]
    exact mul_le_mul (norm_poissonModulusWeight_le u) (hW p hp u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (norm_nonneg _) (by norm_num)
  · have hz := notMem_support.mp (fun h => hu (poissonModulusWeight_support h))
    rw [hz, zero_mul, norm_zero]
    positivity

theorem intAbs_le_of_mem_shortNumerators {K : ℕ} {k : ℤ} (hk : k ∈ shortNumerators K) :
    k.natAbs ≤ K := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
  by_cases h : 0 ≤ k
  · exact_mod_cast (Int.natAbs_of_nonneg h).trans_le h₂
  · have h' := Int.natAbs_of_nonneg (by omega : 0 ≤ -k)
    rw [Int.natAbs_neg] at h'
    exact_mod_cast h'.trans_le (by omega : -k ≤ (K : ℤ))

private theorem ceil_modulus_le {H : ℝ} (hH : 1 ≤ H) :
    (⌈(5 / 2 : ℝ) * H⌉₊ : ℝ) ≤ 4 * H := by
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (5 / 2 : ℝ) * H)]

private theorem sum_lifted_determinant_norm_le {X c K N : ℕ} {I : Finset ℕ} {H F Z ε : ℝ}
    (hs : SpectralDyadScales X c K N I H F Z ε) (f : ℤ)
    (W : ℕ → ℕ → (ℤ × ℤ) → ℝ → ℂ)
    (hW : ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ∀ u ∈ Set.Icc (0 : ℝ) 4,
      ‖W n₁ n₂ p u‖ ≤ Z) (hf : f.natAbs ≤ X) :
    let M := ⌈(5 / 2 : ℝ) * H⌉₊
    let W' (n₁ n₂ : ℕ) (p : ℤ × ℤ) (h : ℕ) := poissonModulusWeight ((h : ℝ) / H) * W n₁ n₂ p ((h : ℝ) / H)
    ((∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f 0 (W' n₁ n₂)‖) ≤
      if f = 0 then 768 * H ^ 2 * F ^ 2 * Z ^ 3 else 192 * H * F ^ 2 * Z ^ 4) ∧
    (∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ (shortNumerators (K * (n₁ + n₂))).erase 0,
      ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ 0 d (W' n₁ n₂)‖) ≤
      576 * H ^ 2 * F ^ 2 * Z ^ 4 := by
  intro M W'
  have hZ := hs.loss
  have hH := hs.modulus
  have hF := hs.short
  have hM : (M : ℝ) ≤ 4 * H := ceil_modulus_le hH
  have hN := hs.residualMax
  have hn (n : ℕ) (hi : n ∈ I) : 1 ≤ n ∧ n ≤ N := mem_Icc.mp (hs.residual hi)
  have hdiv (n : ℕ) (hn₀ : 0 < n) (hnN : n ≤ N) : (n.divisors.card : ℝ) ≤ Z :=
    hs.divisorBound n hn₀ (hnN.trans ((le_max_right X N).trans (le_max_left _ _)))
  have hRatio (n : ℕ) (hi : n ∈ I) : (K : ℝ) / n ≤ Z :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hn n hi).1)).mpr
      (hs.frequency.2.trans (mul_le_mul_of_nonneg_left (hs.residualMin n hi) (by positivity)))
  have hb : ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
      ∀ h ∈ Icc 1 M, ‖W' n₁ n₂ p h‖ ≤ 4 * Z :=
    fun n₁ hn₁ n₂ hn₂ p hp h _ => norm_determinantWeight_le hZ (hW n₁ hn₁ n₂ hn₂) hp _
  have hstratum : (1 + 2 * Z * Z) ≤ 3 * Z ^ 2 := by
    nlinarith only [one_le_pow₀ hZ (n := 2)]
  have hK : 2 * (K : ℝ) + 1 ≤ 3 * Z * F := by
    linarith only [hs.frequency.2, one_le_mul_of_one_le_of_one_le hZ hF]
  constructor
  · refine (sum_norm_zeroDeterminant_le hs.residual (by positivity) (by positivity) (by positivity)
      hRatio (fun n hi => hdiv _ (hn n hi).1 (hn n hi).2) f W' hb).trans ?_
    by_cases hf₀ : f = 0
    · rw [if_pos hf₀, if_pos hf₀]
      calc
        _ ≤ (2 * F) ^ 2 * (3 * Z ^ 2) * (4 * Z) * (4 * H) ^ 2 := by gcongr
        _ = _ := by ring
    · rw [if_neg hf₀, if_neg hf₀]
      have ht := hs.divisorBound f.natAbs (Int.natAbs_pos.mpr hf₀) (hf.trans ((le_max_left X N).trans (le_max_left _ _)))
      calc
        _ ≤ (2 * F) ^ 2 * (3 * Z ^ 2) * (4 * Z) * (4 * H * Z) := by gcongr
        _ = _ := by ring
  · refine (sum_norm_zeroFrequency_nonzeroDeterminants_le hs.residual (by positivity) (by positivity)
      (fun n₁ n₂ => shortNumerators (K * (n₁ + n₂))) W' ?_ hb).trans ?_
    · intro n₁ hn₁ n₂ hn₂ d hd
      have hpos := Int.natAbs_pos.mpr (ne_of_mem_erase hd)
      have hnat := intAbs_le_of_mem_shortNumerators (mem_of_mem_erase hd)
      exact hs.divisorBound _ hpos
        (hnat.trans ((Nat.mul_le_mul_left K (by have := (hn n₁ hn₁).2; have := (hn n₂ hn₂).2; omega)).trans
          (le_max_right _ _)))
    · calc
        _ ≤ (2 * F) ^ 2 * (3 * Z * F) ^ 2 * (4 * Z) * (4 * H * Z) := by gcongr
        _ = 576 * H * F ^ 2 * F ^ 2 * Z ^ 4 := by ring
        _ ≤ _ := by
          have h := hs.shortSq
          calc
            _ ≤ 576 * H * F ^ 2 * H * Z ^ 4 := by gcongr
            _ = _ := by ring

private theorem divisor_frequency_le {g : ℕ} (hg : 0 < g) {f : ℤ} (hf : (g : ℤ) ∣ f) :
    (f / (g : ℤ)).natAbs ≤ f.natAbs ∧ ((f / (g : ℤ)) = 0 ↔ f = 0) := by
  obtain ⟨k, rfl⟩ := hf
  rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hg.ne'), Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.le_mul_of_pos_left _ hg, by simp [hg.ne']⟩

/-- The opened square at a single Fourier frequency, after all residual
pairs and determinant dyads. Zero frequency has the elementary budget.
Nonzero frequency has the Ramanujan and spectral savings. -/
theorem published_liftedPoissonKernel_bound (hP : PublishedKloostermanBoundWith (1 / 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g c K N : ℕ) (I : Finset ℕ) (H F Z : ℝ)
      (b : ℕ → ℤ → ℝ → ℂ),
      0 < g → SpectralDyadScales X c K N I H F Z ε →
      (∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
        ContDiff ℝ ∞ (fun u => b n₁ p.1 u * (starRingEnd ℂ) (b n₂ p.2 u)) ∧
        ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
          ‖iteratedFDeriv ℝ j (fun v => b n₁ p.1 v * (starRingEnd ℂ) (b n₂ p.2 v)) u‖ ≤ Z) →
      ∀ f : ℤ, f.natAbs ≤ X →
      let M := ⌈(5 / 2 : ℝ) * H⌉₊
      ‖liftedPoissonKernel M g c K H f I b (fun h => poissonModulusWeight ((h : ℝ) / H))‖ ≤
        C * g * (H ^ 2 * F ^ 2) * Z ^ 10 *
          (if f = 0 then 1 else H⁻¹ + (H / F ^ 2) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C₀, hC₀, hSpec⟩ := published_nonzero_residual_bound hP ε hε
  refine ⟨1344 + 16 * C₀, by positivity, ?_⟩
  intro X g c K N I H F Z b hg hs hW f hf M
  let f₀ := f / (g : ℤ)
  let W (n₁ n₂ : ℕ) (p : ℤ × ℤ) (u : ℝ) := b n₁ p.1 u * (starRingEnd ℂ) (b n₂ p.2 u)
  let W' (n₁ n₂ : ℕ) (p : ℤ × ℤ) (h : ℕ) := poissonModulusWeight ((h : ℝ) / H) * W n₁ n₂ p ((h : ℝ) / H)
  let P := H / F ^ 2
  have hZ := hs.loss
  have hH := hs.modulus
  have hF := hs.short
  have hz := (zero_le_one.trans hZ)
  have hp₀ : 0 ≤ P := by dsimp [P]; positivity
  have hZ₃ : Z ^ 3 ≤ Z ^ 10 := pow_le_pow_right₀ hZ (by decide)
  have hZ₄ : Z ^ 4 ≤ Z ^ 10 := pow_le_pow_right₀ hZ (by decide)
  rw [liftedPoissonKernel_eq_modulusSums hg]
  by_cases hdvd : (g : ℤ) ∣ f
  · rw [if_pos hdvd, norm_mul, Complex.norm_natCast]
    obtain ⟨hm, hm₀⟩ := divisor_frequency_le hg hdvd
    have hf₁ : f₀.natAbs ≤ X := hm.trans hf
    obtain ⟨hzeroDet, hzeroFreq⟩ := sum_lifted_determinant_norm_le hs f₀ W
      (fun n₁ hn₁ n₂ hn₂ p hp u hu => by
        simpa only [norm_iteratedFDeriv_zero] using (hW n₁ hn₁ n₂ hn₂ p hp).2 0 (by omega) u hu) hf₁
    let D (n₁ n₂ : ℕ) := shortNumerators (K * (n₁ + n₂))
    let S (n₁ n₂ : ℕ) (d : ℤ) := determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f₀ d (W' n₁ n₂)
    have hsums : ‖∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ D n₁ n₂, S n₁ n₂ d‖ ≤
        (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖S n₁ n₂ 0‖) +
          (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ d ∈ (D n₁ n₂).erase 0, S n₁ n₂ d‖) := by
      refine (norm_sum_le_of_le _ (fun n₁ _ => norm_sum_le _ _)).trans ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun n₁ _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun n₂ _ => ?_
      have hzero : (0 : ℤ) ∈ D n₁ n₂ := by simp [D, shortNumerators]; positivity
      rw [← sum_erase_add (D n₁ n₂) (S n₁ n₂) hzero]
      exact (norm_add_le _ _).trans_eq (add_comm _ _)
    have hB : 0 ≤ (H ^ 2 * F ^ 2) := by positivity
    have hnorm : ‖∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ D n₁ n₂, S n₁ n₂ d‖ ≤
        (1344 + 16 * C₀) * (H ^ 2 * F ^ 2) * Z ^ 10 *
          (if f = 0 then 1 else H⁻¹ + P ^ (-(1 / 2) : ℝ)) := by
      by_cases hzero : f = 0
      · have he : f₀ = 0 := hm₀.mpr hzero
        rw [if_pos hzero]
        have h₁ : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖S n₁ n₂ 0‖) ≤ 768 * H ^ 2 * F ^ 2 * Z ^ 3 := by
          rw [he, if_pos rfl] at hzeroDet
          simpa only [S, he] using hzeroDet
        have h₂ : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ d ∈ (D n₁ n₂).erase 0, S n₁ n₂ d‖) ≤ 576 * H ^ 2 * F ^ 2 * Z ^ 4 := by
          refine (sum_le_sum (fun n₁ _ => sum_le_sum fun n₂ _ => norm_sum_le _ _)).trans ?_
          simpa only [S, he, D] using hzeroFreq
        calc
          _ ≤ _ := hsums
          _ ≤ 768 * H ^ 2 * F ^ 2 * Z ^ 3 + 576 * H ^ 2 * F ^ 2 * Z ^ 4 := add_le_add h₁ h₂
          _ ≤ 768 * H ^ 2 * F ^ 2 * Z ^ 10 + 576 * H ^ 2 * F ^ 2 * Z ^ 10 := by gcongr
          _ ≤ _ := by
            rw [mul_one]
            nlinarith only [mul_nonneg hC₀.le (mul_nonneg hB (pow_nonneg hz 10))]
      · have hne : f₀ ≠ 0 := fun h => hzero (hm₀.mp h)
        rw [if_neg hzero]
        have h₁ : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖S n₁ n₂ 0‖) ≤ 192 * H * F ^ 2 * Z ^ 4 := by
          simpa only [S, if_neg hne] using hzeroDet
        have hτ := hs.divisorBound f₀.natAbs (Int.natAbs_pos.mpr hne)
          (hf₁.trans ((le_max_left X N).trans (le_max_left _ _)))
        have h₀ := hSpec c K N I f₀ H F Z (4 * Z) Z Z Z Z W hs.primitive.1 hs.frequency.1
          hne hH hF hs.shortSq hZ hs.frequency.2 le_rfl hz hz hz hz hs.residualMax hs.residual
          (fun n hn => ⟨hs.residualMin n hn, hs.divisorBound n (mem_Icc.mp (hs.residual hn)).1
            ((mem_Icc.mp (hs.residual hn)).2.trans ((le_max_right X N).trans (le_max_left _ _)))⟩)
          hs.dyadCount (hs.epsilonLoss _ hf₁)
          ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hf₁) (sq_nonneg _)).trans hs.numeratorScale) hW
        have hZs : Real.sqrt Z ≤ Z := Real.sqrt_le_iff.mpr ⟨hz, le_self_pow₀ hZ (by decide : (2 : ℕ) ≠ 0)⟩
        have hcs : (c : ℝ) ^ (3 / 4 : ℝ) ≤ Z :=
          ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hs.primitive.1) (by norm_num)).trans_eq
            (Real.rpow_one _)).trans hs.primitive.2
        have h₂ : (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ d ∈ (D n₁ n₂).erase 0, S n₁ n₂ d‖) ≤
            (16 * C₀) * (H ^ 2 * F ^ 2) * Z ^ 10 * P ^ (-(1 / 2) : ℝ) :=
          h₀.trans (calc
            _ ≤ C₀ * (Z * Z * (4 * Z) ^ 2 * Z * Z ^ 2) *
                (H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ)) * Z * Z * Z := by gcongr
            _ = _ := by ring)
        have hH₀ : 0 < H := by linarith
        have hz₀ : 0 ≤ H⁻¹ + P ^ (-(1 / 2) : ℝ) := by positivity
        calc
          _ ≤ _ := hsums
          _ ≤ 192 * H * F ^ 2 * Z ^ 4 + (16 * C₀) * (H ^ 2 * F ^ 2) * Z ^ 10 * P ^ (-(1 / 2) : ℝ) :=
            add_le_add h₁ h₂
          _ ≤ 192 * H * F ^ 2 * Z ^ 10 + (16 * C₀) * (H ^ 2 * F ^ 2) * Z ^ 10 * P ^ (-(1 / 2) : ℝ) := by gcongr
          _ = (H ^ 2 * F ^ 2) * Z ^ 10 * (192 * H⁻¹ + (16 * C₀) * P ^ (-(1 / 2) : ℝ)) := by field_simp
          _ ≤ _ := by
            rw [mul_assoc (1344 + 16 * C₀), mul_comm (1344 + 16 * C₀), mul_assoc (H ^ 2 * F ^ 2 * Z ^ 10)]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc
      _ ≤ (g : ℝ) * ((1344 + 16 * C₀) * (H ^ 2 * F ^ 2) * Z ^ 10 *
          (if f = 0 then 1 else H⁻¹ + P ^ (-(1 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [if_neg hdvd, norm_zero]
    split <;> positivity

end

end Goldbach.DS7
