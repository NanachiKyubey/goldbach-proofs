import Goldbach.DoubleSieve7SpectralEstimateFixedDyad
import Goldbach.DoubleSieve7PoissonDyadDeriv

namespace Goldbach.DS7

open Finset Function DS5Plan DoubleSieve5TypeI2Shell
open scoped ContDiff

noncomputable section

theorem log2_count_le {X n : ℕ} (hX : 3 ≤ X) (hn : (n : ℝ) ≤ x X ^ (4 : ℕ)) :
    ((n.log2 + 2 : ℕ) : ℝ) ≤ 10 * L X := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := SieveRangePieces.one_le_L hX
  by_cases h : n = 0
  · subst n
    simp only [Nat.log2_zero, zero_add, Nat.cast_ofNat]
    linarith
  · have h₂ : (2 : ℝ) ^ n.log2 ≤ (n : ℝ) := by exact_mod_cast Nat.log2_self_le h
    have hlog := Real.log_le_log (by positivity) (h₂.trans hn)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl : Real.log (x X) ≤ L X := by
      unfold L
      linarith only [Real.log_le_log hx (show x X ≤ 2 * x X by linarith)]
    push_cast
    nlinarith only [hlog, hl, hL, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) n.log2)]

/-- The polynomial ranges of the short and determinant variables and the
logarithmic count of determinant dyads. -/
theorem spectralDyadScales_of_ranges {X c K N : ℕ} {I : Finset ℕ} {H F Z ε : ℝ}
    (hX : 4 ≤ X) (hε : 0 ≤ ε) (hH : 1 ≤ H) (hHX : H ≤ Real.sqrt (x X)) (hF : 1 ≤ F)
    (hFH : F ^ 2 ≤ H) (hZ : 1 ≤ Z) (hZX : Z ≤ x X)
    (hc : 0 < c) (hcZ : (c : ℝ) ≤ Z) (hK : 0 < K) (hKF : (K : ℝ) ≤ Z * F)
    (hI : I ⊆ Icc 1 N) (hN : (N : ℝ) ≤ 2 * F) (hn : ∀ n ∈ I, F ≤ (n : ℝ))
    (hmU : (X : ℝ) / H ^ 2 ≤ 4 * Z) (hlog : 10 * L X ≤ Z) (hPower : x X ^ (10 * ε) ≤ Z)
    (hdiv : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x X ^ (4 : ℕ) → (n.divisors.card : ℝ) ≤ Z) :
    SpectralDyadScales X c K N I H F Z ε := by
  have hx₄ : 4 ≤ x X := Nat.cast_le.mpr hX
  have hx : 1 ≤ x X := by linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hroot : Real.sqrt (x X) ≤ x X := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  have hF₂X := hFH.trans (hHX.trans hroot)
  have hFmax : F ≤ x X / 2 := by
    have h₁ : x X ≤ (x X / 2) ^ 2 := by nlinarith only [mul_nonneg hx₀.le (sub_nonneg.mpr hx₄)]
    have h₂ : F ≤ Real.sqrt (x X) := (Real.le_sqrt (by positivity) hx₀.le).mpr hF₂X
    exact h₂.trans (Real.sqrt_le_iff.mpr ⟨by positivity, h₁⟩)
  have hFX : F ≤ x X := by linarith
  have hNX : (N : ℝ) ≤ x X := by linarith
  have hKX : (K : ℝ) ≤ x X ^ 2 := hKF.trans (by rw [pow_two]; gcongr)
  have hDX : ((K * (2 * N) : ℕ) : ℝ) ≤ x X ^ 4 := by
    push_cast
    calc
      _ ≤ x X ^ 2 * (2 * x X) := by gcongr
      _ ≤ x X ^ 2 * (x X * x X) := by gcongr; linarith
      _ = _ := by ring
  have hxpow : x X ≤ x X ^ (4 : ℕ) := le_self_pow₀ hx (by decide)
  refine ⟨hH, hF, hFH, hZ, ⟨hc, hcZ⟩, ⟨hK, hKF⟩, hI, hN, hn, hmU,
    fun n hn₀ hmax => hdiv n hn₀ ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hmax).trans (by
      simp only [Nat.cast_max, max_le_iff]
      exact ⟨⟨hxpow, hNX.trans hxpow⟩, hDX⟩)
  · intro n₁ hn₁ n₂ hn₂
    have hN₀ := (mem_Icc.mp (hI hn₁)).2
    have hN₁ := (mem_Icc.mp (hI hn₂)).2
    have h := Nat.mul_le_mul_left K (show n₁ + n₂ ≤ 2 * N by omega)
    exact (log2_count_le (by omega) ((Nat.cast_le.mpr h).trans hDX)).trans hlog
  · intro m hm n₁ hn₁ n₂ hn₂ J hJ hJmax R
    have hn₁N : n₁ ≤ N := (mem_Icc.mp (hI hn₁)).2
    have hn₂N : n₂ ≤ N := (mem_Icc.mp (hI hn₂)).2
    have hn₁X : (n₁ : ℝ) ≤ x X := (Nat.cast_le.mpr hn₁N).trans hNX
    have hn₂X : (n₂ : ℝ) ≤ x X := (Nat.cast_le.mpr hn₂N).trans hNX
    have hcX := hcZ.trans hZX
    have hR : (R : ℝ) ≤ x X ^ 3 := by dsimp [R]; push_cast; rw [pow_succ, pow_two]; gcongr
    have hC : H * Real.sqrt (R : ℝ) ≤ x X ^ 2 := calc
      _ ≤ Real.sqrt (x X) * Real.sqrt (x X ^ 3) := by gcongr
      _ = Real.sqrt ((x X ^ 2) ^ 2) := by
        rw [← Real.sqrt_mul hx₀.le, show x X * x X ^ 3 = (x X ^ 2) ^ 2 by ring]
      _ = _ := Real.sqrt_sq (by positivity)
    have hJX : J ≤ x X ^ 4 := hJmax.trans
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left K (show n₁ + n₂ ≤ 2 * N by omega))).trans hDX)
    have hmX : (m : ℝ) ≤ x X := Nat.cast_le.mpr hm
    calc
      _ ≤ (x X ^ 3 * x X * x X ^ 4 * x X ^ 2) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by gcongr) hε
      _ = x X ^ (10 * ε) := by
        rw [show x X ^ 3 * x X * x X ^ 4 * x X ^ 2 = x X ^ (10 : ℕ) by ring,
          ← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
        norm_num
      _ ≤ _ := hPower

/-- A uniform constant for the eleven Poisson coefficient derivatives used
on the determinant dyads. -/
theorem commonPoissonCoeff_derivatives_upto_ten :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (r A B H U V D : ℝ) (c : ℕ → ℂ)
      (W : ℕ → ℝ → ℝ → ℂ) (I : Finset ℕ) (K : ℕ),
      1 ≤ x X → 0 ≤ r → 0 < A → 0 < B → 0 < H → 0 ≤ U → 0 ≤ V → 0 ≤ D →
      (∀ n, Continuous (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n u v, ‖W n u v‖ ≤ U) → (∀ n ∈ I, ‖c n‖ ≤ V) →
      (∀ k ∈ shortNumerators K, (k.natAbs.divisors.card : ℝ) ≤ D) →
      let b := commonPoissonCoeff (commonRectangle X r A B H) A B H c W
      (∀ n ∈ I, ∀ k ∈ shortNumerators K, ContDiff ℝ ∞ (b n k) ∧
        ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
          ‖iteratedFDeriv ℝ j (b n k) u‖ ≤ (C * U * V * D) * (x X ^ (12 * r)) ^ j) := by
  obtain ⟨M, hM, hb⟩ := commonPoissonCoeff_derivative_bound
  let C := 2 * (1 + ∑ j ∈ range 11, M j)
  have hC : 0 < C := by dsimp [C]; positivity [sum_nonneg (fun j _ => hM j) (s := range 11)]
  refine ⟨C, hC, ?_⟩
  intro X r A B H U V D c W I K hX hr hA hB hH hU hV hD hW hS hWU hCV hδ b n hn k hk
  obtain ⟨hcont, hder⟩ := hb X r A B H U c W hX hr hA hB hH hU hW hS hWU n k
  refine ⟨hcont, fun j hj u hu => (hder j u hu).trans ?_⟩
  have hM' : M j ≤ C / 2 := by
    dsimp [C]
    linarith only [single_le_sum (fun j _ => hM j) (mem_range.mpr (by omega : j < 11))]
  calc
    _ ≤ (2 * D) * (C / 2) * U * V * (x X ^ (12 * r)) ^ j := by
      have := hM j
      have := hδ k hk
      have := hCV n hn
      gcongr
    _ = _ := by ring

end

end Goldbach.DS7
