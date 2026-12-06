import Goldbach.DoubleSieve5PoissonAuxDecay

/-! The numerical truncation used in the retained shell of Theorem 1B. -/

namespace Goldbach.DoubleSieve5Poisson

open Finset Set Function

open scoped ContDiff

noncomputable section

/-- With the shell derivative budget through order N+4, the scaled cutoff X^(12r)
leaves an error of order X⁻⁵⁰ after the Poisson prefactor. -/
theorem ft2_shell_truncation (r : ℝ) (hr : 0 < r) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (X a b prefactor L : ℝ) (W : ℝ → ℝ → ℂ), 1 ≤ X → X⁻¹ ≤ a → X⁻¹ ≤ b →
        0 ≤ prefactor → prefactor ≤ X ^ 2 → 0 ≤ L → L ≤ 2 * X →
        ContDiff ℝ ∞ (uncurry W) →
        (∀ p : ℝ × ℝ, p ∉ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 → W p.1 p.2 = 0) →
        (∀ i ≤ N + 4, ∀ p, ‖iteratedFDeriv ℝ i (uncurry W) p‖ ≤ M i * X ^ (11 * r * i) * L ^ 2) →
        ∀ (S : Finset (ℤ × ℤ)), (∀ p ∉ S, X ^ (12 * r) ≤ max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b)) →
        ∀ (phase : ℤ × ℤ → ℂ), (∀ p, ‖phase p‖ ≤ 1) →
        let f : ℤ × ℤ → ℂ := fun p => DS5Plan.ft2 W (p.1 * a) (p.2 * b) * phase p
        ‖(prefactor : ℂ) * ((∑' p, f p) - ∑ p ∈ S, f p)‖ ≤ C * X ^ (-50 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((58 + 44 * r) / r)
  have hN' : 58 + 44 * r ≤ r * (N : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hr).mp hN.le
  let Q := (∑' j : ℤ, ((1 + |(j : ℝ)|) ^ 2)⁻¹) ^ 2
  let D := 576 * (2 : ℝ) ^ (N + 4) * (∑ i ∈ range (N + 5), M i)
  have hD : 0 ≤ D := by dsimp [D]; exact mul_nonneg (by positivity) (sum_nonneg (fun i _ => hM i))
  have hQ : 0 ≤ Q := sq_nonneg _
  refine ⟨N, 1 + 4 * D * Q, by positivity, fun X a b P L W hX ha hb hP hP' hL hL' hw hc hbudget S hs phase hp => ?_⟩
  have hXp := zero_lt_one.trans_le hX
  let B (i : ℕ) := M i * X ^ (11 * r * i) * L ^ 2
  have hA := (inv_pos.mpr hXp).trans_le ha
  have hB := (inv_pos.mpr hXp).trans_le hb
  have hT : 1 ≤ X ^ (12 * r) := Real.one_le_rpow hX (by positivity)
  have ht := ft2_rectangular_truncation hw hc B N hbudget a b (X ^ (12 * r)) hA hB hT S hs phase hp
  let f : ℤ × ℤ → ℂ := fun p => DS5Plan.ft2 W (p.1 * a) (p.2 * b) * phase p
  let U := X ^ (11 * r * (N + 4 : ℕ))
  have hSum : (∑ i ∈ range (N + 5), B i) ≤ (∑ i ∈ range (N + 5), M i) * U * (2 * X) ^ 2 := by
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ N + 4 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hv : X ^ (11 * r * i) ≤ U := Real.rpow_le_rpow_of_exponent_le hX
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi') (by positivity))
    change M i * X ^ (11 * r * i) * L ^ 2 ≤ M i * U * (2 * X) ^ 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (hM i)) (pow_le_pow_left₀ hL hL' _)
      (sq_nonneg _) (mul_nonneg (hM i) (Real.rpow_nonneg hXp.le _))
  have hSum₀ : 0 ≤ ∑ i ∈ range (N + 5), B i := by
    refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hM i) (Real.rpow_nonneg hXp.le _)) (sq_nonneg L)
  have hinv : X⁻¹ ≤ 1 := (inv_le_one₀ hXp).mpr hX
  have hmina : X⁻¹ ≤ min 1 a := le_min hinv ha
  have hminb : X⁻¹ ≤ min 1 b := le_min hinv hb
  have hDenom : (X ^ (12 * r)) ^ N * (X⁻¹) ^ 2 * (X⁻¹) ^ 2 ≤
      (X ^ (12 * r)) ^ N * (min 1 a) ^ 2 * (min 1 b) ^ 2 := by gcongr
  have hNume : 576 * 2 ^ (N + 4) * (∑ i ∈ range (N + 5), B i) ≤ D * U * (2 * X) ^ 2 := calc
    _ ≤ 576 * 2 ^ (N + 4) * ((∑ i ∈ range (N + 5), M i) * U * (2 * X) ^ 2) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by dsimp [D]; ring
  have hRearrange : X ^ (4 : ℕ) * U / ((X ^ (12 * r)) ^ N * (X⁻¹) ^ 2 * (X⁻¹) ^ 2) =
      X ^ (8 + 44 * r - r * N) := by
    dsimp only [U]
    rw [← Real.rpow_natCast X 4, ← Real.rpow_neg_one X]
    simp only [← Real.rpow_mul_natCast hXp.le, ← Real.rpow_add hXp, ← Real.rpow_sub hXp]
    congr 1
    push_cast
    ring
  change ‖(P : ℂ) * ((∑' p, f p) - ∑ p ∈ S, f p)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
  calc
    _ ≤ P * ((576 * 2 ^ (N + 4) * (∑ i ∈ range (N + 5), B i)) /
        ((X ^ (12 * r)) ^ N * (min 1 a) ^ 2 * (min 1 b) ^ 2) * Q) :=
      mul_le_mul_of_nonneg_left ht hP
    _ ≤ X ^ 2 * ((D * U * (2 * X) ^ 2) /
        ((X ^ (12 * r)) ^ N * (X⁻¹) ^ 2 * (X⁻¹) ^ 2) * Q) := by
      gcongr
    _ = (4 * D * Q) * (X ^ (4 : ℕ) * U /
        ((X ^ (12 * r)) ^ N * (X⁻¹) ^ 2 * (X⁻¹) ^ 2)) := by ring
    _ ≤ (4 * D * Q) * X ^ (-50 : ℝ) := by
      rw [hRearrange]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hXp.le _)

end

end Goldbach.DoubleSieve5Poisson
