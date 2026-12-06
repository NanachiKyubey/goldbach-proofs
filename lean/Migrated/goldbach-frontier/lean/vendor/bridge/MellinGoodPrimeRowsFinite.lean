import MellinGridCover
import MellinGoldbachWeights
import MellinZeroWindow

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

def mellinPrimeRowIndex (X p : ℕ) : ℕ := mellinGridIndex X (X-p)

theorem mellin_prime_row_center {X p : ℕ} (hp : p ∈ mellinCentralPrimes X) :
    p ≤ X ∧ (X : ℝ) / 2 ≤ ((X - p : ℕ) : ℝ) ∧
      ((X - p : ℕ) : ℝ) ≤ 3 * (X : ℝ) / 4 := by
  obtain ⟨_, hlo, hhi⟩ := mellin_mem_central_primes hp
  have hpX : p ≤ X := by exact_mod_cast (by linarith [show (0 : ℝ) ≤ X from Nat.cast_nonneg X] : (p : ℝ) ≤ X)
  rw [Nat.cast_sub hpX]
  exact ⟨hpX, by linarith, by linarith⟩

theorem mellin_prime_row_index_injOn {X : ℕ} (hX : 8 ≤ X) :
    Set.InjOn (mellinPrimeRowIndex X) (mellinCentralPrimes X : Set ℕ) := by
  intro p hp q hq he
  obtain ⟨hpX, hp₁, hp₂⟩ := mellin_prime_row_center hp
  obtain ⟨hqX, hq₁, hq₂⟩ := mellin_prime_row_center hq
  have h := mellin_grid_index_injOn hX ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ he
  omega

/-- Rows whose oscillatory term can cost at least one sixteenth of the window. -/
def mellinBadPrimeRows (X H : ℕ) (F : ℕ → ℂ) : Finset ℕ :=
  (mellinCentralPrimes X).filter
    (fun p => (H : ℝ) / 16 ≤ Real.sqrt (2 * (X : ℝ)) * ‖F (mellinPrimeRowIndex X p)‖)

/-- Chebyshev's inequality for the actual prime rows, with no multiplicity loss
in assigning a prime to a sampled center. -/
theorem mellin_bad_prime_rows_energy {X H : ℕ} (hX : 8 ≤ X) (F : ℕ → ℂ) :
    ((mellinBadPrimeRows X H F).card : ℝ) * ((H : ℝ) / 16) ^ 2 ≤
      (2 * (X : ℝ)) * ∑ j ∈ range (4 * X), ‖F j‖ ^ 2 := by
  let B := mellinBadPrimeRows X H F
  have hsub : B ⊆ mellinCentralPrimes X := filter_subset _ _
  have hinj : Set.InjOn (mellinPrimeRowIndex X) (B : Set ℕ) :=
    (mellin_prime_row_index_injOn hX).mono hsub
  have hrange : B.image (mellinPrimeRowIndex X) ⊆ range (4 * X) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨_, hlo, hhi⟩ := mellin_prime_row_center (hsub hp)
    exact (mellin_grid_index_spec hX hlo hhi).1
  calc
    _ = ∑ _p ∈ B, ((H : ℝ) / 16) ^ 2 := by simp [B]
    _ ≤ ∑ p ∈ B, (Real.sqrt (2 * (X : ℝ)) * ‖F (mellinPrimeRowIndex X p)‖) ^ 2 := by
      apply sum_le_sum
      intro p hp
      apply pow_le_pow_left₀ (by positivity) _ 2
      exact (mem_filter.mp hp).2
    _ = (2 * (X : ℝ)) * ∑ j ∈ B.image (mellinPrimeRowIndex X), ‖F j‖ ^ 2 := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro p _
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hrange (fun j _ _ => sq_nonneg ‖F j‖)) (by positivity)

/-- A retained good prime row has at least one thirty-second of its additive
window as sharp Mangoldt mass. -/
theorem mellin_good_row_mass {X H p : ℕ} (hX : 8 ≤ X) (hH : 4 ≤ H)
    (hp : p ∈ mellinCentralPrimes X) (F : ℕ → ℂ)
    (hgood : p ∉ mellinBadPrimeRows X H F)
    (hE : let x := mellinGridPoint X (mellinPrimeRowIndex X p)
          let δ := (H : ℝ) / (4 * (X : ℝ))
          ‖((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) +
              (Real.sqrt x : ℂ) * F (mellinPrimeRowIndex X p)‖ ≤ (H : ℝ) / 32) :
    (H : ℝ) / 32 ≤ ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q := by
  let j := mellinPrimeRowIndex X p
  let x := mellinGridPoint X j
  let δ := (H : ℝ) / (4 * (X : ℝ))
  obtain ⟨_, hlo, hhi⟩ := mellin_prime_row_center hp
  obtain ⟨hj, _, hlen, hwin⟩ := mellin_grid_window_spec hX hlo hhi hH
  obtain ⟨hx₁, hx₂⟩ := mellin_grid_point_bounds (by omega : 0 < X) hj
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ (X : ℝ)/2).trans hx₁
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hsub : Ioc ⌊x⌋₊ ⌊(1+δ)*x⌋₊ ⊆ Ioc (X-p) (X-p+H) := by
    intro q hq
    obtain ⟨hl, hr⟩ := (mem_mellin_mangoldt_window hx0 hδ q).mp hq
    exact hwin q hl hr
  have hmon : mellinMangoldtWindow x δ ≤ ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q :=
    sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => vonMangoldt_nonneg)
  have hG : Real.sqrt (2 * (X : ℝ)) * ‖F j‖ < (H : ℝ)/16 := by
    exact lt_of_not_ge (fun h => hgood (mem_filter.mpr ⟨hp, h⟩))
  have hpoly : ‖(Real.sqrt x : ℂ) * F j‖ ≤ (H : ℝ)/16 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx₂.le) (norm_nonneg _)).trans hG.le
  let W := mellinMangoldtWindow x δ
  change ‖((W - δ*x : ℝ) : ℂ) + (Real.sqrt x : ℂ) * F j‖ ≤ (H : ℝ)/32 at hE
  have hD : |W - δ*x| ≤ (H : ℝ)/32 + (H : ℝ)/16 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact (norm_le_add_norm_add _ _).trans (add_le_add hE hpoly)
  change (H : ℝ)/8 ≤ δ*x at hlen
  change W ≤ _ at hmon
  linarith only [hmon, hlen, (abs_le.mp hD).1]

end
end GoldbachBridge.GRHTransfer
