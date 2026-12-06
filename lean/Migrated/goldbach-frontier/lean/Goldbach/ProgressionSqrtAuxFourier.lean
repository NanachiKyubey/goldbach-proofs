import Goldbach.Energy
import Goldbach.ProgressionAuxFourier

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

private lemma row_inversion (f : ℕ → ℂ) {T M n : ℕ} (hTM : T ≤ M) (hM : 0 < M) (hn : n < T) :
    (M : ℂ) * f n = ∑ k ∈ range M, rowSum f T ((k : ℝ) / M) *
      e (-((n : ℝ) * ((k : ℝ) / M))) := by
  have hphase (t k : ℕ) : (t : ℝ) * ((k : ℝ) / M) + -((n : ℝ) * ((k : ℝ) / M)) =
      (((t : ℤ) - (n : ℤ) : ℤ) : ℝ) * k / M := by push_cast; ring
  symm
  unfold rowSum
  simp_rw [sum_mul, mul_assoc, ← e_add, hphase]
  rw [sum_comm]
  simp_rw [← mul_sum, Fourier.sum_e_range M hM]
  rw [sum_eq_single n]
  · simp [mul_comm]
  · intro t ht hne
    have hlt := mem_range.mp ht
    have hnd : ¬ (M : ℤ) ∣ (t : ℤ) - (n : ℤ) := by
      intro h
      have hz := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
      exact hne (by omega)
    rw [if_neg hnd, mul_zero]
  · exact fun h => (h (mem_range.mpr hn)).elim

private lemma row_pair_parseval {ι : Type*} (I : Finset ι) (f g : ι → ℕ → ℂ)
    {T M : ℕ} (hTM : T ≤ M) (hM : 0 < M) :
    ∑ k ∈ range M, ∑ i ∈ I,
      (‖rowSum (f i) T ((k : ℝ) / M)‖ ^ 2 + ‖rowSum (g i) T ((k : ℝ) / M)‖ ^ 2) =
      (M : ℝ) * ∑ i ∈ I, ∑ t ∈ range T, (‖f i t‖ ^ 2 + ‖g i t‖ ^ 2) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, parseval_range _ hTM hM, parseval_range _ hTM hM, sum_add_distrib, mul_add]

private lemma norm_sub_sq (z w : ℂ) : ‖z - w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  simpa only [sub_eq_add_neg, norm_neg] using Fourier.norm_add_sq_le_two z (-w)

/-- The fourth-power energy inequality for a difference of folded row convolutions. -/
theorem folded_fourth_moment {ι : Type*} (I : Finset ι) (f g f' g' : ι → ℕ → ℂ) (T : ℕ)
    (A : Finset ℕ) (hA : A ⊆ range (2 * T)) {W P : ℝ} (hW : 0 ≤ W)
    (hSup : ∀ α, ∑ i ∈ I, (‖rowSum (f i) T α - rowSum (f' i) T α‖ ^ 2 +
      ‖rowSum (g i) T α - rowSum (g' i) T α‖ ^ 2) ≤ W)
    (hMass : ∑ i ∈ I, ∑ t ∈ range T,
      (‖f i t‖ ^ 2 + ‖g i t‖ ^ 2 + ‖f' i t‖ ^ 2 + ‖g' i t‖ ^ 2) ≤ P) :
    (∑ n ∈ A, ‖(∑ i ∈ I, convolution (f i) (g i) T n) -
      ∑ i ∈ I, convolution (f' i) (g' i) T n‖) ^ 4 ≤
      8 * W * P ^ 3 * (addEnergy A A : ℝ) := by
  let M := 4 * T + 1
  have hM : 0 < M := by dsimp [M]; omega
  have hTM : T ≤ M := by dsimp [M]; omega
  let c (n : ℕ) := (∑ i ∈ I, convolution (f i) (g i) T n) -
    ∑ i ∈ I, convolution (f' i) (g' i) T n
  let F (i : ι) (α : ℝ) := rowSum (f i) T α
  let G (i : ι) (α : ℝ) := rowSum (g i) T α
  let F' (i : ι) (α : ℝ) := rowSum (f' i) T α
  let G' (i : ι) (α : ℝ) := rowSum (g' i) T α
  let D (α : ℝ) := ∑ i ∈ I, (‖F i α - F' i α‖ ^ 2 + ‖G i α - G' i α‖ ^ 2)
  let S (α : ℝ) := ∑ i ∈ I, (‖G i α‖ ^ 2 + ‖F' i α‖ ^ 2)
  have hD0 (α : ℝ) : 0 ≤ D α := sum_nonneg fun i _ => by positivity
  have hS0 (α : ℝ) : 0 ≤ S α := sum_nonneg fun i _ => by positivity
  have hpoint (α : ℝ) : ‖rowSum c (2 * T) α‖ ^ 2 ≤ D α * (2 * S α) := by
    have h : rowSum c (2 * T) α = (∑ i ∈ I, (F i α - F' i α) * G i α) +
        ∑ i ∈ I, F' i α * (G i α - G' i α) := by
      dsimp [c]
      rw [← rowSum_sub, sum_convolution_transform, sum_convolution_transform, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [F, G, F', G']; ring
    rw [h]
    have h₁ := norm_sum_mul_sq_le I (fun i => F i α - F' i α) (fun i => G i α)
    have h₂ := norm_sum_mul_sq_le I (fun i => F' i α) (fun i => G i α - G' i α)
    have hx := mul_nonneg (sum_nonneg fun i (_ : i ∈ I) => sq_nonneg ‖F i α - F' i α‖)
      (sum_nonneg fun i (_ : i ∈ I) => sq_nonneg ‖F' i α‖)
    have hy := mul_nonneg (sum_nonneg fun i (_ : i ∈ I) => sq_nonneg ‖G i α - G' i α‖)
      (sum_nonneg fun i (_ : i ∈ I) => sq_nonneg ‖G i α‖)
    dsimp only [D, S]
    rw [sum_add_distrib, sum_add_distrib]
    exact (Fourier.norm_add_sq_le_two _ _).trans (by nlinarith only [h₁, h₂, hx, hy])
  let α (k : ℕ) := (k : ℝ) / M
  have hD : ∑ k ∈ range M, D (α k) ≤ (M : ℝ) * (2 * P) := by
    change ∑ k ∈ range M, ∑ i ∈ I,
      (‖rowSum (f i) T (α k) - rowSum (f' i) T (α k)‖ ^ 2 +
        ‖rowSum (g i) T (α k) - rowSum (g' i) T (α k)‖ ^ 2) ≤ _
    simp_rw [rowSum_sub]
    rw [row_pair_parseval I (fun i t => f i t - f' i t) (fun i t => g i t - g' i t) hTM hM]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hMass (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    linarith only [norm_sub_sq (f i t) (f' i t), norm_sub_sq (g i t) (g' i t)]
  have hS : ∑ k ∈ range M, 2 * S (α k) ≤ (M : ℝ) * (2 * P) := by
    rw [← mul_sum]
    change 2 * (∑ k ∈ range M, ∑ i ∈ I, (‖rowSum (g i) T (α k)‖ ^ 2 +
      ‖rowSum (f' i) T (α k)‖ ^ 2)) ≤ _
    rw [row_pair_parseval I g f' hTM hM, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_sum (fun i _ => sum_le_sum (fun t _ => ?_))).trans hMass
    linarith only [sq_nonneg ‖f i t‖, sq_nonneg ‖g' i t‖]
  have h := Energy.energy_assemble M hM A
    (fun n hn => by have := mem_range.mp (hA hn); dsimp [M]; omega)
    c (fun k => rowSum c (2 * T) (α k)) (fun k => Real.sqrt (D (α k)))
    (fun k => Real.sqrt (2 * S (α k))) (Real.sqrt W) (2 * P) (2 * P)
    (fun n hn => row_inversion c (by dsimp [M]; omega) hM (mem_range.mp (hA hn)))
    (by
      intro k _
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [mul_pow, Real.sq_sqrt (hD0 _), Real.sq_sqrt (mul_nonneg (by norm_num) (hS0 _))]
      exact hpoint (α k))
    (fun k _ => Real.sqrt_nonneg _) (fun k _ => Real.sqrt_le_sqrt (hSup (α k)))
    (by simpa only [Real.sq_sqrt (hD0 _)] using hD)
    (by simpa only [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hS0 _))] using hS)
  rw [Real.sq_sqrt hW] at h
  convert h using 1
  ring

end Goldbach.ProgressionSqrt
