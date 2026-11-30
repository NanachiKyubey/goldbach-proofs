import Mathlib

/- Adapted from the accepted proof of L-goldbach-cut-4258c8db4b0e59f69cc4fa33
(`Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33`), which derives the eighth-moment
identity for an arbitrary integer-valued frequency map; the Fourier mode helpers
are adapted from `Conjectures.Cuts.Task4719470d11b6443738146164` (itself adapted
from goldbach-proofs `Conjectures/Goldbach/B13BilateralVaughanReduction`, Apache-2.0). -/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Conjectures.Cuts.Task7aff526b57c5fe2c1fbc94aa_aux

private def frequency (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

private def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (frequency k * (t : ℂ))

private theorem continuous_mode (k : ℤ) : Continuous (mode k) := by
  unfold mode
  fun_prop

private theorem mode_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..1, mode k t) = if k = 0 then 1 else 0 := by
  by_cases zero : k = 0
  · simp [zero, mode, frequency]
  · have kNonzero : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr zero
    have piNonzero : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have frequencyNonzero : frequency k ≠ 0 := by
      exact mul_ne_zero kNonzero (mul_ne_zero (mul_ne_zero (by norm_num) piNonzero) Complex.I_ne_zero)
    change (∫ t in (0 : ℝ)..1, Complex.exp (frequency k * (t : ℂ))) = _
    rw [ite_eq_right zero, integral_exp_mul_complex frequencyNonzero]
    simp [frequency, Complex.exp_int_mul_two_pi_mul_I]

private theorem mode_mul_conj (j k : ℤ) (t : ℝ) :
    mode j t * star (mode k t) = mode (j - k) t := by
  change Complex.exp (frequency j * (t : ℂ)) *
    conj (Complex.exp (frequency k * (t : ℂ))) = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  unfold mode frequency
  congr 1
  have conjTwo : (starRingEnd ℂ) 2 = 2 := by
    simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
  simp [map_mul, Complex.conj_I, Int.cast_sub, conjTwo]
  ring

/-- Eighth-moment orthogonality for an arbitrary integer frequency map. -/
private theorem eighth_moment_eq (f : ℕ → ℤ) (A : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (f n : ℂ) * (t : ℂ))‖ ^ (8 : ℕ)) =
      (((((Fintype.piFinset fun _ : Fin (4 : ℕ) => A) ×ˢ
          (Fintype.piFinset fun _ : Fin (4 : ℕ) => A)).filter
        (fun p => (∑ i : Fin (4 : ℕ), f (p.1 i)) = ∑ i : Fin (4 : ℕ), f (p.2 i))).card : ℝ)) := by
  classical
  let S : ℝ → ℂ := fun t => ∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (f n : ℂ) * (t : ℂ))
  let Q : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun _ : Fin (4 : ℕ) => A
  let F : (Fin (4 : ℕ) → ℕ) → ℤ := fun u => ∑ i : Fin (4 : ℕ), f (u i)
  have eqMode (k : ℤ) (t : ℝ) : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * k * t) = mode k t := by
    unfold mode frequency
    congr 1
    ring
  have fourth (t : ℝ) : S t ^ 4 = ∑ x ∈ Q, mode (F x) t := by
    dsimp only [S]
    rw [sum_pow']
    apply sum_congr rfl
    intro x _
    unfold mode frequency
    rw [← Complex.exp_sum]
    congr 1
    dsimp [F]
    push_cast
    simp only [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  let P := Q ×ˢ Q
  let delta (p : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := F p.1 - F p.2
  have point (t : ℝ) : ((‖S t‖^8 : ℝ):ℂ) = ∑ p ∈ P, mode (delta p) t := by
    rw [show ‖S t‖^8 = ‖S t^4‖^2 by rw [norm_pow]; ring,
      Complex.ofReal_pow, ← Complex.mul_conj', fourth]
    change (∑ x ∈ Q, mode (F x) t) * star (∑ x ∈ Q, mode (F x) t) = _
    rw [star_sum, sum_mul_sum, Finset.sum_product]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mode_mul_conj _ _ _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ p ∈ P, mode (delta p) t := intervalIntegral.integral_congr fun t _ => point t
    _ = ∑ p ∈ P, ∫ t in (0:ℝ)..1, mode (delta p) t :=
      intervalIntegral.integral_finsetSum fun p _ => (continuous_mode _).intervalIntegrable _ _
    _ = _ := by
      simp only [mode_integral, delta, sub_eq_zero, ←sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast

end Conjectures.Cuts.Task7aff526b57c5fe2c1fbc94aa_aux

theorem Conjectures.Cuts.Task7aff526b57c5fe2c1fbc94aa :
    ∀ (x1 : Polynomial ℤ) (x2 : Finset ℕ),   have x3 : ℝ → ℂ := fun (x3 : ℝ) => ∑ x4 ∈ x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x4) x1) * ↑x3);   ∫ (x4 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x3 x4‖ ^ (8 : ℕ) ≤ ↑{x4 ∈ (Fintype.piFinset fun (x4 : Fin (4 : ℕ)) => x2) ×ˢ Fintype.piFinset fun (x4 : Fin (4 : ℕ)) => x2 | ∑ x5 : Fin (4 : ℕ), Polynomial.eval (↑(x4.1 x5)) x1 = ∑ x5 : Fin (4 : ℕ), Polynomial.eval (↑(x4.2 x5)) x1}.card := by
  intro x1 x2
  exact le_of_eq
    (Conjectures.Cuts.Task7aff526b57c5fe2c1fbc94aa_aux.eighth_moment_eq
      (fun n : ℕ => Polynomial.eval (n : ℤ) x1) x2)
