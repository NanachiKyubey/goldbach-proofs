import Mathlib

open Finset MeasureTheory

namespace CentralWindowIdentity

private theorem exp_int_integral (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (↑((2 : ℝ) * Real.pi * ((m : ℝ) * x)) * Complex.I)
      = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (2 * Real.pi * m * Complex.I : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have hfun : (fun x : ℝ => Complex.exp (↑((2 : ℝ) * Real.pi * ((m : ℝ) * x)) * Complex.I))
        = fun x : ℝ => Complex.exp ((2 * Real.pi * m * Complex.I) * x) := by
      funext x; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * m * Complex.I) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    simp only [Complex.ofReal_one, mul_one] at h1
    simp [h1]

end CentralWindowIdentity

theorem Conjectures.Cuts.Task77775d7d3b70d0dcfa7b7696 : (∀ (x1 : ℕ),   have x2 : Finset ℕ := {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1};   have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x3) * Complex.I);   have x4 : ℝ → ℂ := fun (x4 : ℝ) => ∑ x5 ∈ x2, ↑(ArithmeticFunction.vonMangoldt x5) * x3 (↑x5 * x4);   ∑ x5 ∈ x2, ArithmeticFunction.vonMangoldt x5 * ArithmeticFunction.vonMangoldt (x1 - x5) = (∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ), x4 x5 ^ (2 : ℕ) * x3 (-↑x1 * x5)).re) := by
  intro n
  dsimp only
  set W : Finset ℕ := {x2 ∈ Finset.range (n + (1 : ℕ)) | n ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * n}
    with hW
  set e : ℝ → ℂ := fun x => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I) with he
  have hexp : ∀ x : ℝ, (∑ k ∈ W, ↑(ArithmeticFunction.vonMangoldt k) * e (↑k * x)) ^ (2 : ℕ) *
      e (-↑n * x) = ∑ a ∈ W, ∑ b ∈ W,
        (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I) := by
    intro x
    simp only [he]
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show ∀ p q r s t : ℂ, p * r * (q * s) * t = p * q * (r * s * t) from
      fun _ _ _ _ _ => by ring]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp only [he] at hexp
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · have hin : ∀ a : ℕ, ∫ x in (0 : ℝ)..1, ∑ b ∈ W,
        (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I)
        = ∑ b ∈ W, ∫ x in (0 : ℝ)..1,
        (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I) := by
      intro a
      apply intervalIntegral.integral_finsetSum
      intro b _
      apply Continuous.intervalIntegrable; fun_prop
    simp_rw [hin]
    simp_rw [intervalIntegral.integral_const_mul, CentralWindowIdentity.exp_int_integral]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := (Finset.mem_filter.1 ha)
    have hale : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha'.1)
    have hcond : ∀ b : ℕ, ((a : ℤ) + b - n = 0) ↔ b = n - a := by
      intro b; omega
    simp_rw [hcond, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    have hmem : n - a ∈ W := by
      rw [hW, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega⟩
    rw [if_pos hmem]
    simp
  · intro a _
    apply Continuous.intervalIntegrable; fun_prop
