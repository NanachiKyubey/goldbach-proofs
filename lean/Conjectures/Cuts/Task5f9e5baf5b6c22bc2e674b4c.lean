import Mathlib

open Finset MeasureTheory

namespace ComplementArcIdentity

-- Orthogonality of the additive characters on [0,1].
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

end ComplementArcIdentity

theorem Conjectures.Cuts.Task5f9e5baf5b6c22bc2e674b4c : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (∫ (x5 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x5 ^ (2 : ℕ) * x1 (-↑x4 * x5)).re = ∑ x5 ∈ Finset.Icc (1 : ℕ) x4, ArithmeticFunction.vonMangoldt x5 * ArithmeticFunction.vonMangoldt (x4 - x5) - (∫ (x5 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x4, x2 x4 x5 ^ (2 : ℕ) * x1 (-↑x4 * x5)).re) := by
  dsimp only
  intro n
  set e : ℝ → ℂ := fun x => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I) with he
  set A : Set ℝ := {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧
    x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑n)} with hA
  set F : ℝ → ℂ := fun x => (∑ k ∈ Finset.Icc (1 : ℕ) n,
    ↑(ArithmeticFunction.vonMangoldt k) * e (↑k * x)) ^ (2 : ℕ) * e (-↑n * x) with hF
  -- the arc set is measurable: a countable union of closed intervals
  have hAm : MeasurableSet A := by
    have hAeq : A = ⋃ (a : ℕ), ⋃ (b : ℕ), ⋃ (c : ℤ),
        ({_x : ℝ | (1 : ℕ) ≤ a ∧ a ≤ (105 : ℕ) ∧ b < a ∧ b.Coprime a} ∩
          {x : ℝ | |x - (↑b / ↑a + ↑c)| ≤ (105 : ℝ) / (↑a * ↑n)}) := by
      ext x; simp only [hA, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨a, b, c, h1, h2, h3, h4, h5⟩; exact ⟨a, b, c, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨a, b, c, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨a, b, c, h1, h2, h3, h4, h5⟩
    rw [hAeq]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun c => ?_
    exact (MeasurableSet.const _).inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  -- the integrand is continuous, hence integrable on [0,1]
  have hFc : Continuous F := by
    simp only [hF, he]; fun_prop
  have hFi : IntegrableOn F (Set.Icc (0 : ℝ) 1) := hFc.integrableOn_Icc
  -- orthogonality: the full integral is the weighted Goldbach count
  have hfull : ∫ x in Set.Icc (0 : ℝ) 1, F x =
      ((∑ k ∈ Finset.Icc (1 : ℕ) n, ArithmeticFunction.vonMangoldt k *
        ArithmeticFunction.vonMangoldt (n - k) : ℝ) : ℂ) := by
    have hexp : ∀ x : ℝ, F x = ∑ a ∈ Finset.Icc (1 : ℕ) n, ∑ b ∈ Finset.Icc (1 : ℕ) n,
        (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I) := by
      intro x
      simp only [hF, he]
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ∀ p q r s t : ℂ, p * r * (q * s) * t = p * q * (r * s * t) from
        fun _ _ _ _ _ => by ring]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · have hin : ∀ a : ℕ, ∫ x in (0 : ℝ)..1, ∑ b ∈ Finset.Icc (1 : ℕ) n,
          (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
            Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I)
          = ∑ b ∈ Finset.Icc (1 : ℕ) n, ∫ x in (0 : ℝ)..1,
          (↑(ArithmeticFunction.vonMangoldt a) * ↑(ArithmeticFunction.vonMangoldt b) : ℂ) *
            Complex.exp (↑((2 : ℝ) * Real.pi * ((((a : ℤ) + b - n : ℤ) : ℝ) * x)) * Complex.I) := by
        intro a
        apply intervalIntegral.integral_finsetSum
        intro b _
        apply Continuous.intervalIntegrable; fun_prop
      simp_rw [hin]
      simp_rw [intervalIntegral.integral_const_mul, ComplementArcIdentity.exp_int_integral]
      push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_Icc.1 ha
      have hcond : ∀ b : ℕ, ((a : ℤ) + b - n = 0) ↔ b = n - a := by
        intro b; omega
      simp_rw [hcond, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have h0 : n - a = 0 := by
          by_contra h; exact hmem (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [h0]; simp
    · intro a _
      apply Continuous.intervalIntegrable; fun_prop
  have hsplit := integral_inter_add_sdiff hAm hFi
  rw [hfull] at hsplit
  have := congrArg Complex.re hsplit
  rw [Complex.add_re, Complex.ofReal_re] at this
  simp only [hF] at this
  linarith
