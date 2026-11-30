import Mathlib

open Finset ArithmeticFunction Filter

/-- The prime-weighted medium-range estimate and a simultaneous envelope for proper
prime powers imply the von Mangoldt estimate on exactly the same moduli. -/
-- child 1 en: Bound the summed worst reduced-class discrepancy of the prime-only weights for sqrt(X)<q≤X^(3/5) with every logarithmic saving.
-- child 1 zh: 在平方根到五分之三次幂的模数区间，证明仅含素数的最坏既约类误差具有任意对数节省。
-- child 2 en: Over the same moduli, the sum of uniform residue-class envelopes for all proper prime powers is bounded by B*X^(9/10).
-- child 2 zh: 在同一模数区间，为所有非平凡素数幂构造对全部剩余类有效的上界，其和至多为B乘X的十分之九次幂。
theorem Conjectures.Cuts.Cutb181543dd9f80f87a6dcb6b8
    (hTheta : ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X ≥ N,
      let Q := Finset.Icc (⌊(X : ℝ) ^ (1/2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3/5 : ℝ)⌋₊
      ∃ E : ℕ → ℝ, (∀ q ∈ Q, ∀ a : ℕ, a.Coprime q →
        |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q),
            if k.Prime then vonMangoldt k else 0) - (X : ℝ) / q.totient| ≤ E q) ∧
        (∑ q ∈ Q, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hPowers : ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X →
      let Q := Finset.Icc (⌊(X : ℝ) ^ (1/2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3/5 : ℝ)⌋₊
      ∃ D : ℕ → ℝ, (∀ q ∈ Q, ∀ a : ℕ,
        (∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q),
          if k.Prime then 0 else vonMangoldt k) ≤ D q) ∧
        (∑ q ∈ Q, D q) ≤ B * (X : ℝ) ^ (9/10 : ℝ)) :
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (↑x5 : ℝ) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 := by
  classical
  intro A hA
  obtain ⟨C, N, hC, hThetaX⟩ := hTheta A hA
  obtain ⟨B, hB, hPowersX⟩ := hPowers
  have little := isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1/10 by norm_num)
  have eventuallySmall := (little.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Nlog, hlog⟩ := eventually_atTop.1 eventuallySmall
  refine ⟨C + B, max N (max Nlog 2), add_pos hC hB, ?_⟩
  intro X hX
  have hXN : N ≤ X := (le_max_left ..).trans hX
  have hXL : max Nlog 2 ≤ X := (le_max_right ..).trans hX
  have hX2 : 2 ≤ X := (le_max_right ..).trans hXL
  obtain ⟨E, he, hE⟩ := hThetaX X hXN
  obtain ⟨D, hd, hD⟩ := hPowersX X (by omega)
  refine ⟨fun q => E q + D q, ?_, ?_⟩
  · intro q hq a ha
    let R := (Finset.Icc 1 X).filter (fun k => k % q = a % q)
    let P : ℝ := ∑ k ∈ R, if k.Prime then vonMangoldt k else 0
    let H : ℝ := ∑ k ∈ R, if k.Prime then 0 else vonMangoldt k
    have split : (∑ k ∈ R, vonMangoldt k) = P + H := by
      unfold P H
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.Prime <;> simp [hk]
    have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => ite_nonneg (le_refl _) vonMangoldt_nonneg
    change |(∑ k ∈ R, vonMangoldt k) - (X : ℝ) / q.totient| ≤ E q + D q
    rw [split, add_sub_right_comm]
    calc |(P - (X : ℝ) / q.totient) + H| ≤ |P - (X : ℝ) / q.totient| + |H| := abs_add_le ..
         _ ≤ E q + D q := by rw [abs_of_nonneg hH]; exact add_le_add (he q hq a ha) (hd q hq a)
  · have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    have hden : 0 < Real.log (X : ℝ) ^ A := Real.rpow_pos_of_pos (Real.log_pos hx) _
    have hsmall := hlog X ((le_max_left ..).trans hXL)
    change ‖Real.log (X : ℝ) ^ A‖ ≤ 1 * ‖(X : ℝ) ^ (1/10 : ℝ)‖ at hsmall
    rw [Real.norm_of_nonneg hden.le, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),
      one_mul] at hsmall
    have absorb : (X : ℝ) ^ (9/10 : ℝ) * Real.log (X : ℝ) ^ A ≤ X := by
      calc _ ≤ (X : ℝ) ^ (9/10 : ℝ) * (X : ℝ) ^ (1/10 : ℝ) :=
             mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg (Nat.cast_nonneg X) _)
           _ = X := by rw [← Real.rpow_add (zero_lt_one.trans hx)]; norm_num
    have hbudget : B * (X : ℝ) ^ (9/10 : ℝ) ≤ B * X / Real.log (X : ℝ) ^ A := by
      apply (le_div_iff₀ hden).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left absorb hB.le
    rw [Finset.sum_add_distrib, add_mul, add_div]
    exact add_le_add hE (hD.trans hbudget)
