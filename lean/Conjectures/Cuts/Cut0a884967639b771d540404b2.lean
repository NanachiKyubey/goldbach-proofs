import Mathlib

-- child 1 zh: 黎曼 ζ 侧主特征界：对所有 x ≥ 10^12，切比雪夫素数和 θ(x) 与 x 的绝对偏差不超过 x / (100000 log x)。
-- child 1 en: Riemann zeta principal-character bound: for all x >= 10^12, the Chebyshev prime sum error |theta(x) - x| is at most x / (100000 log x).
-- child 2 zh: 有限高度零点窗口（10^12 ≤ x ≤ 10^14）：对奇素数模 3 ≤ q ≤ 105 与互素剩余类 a，全部非主原始 Dirichlet 特征的素数扭曲和按 φ(q) 归一后的模长不超过剩余误差预算。
-- child 2 en: Finite-height zero window (10^12 <= x <= 10^14): for odd prime moduli 3 <= q <= 105 and coprime residues a, the normalized non-principal primitive Dirichlet character prime twist stays within the residual error budget.
-- child 3 zh: 大尺度解析尾段（x > 10^14）：对奇素数模 3 ≤ q ≤ 105 与互素剩余类 a，全部非主原始 Dirichlet 特征的素数扭曲和按 φ(q) 归一后的模长不超过剩余误差预算。
-- child 3 en: Asymptotic analytic tail (x > 10^14): for odd prime moduli 3 <= q <= 105 and coprime residues a, the normalized non-principal primitive Dirichlet character prime twist stays within the residual error budget.

theorem Conjectures.Cuts.Cut0a884967639b771d540404b2
    (h₁ : ∀ (x : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x →
      |(∑ p ∈ (Finset.range (x + (1 : ℕ))).filter Nat.Prime, Real.log (p : ℝ)) - (x : ℝ)| ≤
        (x : ℝ) / ((100000 : ℝ) * Real.log (x : ℝ)))
    (h₂ : ∀ (q : ℕ) [NeZero q] (a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → Odd q → Nat.Prime q →
      a < q → a.Coprime q → (10 : ℕ) ^ (12 : ℕ) ≤ x → x ≤ (10 : ℕ) ^ (14 : ℕ) →
      ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ ((a : ZMod q)⁻¹) *
          ∑ p ∈ (Finset.range (x + (1 : ℕ))).filter Nat.Prime,
            χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ / (q.totient : ℝ) ≤
        (x : ℝ) / ((3360 : ℝ) * Real.log (x : ℝ)) -
          (Real.log (4 : ℝ) * √(x : ℝ) + (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) -
          ((x : ℝ) / ((100000 : ℝ) * Real.log (x : ℝ)) + Real.log (q : ℝ)) / (q.totient : ℝ))
    (h₃ : ∀ (q : ℕ) [NeZero q] (a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → Odd q → Nat.Prime q →
      a < q → a.Coprime q → (10 : ℕ) ^ (14 : ℕ) < x →
      ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ ((a : ZMod q)⁻¹) *
          ∑ p ∈ (Finset.range (x + (1 : ℕ))).filter Nat.Prime,
            χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ / (q.totient : ℝ) ≤
        (x : ℝ) / ((3360 : ℝ) * Real.log (x : ℝ)) -
          (Real.log (4 : ℝ) * √(x : ℝ) + (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) -
          ((x : ℝ) / ((100000 : ℝ) * Real.log (x : ℝ)) + Real.log (q : ℝ)) / (q.totient : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)) := by
  classical
  intro q a x hq3 hq105 hqodd hqprime haq hacop hx12
  have hqpos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hacop
  have hu_inv : IsUnit ((a : ZMod q)⁻¹) := by
    obtain ⟨u, hual⟩ := hu
    rw [← hual, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  let P : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime
  let S : DirichletCharacter ℂ q → ℂ := fun χ =>
    χ ((a : ZMod q)⁻¹) * ∑ p ∈ P, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)
  have horth :
      ∑ χ : DirichletCharacter ℂ q, S χ =
      (q.totient : ℂ) *
        ((∑ p ∈ Finset.range (x + 1) with p % q = a % q ∧ Nat.Prime p, Real.log (p : ℝ) : ℝ) : ℂ) := by
    dsimp only [S]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hmod : ∀ p : ℕ, (a : ZMod q) = (p : ZMod q) ↔ p % q = a % q := by
      intro p
      rw [ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, hmod]
    simp only [P, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p <;> by_cases hpm : p % q = a % q <;> simp [hp, hpm]
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ q, S χ =
      S 1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1), S χ := by
    have h1 : (Finset.univ : Finset (DirichletCharacter ℂ q)) =
        insert 1 ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)) := by
      ext χ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne χ 1
    have hnot : (1 : DirichletCharacter ℂ q) ∉
        (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) := by
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_insert hnot]
  have hq_mem : q ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hqprime⟩
  have hS1 : S 1 = ((∑ p ∈ P, Real.log (p : ℝ) - Real.log (q : ℝ) : ℝ) : ℂ) := by
    dsimp only [S]
    rw [MulChar.one_apply hu_inv, one_mul]
    have hterm : ∀ p ∈ P,
        (1 : DirichletCharacter ℂ q) (p : ZMod q) * (Real.log (p : ℝ) : ℂ) =
        if p = q then 0 else (Real.log (p : ℝ) : ℂ) := by
      intro p hp
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      by_cases hpq : p = q
      · subst hpq
        have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
        have h0 : (1 : DirichletCharacter ℂ p) (p : ZMod p) = 0 := by
          rw [ZMod.natCast_self]
          exact MulChar.map_nonunit _ not_isUnit_zero
        simp only [ite_true]
        rw [h0, zero_mul]
      · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hqprime).mpr hpq
        have hup : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
        simp only [hpq, ite_false]
        rw [MulChar.one_apply hup, one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∑ p ∈ P, (if p = q then (0 : ℂ) else (Real.log (p : ℝ) : ℂ)) +
        (Real.log (q : ℝ) : ℂ) = ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) := by
      rw [← Finset.add_sum_erase P (fun p => if p = q then (0 : ℂ) else (Real.log (p : ℝ) : ℂ)) hq_mem,
        ← Finset.add_sum_erase P (fun p => (Real.log (p : ℝ) : ℂ)) hq_mem]
      simp only [ite_true, zero_add]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have hne : p ≠ q := (Finset.mem_erase.mp hp).1
      simp [hne]
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    exact eq_sub_of_add_eq hsub
  let nonprinc : ℂ :=
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1), S χ
  have hdiff :
      (q.totient : ℂ) *
        ((∑ p ∈ Finset.range (x + 1) with p % q = a % q ∧ Nat.Prime p, Real.log (p : ℝ) -
          (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (((∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)) - Real.log (q : ℝ) : ℝ) : ℂ) + nonprinc := by
    have heq1 : (q.totient : ℂ) *
        ((∑ p ∈ Finset.range (x + 1) with p % q = a % q ∧ Nat.Prime p, Real.log (p : ℝ) : ℝ) : ℂ) =
        ((∑ p ∈ P, Real.log (p : ℝ) - Real.log (q : ℝ) : ℝ) : ℂ) + nonprinc := by
      rw [← horth, hsplit_char, hS1]
    have hmul : (q.totient : ℂ) * (((x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) = (x : ℂ) := by
      push_cast
      field_simp [hphi_ne]
    push_cast at heq1 hmul ⊢
    linear_combination heq1 - hmul
  have hnorm :
      (q.totient : ℝ) *
        |∑ p ∈ Finset.range (x + 1) with p % q = a % q ∧ Nat.Prime p, Real.log (p : ℝ) -
          (x : ℝ) / (q.totient : ℝ)| ≤
      |∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + Real.log (q : ℝ) + ‖nonprinc‖ := by
    have h1 := congrArg norm hdiff
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : ‖(((∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)) - Real.log (q : ℝ) : ℝ) : ℂ) + nonprinc‖ ≤
        ‖(((∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)) - Real.log (q : ℝ) : ℝ) : ℂ)‖ + ‖nonprinc‖ :=
      norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have h3 : |(∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)) - Real.log (q : ℝ)| ≤
        |∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + Real.log (q : ℝ) := by
      calc
        |(∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)) - Real.log (q : ℝ)|
            ≤ |∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + |Real.log (q : ℝ)| := abs_sub _ _
        _ = |∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + Real.log (q : ℝ) := by rw [abs_of_nonneg hlogq]
    linarith
  have hdiv :
      |∑ p ∈ Finset.range (x + 1) with p % q = a % q ∧ Nat.Prime p, Real.log (p : ℝ) -
        (x : ℝ) / (q.totient : ℝ)| ≤
      (|∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + Real.log (q : ℝ)) / (q.totient : ℝ) +
        ‖nonprinc‖ / (q.totient : ℝ) := by
    rw [← add_div, le_div_iff₀ hphi_pos, mul_comm]
    exact hnorm
  have hprinc :
      (|∑ p ∈ P, Real.log (p : ℝ) - (x : ℝ)| + Real.log (q : ℝ)) / (q.totient : ℝ) ≤
      ((x : ℝ) / ((100000 : ℝ) * Real.log (x : ℝ)) + Real.log (q : ℝ)) / (q.totient : ℝ) := by
    apply div_le_div_of_nonneg_right _ hphi_pos.le
    linarith [h₁ x hx12]
  have hnonprinc :
      ‖nonprinc‖ / (q.totient : ℝ) ≤
      (x : ℝ) / ((3360 : ℝ) * Real.log (x : ℝ)) -
        (Real.log (4 : ℝ) * √(x : ℝ) + (2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) -
        ((x : ℝ) / ((100000 : ℝ) * Real.log (x : ℝ)) + Real.log (q : ℝ)) / (q.totient : ℝ) := by
    by_cases hx14 : x ≤ 10 ^ 14
    · exact h₂ q a x hq3 hq105 hqodd hqprime haq hacop hx12 hx14
    · exact h₃ q a x hq3 hq105 hqodd hqprime haq hacop (Nat.lt_of_not_ge hx14)
  linarith
