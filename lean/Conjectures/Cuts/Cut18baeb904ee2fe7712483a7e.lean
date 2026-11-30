import Mathlib

-- Primitive-character reduction for L-goldbach-cut-e8adb89f4468359842476472
-- (route parent: L-goldbach-gm-unsmooth-psi-ap).
-- Distinct from existing modulus/sqrt split (Cut85fb): reduces the Grenie-Molteni
-- GRH bound for an arbitrary non-principal Dirichlet character chi mod q to its
-- inducing primitive character chi* of conductor f dividing q (with 3 <= f <= q):
-- (1) the analytic GRH core restricted to primitive Dirichlet characters,
-- (2) the elementary imprimitive-vs-primitive prime-factor difference bound,
-- (3) the elementary real inequality absorbing omega(q / f) * log x into the
--     budget difference B(x, q) - B(x, f) for x >= 73.2.
-- child 1 zh: 本原特征解析核心：在 GRH 下，对 73.2 ≤ x、模数 3 ≤ f 及任意本原狄利克雷特征 ψ mod f，扭曲 von Mangoldt 和满足 Grenié-Molteni 显式上界。
-- child 1 en: Primitive-character analytic core: under GRH, for 73.2 <= x, modulus 3 <= f, and any primitive Dirichlet character psi mod f, the twisted von Mangoldt sum obeys the explicit Grenie-Molteni bound.
-- child 2 zh: 非本原误差界：对任意 x ≥ 1、正模数 q 及特征 χ mod q，χ 与其诱导本原特征 χ* 的扭曲 von Mangoldt 和之差不超过 ω(q / conductor(χ)) · log x。
-- child 2 en: Imprimitive character difference bound: for any x >= 1, positive modulus q, and Dirichlet character chi mod q, the difference between the twisted von Mangoldt sums of chi and its inducing primitive character is at most omega(q / conductor(chi)) * log x.
-- child 3 zh: 误差吸收不等式：对任意 x ≥ 73.2 及满足 f | q 的正整数 f、q，有 ω(q / f) · log x ≤ √x · ((log q - log f) · log x / (2π) + (log q - log f) / 2)。
-- child 3 en: Budget absorption inequality: for all x >= 73.2 and positive integers f, q with f dividing q, omega(q / f) * log x is absorbed into sqrt(x) * ((log q - log f) * log x / (2 * pi) + (log q - log f) / 2).

theorem Conjectures.Cuts.Cut18baeb904ee2fe7712483a7e
    (hPrimitive :
      (∀ (n : ℕ) [NeZero n] (ψ : DirichletCharacter ℂ n) (s : ℂ),
        (1 / 2 : ℝ) < s.re → ψ ≠ (1 : DirichletCharacter ℂ n) ∨ s ≠ (1 : ℂ) →
        DirichletCharacter.LFunction ψ s ≠ (0 : ℂ)) →
      ∀ (x : ℝ) (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
        73.2 ≤ x → (3 : ℕ) ≤ f → ψ.IsPrimitive →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * ψ ↑n‖ ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑f * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑f))
    (hImprimitiveDiff :
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (1 : ℝ) ≤ x →
        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n) -
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            ↑(ArithmeticFunction.vonMangoldt n) * χ.primitiveCharacter ↑n)‖ ≤
        ((q / χ.conductor).primeFactors.card : ℝ) * Real.log x)
    (hBudgetAbsorption :
      ∀ (x : ℝ) (f q : ℕ), 73.2 ≤ x → (1 : ℕ) ≤ f → (1 : ℕ) ≤ q → f ∣ q →
        ((q / f).primeFactors.card : ℝ) * Real.log x ≤
        √x * ((Real.log (q : ℝ) - Real.log (f : ℝ)) * Real.log x / ((2 : ℝ) * Real.pi) +
          (1 / 2 : ℝ) * (Real.log (q : ℝ) - Real.log (f : ℝ)))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q hqNe χ hx hq3 hχ
  have hf_dvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hf_ne_zero : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have : NeZero χ.conductor := ⟨hf_ne_zero⟩
  have hf_ne_one : χ.conductor ≠ 1 := by
    intro h1
    exact hχ (χ.eq_one_iff_conductor_eq_one.mpr h1)
  have hf_ne_two : χ.conductor ≠ 2 := by
    intro h2
    have hfac : χ.FactorsThrough 2 := h2 ▸ χ.factorsThrough_conductor
    rcases hfac with ⟨hdvd2, ψ, hψ⟩
    have hψ1 : ψ = 1 := by
      ext a
      have ha : a = 1 := by
        apply Units.ext
        have hlt : (a : ZMod 2).val < 2 := ZMod.val_lt (a : ZMod 2)
        have hne0 : (a : ZMod 2) ≠ 0 := Units.ne_zero a
        have hvne0 : (a : ZMod 2).val ≠ 0 := by
          intro h0
          apply hne0
          have hcast := ZMod.natCast_zmod_val (a : ZMod 2)
          rw [h0] at hcast
          simpa using hcast.symm
        have hv1 : (a : ZMod 2).val = 1 := by omega
        have hcast := ZMod.natCast_zmod_val (a : ZMod 2)
        rw [hv1] at hcast
        simpa using hcast.symm
      rw [ha]
      simp
    apply hχ
    rw [hψ, hψ1, map_one]
  have hf3 : (3 : ℕ) ≤ χ.conductor := by omega
  have hf1 : (1 : ℕ) ≤ χ.conductor := by omega
  have hq1 : (1 : ℕ) ≤ q := by omega
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hPrim := hPrimitive hGRH x χ.conductor χ.primitiveCharacter hx hf3 χ.primitiveCharacter_isPrimitive
  have hDiff := hImprimitiveDiff x q χ hx1
  have hAbsorb := hBudgetAbsorption x χ.conductor q hx hf1 hq1 hf_dvd
  have hTri :
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n‖ ≤
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n) -
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          ↑(ArithmeticFunction.vonMangoldt n) * χ.primitiveCharacter ↑n)‖ +
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
        ↑(ArithmeticFunction.vonMangoldt n) * χ.primitiveCharacter ↑n‖ := by
    simpa [sub_add_cancel] using
      norm_add_le
        ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n) -
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            ↑(ArithmeticFunction.vonMangoldt n) * χ.primitiveCharacter ↑n))
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          ↑(ArithmeticFunction.vonMangoldt n) * χ.primitiveCharacter ↑n)
  have hBudgetEq :
      √x * ((Real.log (q : ℝ) - Real.log (χ.conductor : ℝ)) * Real.log x / ((2 : ℝ) * Real.pi) +
        (1 / 2 : ℝ) * (Real.log (q : ℝ) - Real.log (χ.conductor : ℝ))) +
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log (χ.conductor : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (χ.conductor : ℝ)) =
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
    ring
  linarith
