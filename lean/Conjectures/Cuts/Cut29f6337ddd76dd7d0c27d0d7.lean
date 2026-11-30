import Mathlib

/-!
Decomposes the diagonal prime-sum Fourier lower bound on the square-root arc
band outside the cube-root wide arcs into two disjoint von Mangoldt pieces:
low-modulus outer-skirt annuli and new intermediate-denominator arcs.
Prime-to-von-Mangoldt L2 transfer adapted from
Conjectures.Goldbach.FrontierDeepMangoldtSwap; Farey separation scale from
Conjectures.Goldbach.SqrtArcSeparationScale; measurable indicator splitting from
Conjectures.Goldbach.SqrtBandOldNewShells.
-/

-- child 1 zh: 对任意 ε > 0 及充分大的偶数 n，在低模数（1 ≤ q ≤ Q₁(n)）外裙环带 H₁(n)/(qn) < |t - a/q| ≤ H₂(n)/(qn) 上，冯·曼戈尔特指数和平方的第 n 个傅里叶系数实部至少为 -ε n。
-- child 1 en: For every ε > 0 and all sufficiently large even n, the real part of the nth Fourier coefficient of the squared von Mangoldt exponential sum on the low-modulus outer-skirt annuli (1 ≤ q ≤ Q₁(n) with H₁(n)/(qn) < |t - a/q| ≤ H₂(n)/(qn)) is at least -ε n.
-- child 2 zh: 对任意 ε > 0 及充分大的偶数 n，在新中等分母（Q₁(n) < q ≤ Q₂(n)）平方根尺度弧 |t - a/q| ≤ H₂(n)/(qn) 上，冯·曼戈尔特指数和平方的第 n 个傅里叶系数实部至少为 -ε n。
-- child 2 en: For every ε > 0 and all sufficiently large even n, the real part of the nth Fourier coefficient of the squared von Mangoldt exponential sum on the intermediate-denominator square-root arcs (Q₁(n) < q ≤ Q₂(n) with |t - a/q| ≤ H₂(n)/(qn)) is at least -ε n.

theorem Conjectures.Cuts.Cut29f6337ddd76dd7d0c27d0d7
    (h₁ :
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let SΛ : ℕ → ℝ → ℂ := fun n t =>
        ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
      let fΛ : ℕ → ℝ → ℂ := fun n t => SΛ n t ^ 2 * E (-(n : ℝ) * t)
      let Q : ℕ → ℕ := fun n => Nat.log 2 (n + 2) ^ 2
      let Q₁ : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let Q₂ : ℕ → ℕ := fun n => ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊
      let H₁ : ℕ → ℕ := fun n => 256 * Q₁ n * Q n
      let H₂ : ℕ → ℕ := fun n => 256 * Q₂ n * Q n
      let oldSkirt : ℕ → Set ℝ := fun n =>
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
          (H₁ n : ℝ) / ((q : ℝ) * (n : ℝ)) < |t - (a : ℝ) / (q : ℝ)| ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(e * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..(1 : ℝ), (oldSkirt n).indicator (fΛ n) t).re)
    (h₂ :
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let SΛ : ℕ → ℝ → ℂ := fun n t =>
        ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
      let fΛ : ℕ → ℝ → ℂ := fun n t => SΛ n t ^ 2 * E (-(n : ℝ) * t)
      let Q : ℕ → ℕ := fun n => Nat.log 2 (n + 2) ^ 2
      let Q₁ : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let Q₂ : ℕ → ℕ := fun n => ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊
      let H₂ : ℕ → ℕ := fun n => 256 * Q₂ n * Q n
      let newDenom : ℕ → Set ℝ := fun n =>
        {t : ℝ | ∃ q a : ℕ, Q₁ n < q ∧ q ≤ Q₂ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(e * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..(1 : ℝ), (newDenom n).indicator (fΛ n) t).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  classical
  -- Part 1: Parseval, Cauchy-Schwarz, and prime-to-von-Mangoldt L2 transfer
  let phase (x : ℝ) : ℂ :=
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let poly (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * phase ((k : ℝ) * t)
  have continuous_poly (n : ℕ) (a : ℕ → ℝ) : Continuous (poly n a) := by
    dsimp only [poly, phase]
    fun_prop
  have parseval (n : ℕ) (a : ℕ → ℝ) :
      (∫ t in (0 : ℝ)..(1 : ℝ), ‖poly n a t‖ ^ 2) = ∑ k ∈ Finset.range (n + 1), a k ^ 2 := by
    have hstar_E : ∀ x : ℝ,
        star (phase x) = Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
      intro x
      dsimp only [phase]
      change (starRingEnd ℂ) (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hE_mul_star : ∀ (j k : ℕ) (t : ℝ),
        phase ((j : ℝ) * t) * star (phase ((k : ℝ) * t)) =
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      intro j k t
      rw [hstar_E]
      dsimp only [phase]
      rw [← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
        Int.cast_sub, Int.cast_natCast]
      ring
    have hint_exp : ∀ m : ℤ,
        intervalIntegral
          (fun t : ℝ => Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
          (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        set c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        have hc : c ≠ 0 := by
          dsimp only [c]
          have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
          have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero hm0 (mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero)
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
            have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
            simpa using h0
          have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
              (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
          have h3 := h2.div_const c
          simpa [mul_div_cancel_right₀ _ hc] using h3
        have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
        have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
          rw [Complex.ofReal_one, mul_one]
          exact Complex.exp_int_mul_two_pi_mul_I m
        have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
          rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        rw [hexp1, hexp0, sub_self]
    have hpoint : ∀ t : ℝ,
        ((‖poly n a t‖ ^ 2 : ℝ) : ℂ) =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            ((a j : ℂ) * (a k : ℂ)) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      intro t
      have hns : ((‖poly n a t‖ ^ 2 : ℝ) : ℂ) = poly n a t * star (poly n a t) := by
        have h0 := Complex.mul_conj (poly n a t)
        rw [Complex.normSq_eq_norm_sq] at h0
        exact h0.symm
      rw [hns]
      dsimp only [poly]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      rw [show (a j : ℂ) * phase ((j : ℝ) * t) * ((a k : ℂ) * star (phase ((k : ℝ) * t))) =
        ((a j : ℂ) * (a k : ℂ)) * (phase ((j : ℝ) * t) * star (phase ((k : ℝ) * t))) by ring]
      rw [hE_mul_star j k t]
    have hparseval_complex :
        ((intervalIntegral (fun t => ‖poly n a t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume : ℝ) : ℂ) =
          ∑ k ∈ Finset.range (n + 1), ((a k : ℂ) * (a k : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      calc
        intervalIntegral (fun t => ((‖poly n a t‖ ^ 2 : ℝ) : ℂ)) (0 : ℝ) 1 MeasureTheory.volume
          = intervalIntegral
              (fun t => ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
                ((a j : ℂ) * (a k : ℂ)) *
                  Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
              (0 : ℝ) 1 MeasureTheory.volume := intervalIntegral.integral_congr fun t _ => hpoint t
        _ = ∑ j ∈ Finset.range (n + 1),
              intervalIntegral
                (fun t => ∑ k ∈ Finset.range (n + 1),
                  ((a j : ℂ) * (a k : ℂ)) *
                    Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
                (0 : ℝ) 1 MeasureTheory.volume := by
            refine intervalIntegral.integral_finsetSum fun j _ => ?_
            exact Continuous.intervalIntegrable (by fun_prop) 0 1
        _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              intervalIntegral
                (fun t => ((a j : ℂ) * (a k : ℂ)) *
                  Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
                (0 : ℝ) 1 MeasureTheory.volume := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine intervalIntegral.integral_finsetSum fun k _ => ?_
            exact Continuous.intervalIntegrable (by fun_prop) 0 1
        _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              ((a j : ℂ) * (a k : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [intervalIntegral.integral_const_mul, hint_exp ((j : ℤ) - (k : ℤ))]
        _ = ∑ j ∈ Finset.range (n + 1), ((a j : ℂ) * (a j : ℂ)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
              simp [hne]
            · intro hj'
              exact (hj' hj).elim
    have hre := congrArg Complex.re hparseval_complex
    rw [Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have cauchy_on_unit {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
      (∫ t in (0 : ℝ)..(1 : ℝ), ‖f t‖ * ‖g t‖) ≤
        Real.sqrt (∫ t in (0 : ℝ)..(1 : ℝ), ‖f t‖ ^ 2) *
          Real.sqrt (∫ t in (0 : ℝ)..(1 : ℝ), ‖g t‖ ^ 2) := by
    let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hmem {v : ℝ → ℂ} (hv : Continuous v) : MeasureTheory.MemLp v (ENNReal.ofReal 2) μ := by
      have hs : MeasureTheory.Integrable (fun x => ‖v x‖ ^ 2) μ :=
        ((hv.norm.pow 2).intervalIntegrable 0 1).1
      simpa using (MeasureTheory.memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2 hs
    have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hmem hf) (hmem hg)
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two, μ] using h
  let masked (A : Set ℝ) (n : ℕ) (a : ℕ → ℝ) : ℂ :=
    ∫ t in (0 : ℝ)..(1 : ℝ), A.indicator (fun u => poly n a u ^ 2 * phase (-(n : ℝ) * u)) t
  have swap_masked (A : Set ℝ) (hA : MeasurableSet A) (n : ℕ) (a b : ℕ → ℝ) :
      ‖masked A n a - masked A n b‖ ≤
        Real.sqrt (∑ k ∈ Finset.range (n + 1), (a k - b k) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (n + 1), (a k + b k) ^ 2) := by
    let d := fun k => a k - b k
    let s := fun k => a k + b k
    have hd (t : ℝ) : poly n d t = poly n a t - poly n b t := by
      simp [poly, d, sub_mul, Finset.sum_sub_distrib]
    have hs (t : ℝ) : poly n s t = poly n a t + poly n b t := by
      simp [poly, s, add_mul, Finset.sum_add_distrib]
    have cont (u : ℕ → ℝ) : Continuous (fun t => poly n u t ^ 2 * phase (-(n : ℝ) * t)) := by
      have hp := continuous_poly n u
      dsimp only [phase]
      fun_prop
    have integ (u : ℕ → ℝ) :
        IntervalIntegrable (A.indicator (fun t => poly n u t ^ 2 * phase (-(n : ℝ) * t)))
          MeasureTheory.volume 0 1 := by
      have hi := (cont u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
      exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
    have norm_bound :
        ‖masked A n a - masked A n b‖ ≤
          ∫ t in (0 : ℝ)..(1 : ℝ), ‖poly n d t‖ * ‖poly n s t‖ := by
      dsimp only [masked]
      rw [← intervalIntegral.integral_sub (integ a) (integ b)]
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
        (((continuous_poly n d).norm.mul (continuous_poly n s).norm).intervalIntegrable 0 1)
      filter_upwards with t _
      by_cases ht : t ∈ A
      · simp only [Set.indicator_of_mem ht]
        rw [show poly n a t ^ 2 * phase (-(n : ℝ) * t) - poly n b t ^ 2 * phase (-(n : ℝ) * t) =
            (poly n d t * poly n s t) * phase (-(n : ℝ) * t) by rw [hd, hs]; ring]
        simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
      · simp [Set.indicator_of_notMem ht, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    have bound := norm_bound.trans (cauchy_on_unit (continuous_poly n d) (continuous_poly n s))
    simpa only [parseval, d, s] using bound
  let weight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
  have weight_nonneg (k : ℕ) : 0 ≤ weight k := by
    dsimp only [weight]
    split <;> positivity
  have weight_le_mangoldt (k : ℕ) : weight k ≤ ArithmeticFunction.vonMangoldt k := by
    by_cases hp : Nat.Prime k
    · simp [weight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [weight, hp]
  have mangoldt_le_log_of_mem {k n : ℕ} (hk : k ∈ Finset.range (n + 1)) :
      ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    by_cases hk0 : k = 0
    · simpa [hk0] using Real.log_natCast_nonneg n
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0)
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have swap_diff_energy (n : ℕ) (hn : 2 ≤ n) :
      (∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k - weight k) ^ 2) ≤
        2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    let R (k : ℕ) := ArithmeticFunction.vonMangoldt k - weight k
    have htotal : (∑ k ∈ Finset.range (n + 1), R k) = Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
      simp only [R, weight, Finset.sum_sub_distrib, Chebyshev.psi_eq_sum_Icc,
        Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      (∑ k ∈ Finset.range (n + 1), R k ^ 2) ≤
          ∑ k ∈ Finset.range (n + 1), R k * Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (weight_le_mangoldt k))
        exact (sub_le_self _ (weight_nonneg k)).trans (mangoldt_le_log_of_mem hk)
      _ = (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) := by
        rw [← Finset.sum_mul, htotal]
      _ ≤ (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le hn') (Real.log_natCast_nonneg n)
      _ = 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  have swap_sum_energy (n : ℕ) (hn : 2 ≤ n) :
      (∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k + weight k) ^ 2) ≤
        8 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (2 * Real.log (n : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        apply pow_le_pow_left₀ (add_nonneg ArithmeticFunction.vonMangoldt_nonneg (weight_nonneg k))
        linarith [weight_le_mangoldt k, mangoldt_le_log_of_mem hk]
      _ = ((n : ℝ) + 1) * (2 * Real.log (n : ℝ)) ^ 2 := by simp
      _ ≤ (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 8 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  have swap_eventually (e : ℝ) (he : 0 < e) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        2 ≤ n ∧ Real.sqrt (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2) *
          Real.sqrt (8 * (n : ℝ) * Real.log (n : ℝ) ^ 2) ≤ e * (n : ℝ) := by
    refine ⟨max 2 ⌈(1024 / e) ^ (8 : ℕ)⌉₊, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hceil : ⌈(1024 / e) ^ (8 : ℕ)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨hn2, ?_⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    let z : ℝ := (n : ℝ) ^ (1 / 8 : ℝ)
    have hz : 0 ≤ z := Real.rpow_nonneg hn0 _
    have hz8 : z ^ 8 = (n : ℝ) := by
      dsimp only [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    have hz4 : z ^ 4 = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      dsimp only [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    have hpow8 : (1024 / e) ^ (8 : ℕ) ≤ z ^ 8 := by
      rw [hz8]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h1024div : 1024 / e ≤ z :=
      le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hz hpow8
    have h1024 : 1024 ≤ e * z := by
      have h0 := (div_le_iff₀ he).mp h1024div
      linarith
    have hlog1 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h0 := Real.log_le_rpow_div hn0 (by norm_num : (0 : ℝ) < 1 / 16)
      linarith
    have hlog2 : Real.log (n : ℝ) ^ 2 ≤ 256 * z := by
      have hsq : Real.log (n : ℝ) ^ 2 ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog1 2
      have hr16 : ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = z := by
        dsimp only [z]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
        norm_num
      calc Real.log (n : ℝ) ^ 2 ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := hsq
        _ = 256 * ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by ring
        _ = 256 * z := by rw [hr16]
    calc
      Real.sqrt (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 2) *
          Real.sqrt (8 * (n : ℝ) * Real.log (n : ℝ) ^ 2)
        = 4 * z ^ 6 * Real.log (n : ℝ) ^ 2 := by
          rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
          rw [← hz4, ← hz8]
          ring
      _ ≤ 4 * z ^ 6 * (256 * z) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 1024 * z ^ 7 := by ring
      _ ≤ (e * z) * z ^ 7 := mul_le_mul_of_nonneg_right h1024 (by positivity)
      _ = e * (n : ℝ) := by
          calc (e * z) * z ^ 7 = e * z ^ 8 := by ring
            _ = e * (n : ℝ) := by rw [hz8]

  -- Part 2: Scale separation and Farey arc disjointness for n ≥ 2 ^ 200
  have pow_mono_real {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k :=
    pow_le_pow_left₀ ha hab k
  have pow24_step (L : ℕ) (hL : 200 ≤ L) :
      ((L + 1 : ℕ) : ℝ) ^ 24 ≤ 2 * (L : ℝ) ^ 24 := by
    have hLr : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : ((L + 1 : ℕ) : ℝ) ≤ (201 / 200 : ℝ) * (L : ℝ) := by
      push_cast
      nlinarith
    have h2 : ((L + 1 : ℕ) : ℝ) ^ 24 ≤ ((201 / 200 : ℝ) * (L : ℝ)) ^ 24 :=
      pow_mono_real (by positivity) h1 24
    rw [mul_pow] at h2
    have h3 : (201 / 200 : ℝ) ^ 24 ≤ 2 := by norm_num
    calc ((L + 1 : ℕ) : ℝ) ^ 24 ≤ (201 / 200 : ℝ) ^ 24 * (L : ℝ) ^ 24 := h2
      _ ≤ 2 * (L : ℝ) ^ 24 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have key_aux : ∀ k : ℕ, 64 * ((200 + k : ℕ) : ℝ) ^ 24 ≤ (2 : ℝ) ^ ((200 + k : ℕ) - 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hL : (200 : ℕ) ≤ 200 + k := by omega
      have hstep := pow24_step (200 + k) hL
      have hrw : (200 + (k + 1) : ℕ) = (200 + k) + 1 := by omega
      rw [hrw]
      calc 64 * (((200 + k) + 1 : ℕ) : ℝ) ^ 24 ≤ 64 * (2 * ((200 + k : ℕ) : ℝ) ^ 24) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 2 * (64 * ((200 + k : ℕ) : ℝ) ^ 24) := by ring
        _ ≤ 2 * (2 : ℝ) ^ ((200 + k : ℕ) - 1) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ) ^ (((200 + k) + 1 : ℕ) - 1) := by
            calc 2 * (2 : ℝ) ^ ((200 + k : ℕ) - 1) = (2 : ℝ) ^ (((200 + k : ℕ) - 1) + 1) := by
                  rw [pow_succ]; ring
              _ = (2 : ℝ) ^ (((200 + k) + 1 : ℕ) - 1) := by congr 1; omega
  have sep_scale (n : ℕ) (hn : 2 ^ 200 ≤ n) :
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊ ∧
        2 * (256 * ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊ * Nat.log 2 (n + 2) ^ 2) *
          ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊ < n := by
    set L := Nat.log 2 (n + 2)
    set m := ⌊Real.sqrt (n : ℝ) / (L : ℝ) ^ 4⌋₊
    have hp200 : (0 : ℕ) < 2 ^ 200 := by positivity
    have hn0 : 0 < n := lt_of_lt_of_le hp200 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hn2 : (2 : ℕ) ^ 200 ≤ n + 2 := by omega
    have hL200 : 200 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn2
    have hL200r : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL200
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    have hpow : (2 : ℕ) ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hkey : 64 * (L : ℝ) ^ 24 ≤ (2 : ℝ) ^ (L - 1) := by
      have h0 := key_aux (L - 200)
      rwa [Nat.add_sub_of_le hL200] at h0
    have h2L : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      have h0 : (L - 1) + 1 = L := by omega
      conv_lhs => rw [← h0]
      rw [pow_succ]
      ring
    have hcastL : ((2 : ℕ) ^ L : ℝ) = (2 : ℝ) ^ L := by push_cast; ring
    have hlow : 128 * (L : ℝ) ^ 24 ≤ (n : ℝ) + 2 := by
      have h1 : (128 : ℝ) * (L : ℝ) ^ 24 ≤ (2 : ℝ) ^ L := by
        rw [h2L]; linarith
      have h2 : ((2 : ℕ) ^ L : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hpow
      rw [hcastL] at h2
      linarith
    have h64 : (2 : ℝ) ≤ 64 * (L : ℝ) ^ 24 := by
      have h1 : (200 : ℝ) ^ 24 ≤ (L : ℝ) ^ 24 := pow_mono_real (by norm_num) hL200r 24
      have h2 : (1 : ℝ) ≤ (200 : ℝ) ^ 24 := by norm_num
      linarith
    have hnreal : (64 : ℝ) * (L : ℝ) ^ 24 ≤ (n : ℝ) := by linarith
    have h64r : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)),
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hL24 : ((L : ℝ) ^ 24) ^ (1 / 6 : ℝ) = (L : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (L : ℝ)),
        show ((24 : ℕ) : ℝ) * (1 / 6 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hroot : 2 * (L : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : (64 * (L : ℝ) ^ 24) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hnreal (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), h64r, hL24] at h1
      exact h1
    have hn13 : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.one_rpow]
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
      congr 1
      norm_num
    have hmain : (n : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ Real.sqrt (n : ℝ) / (L : ℝ) ^ 4 := by
      rw [hsqrt, le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 4)]
      have hA : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
      have hL4 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
      have key1 : (L : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ 4 := by
        calc (L : ℝ) ^ 4 = 1 * (L : ℝ) ^ 4 := by ring
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hn13 hL4
      have key2 : (n : ℝ) ^ (1 / 3 : ℝ) * (2 * (L : ℝ) ^ 4) ≤
          (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot hA
      calc ((n : ℝ) ^ (1 / 3 : ℝ) + 1) * (L : ℝ) ^ 4
          = (n : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ 4 + (L : ℝ) ^ 4 := by ring
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ 4 + (n : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ 4 := by
            linarith [key1]
        _ = (n : ℝ) ^ (1 / 3 : ℝ) * (2 * (L : ℝ) ^ 4) := by ring
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := key2
    have hfloor1 : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < m := by
      have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
      have h2 : Real.sqrt (n : ℝ) / (L : ℝ) ^ 4 < ((m : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / (L : ℝ) ^ 4)
      have h3 : ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) < ((m : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have hbound : 512 * (m : ℝ) ^ 2 * (L : ℝ) ^ 2 < (n : ℝ) := by
      have hmle : (m : ℝ) ≤ Real.sqrt (n : ℝ) / (L : ℝ) ^ 4 := Nat.floor_le (by positivity)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hm2 : (m : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) / (L : ℝ) ^ 4) ^ 2 := by
        have hx := mul_self_le_mul_self hm0 hmle
        simpa [pow_two] using hx
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hL6 : (512 : ℝ) < (L : ℝ) ^ 6 := by
        have h1 : (200 : ℝ) ^ 6 ≤ (L : ℝ) ^ 6 := pow_mono_real (by norm_num) hL200r 6
        have h2 : (512 : ℝ) < (200 : ℝ) ^ 6 := by norm_num
        linarith
      calc 512 * (m : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
            512 * ((Real.sqrt (n : ℝ) / (L : ℝ) ^ 4) ^ 2) * (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity)
        _ = 512 * (n : ℝ) / (L : ℝ) ^ 6 := by
            rw [div_pow, hsq]
            field_simp [hLne]
        _ < (n : ℝ) := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 6)]
            have h3 := mul_lt_mul_of_pos_right hL6 hnpos
            linarith
    have hfloor2 : 2 * (256 * m * L ^ 2) * m < n := by
      have hcast : ((2 * (256 * m * L ^ 2) * m : ℕ) : ℝ) = 512 * (m : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
        push_cast
        ring
      have h1 : ((2 * (256 * m * L ^ 2) * m : ℕ) : ℝ) < (n : ℝ) := by
        rw [hcast]; exact hbound
      exact_mod_cast h1
    exact ⟨hfloor1, hfloor2⟩

  have q2_arc_unique {n H₂ Q₂ q a r b : ℕ} {t : ℝ}
      (hn0 : 0 < n) (hsep : 2 * H₂ * Q₂ < n)
      (hq1 : 1 ≤ q) (hqQ : q ≤ Q₂) (hcop_a : Nat.Coprime a q)
      (hta : |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ : ℝ) / ((q : ℝ) * (n : ℝ)))
      (hr1 : 1 ≤ r) (hrQ : r ≤ Q₂) (hcop_b : Nat.Coprime b r)
      (htb : |t - (b : ℝ) / (r : ℝ)| ≤ (H₂ : ℝ) / ((r : ℝ) * (n : ℝ))) :
      q = r ∧ a = b := by
    have har_eq : a * r = b * q := by
      by_contra hne
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      have hscale : (0 : ℝ) < (q : ℝ) * (r : ℝ) * (n : ℝ) := by positivity
      have htri : |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| ≤
          (H₂ : ℝ) / ((q : ℝ) * (n : ℝ)) + (H₂ : ℝ) / ((r : ℝ) * (n : ℝ)) := by
        rw [show (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) =
          ((a : ℝ) / (q : ℝ) - t) + (t - (b : ℝ) / (r : ℝ)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm]
        exact add_le_add hta htb
      have hmul := mul_le_mul_of_nonneg_right htri hscale.le
      have hlhs : |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| * ((q : ℝ) * (r : ℝ) * (n : ℝ)) =
          |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| * (n : ℝ) := by
        have hsub : (a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ) =
            ((a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)) / ((q : ℝ) * (r : ℝ)) := by
          field_simp [hq_pos.ne', hr_pos.ne']
        rw [hsub, abs_div, abs_of_pos (mul_pos hq_pos hr_pos)]
        field_simp [hq_pos.ne', hr_pos.ne']
      have hrhs : ((H₂ : ℝ) / ((q : ℝ) * (n : ℝ)) + (H₂ : ℝ) / ((r : ℝ) * (n : ℝ))) *
          ((q : ℝ) * (r : ℝ) * (n : ℝ)) = (H₂ : ℝ) * ((r : ℝ) + (q : ℝ)) := by
        field_simp [hq_pos.ne', hr_pos.ne', hn_pos.ne']
      rw [hlhs, hrhs] at hmul
      have hgap1 : (1 : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : a * r + 1 ≤ b * q := hlt
          have h1r : (a : ℝ) * (r : ℝ) + 1 ≤ (b : ℝ) * (q : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have h1 : b * q + 1 ≤ a * r := hgt
          have h1r : (b : ℝ) * (q : ℝ) + 1 ≤ (a : ℝ) * (r : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hlow_n : (n : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| * (n : ℝ) := by
        nlinarith
      have hqQr : (q : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hqQ
      have hrQr : (r : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hrQ
      have hH0 : (0 : ℝ) ≤ (H₂ : ℝ) := Nat.cast_nonneg H₂
      have hup : (H₂ : ℝ) * ((r : ℝ) + (q : ℝ)) ≤ 2 * (H₂ : ℝ) * (Q₂ : ℝ) := by
        nlinarith
      have hsepr : 2 * (H₂ : ℝ) * (Q₂ : ℝ) < (n : ℝ) := by exact_mod_cast hsep
      linarith
    have hdq : q ∣ a * r := har_eq ▸ Nat.dvd_mul_left q b
    have hdr : r ∣ b * q := har_eq.symm ▸ Nat.dvd_mul_left r a
    have hqr : q = r := Nat.dvd_antisymm
      (hcop_a.symm.dvd_of_dvd_mul_left hdq)
      (hcop_b.symm.dvd_of_dvd_mul_left hdr)
    refine ⟨hqr, ?_⟩
    subst hqr
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) har_eq

  -- Part 3: Measurability and assembly on the frozen target statement
  intro x1 x2 x3 x4 x5 x6 x7 x8 ε hε
  let Λ : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k
  let fΛ (n : ℕ) (t : ℝ) : ℂ := poly n Λ t ^ 2 * phase (-(n : ℝ) * t)
  let Q (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2
  let Q₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let Q₂ (n : ℕ) : ℕ := ⌊Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4⌋₊
  let H₁ (n : ℕ) : ℕ := 256 * Q₁ n * Q n
  let H₂ (n : ℕ) : ℕ := 256 * Q₂ n * Q n
  let oldSkirt (n : ℕ) : Set ℝ :=
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      (H₁ n : ℝ) / ((q : ℝ) * (n : ℝ)) < |t - (a : ℝ) / (q : ℝ)| ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}
  let newDenom (n : ℕ) : Set ℝ :=
    {t : ℝ | ∃ q a : ℕ, Q₁ n < q ∧ q ≤ Q₂ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}

  have hmeas_x5 (B n : ℕ) : MeasurableSet (x5 B n) := by
    let H := 256 * B * Nat.log 2 (n + 2) ^ 2
    let c (q a : ℕ) : Set ℝ :=
      if 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q then
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (H : ℝ) / ((q : ℝ) * (n : ℝ))}
      else ∅
    have heq : x5 B n = ⋃ q : ℕ, ⋃ a : ℕ, c q a := by
      ext t
      simp only [x5, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, ht⟩
        refine ⟨q, a, ?_⟩
        dsimp only [c, H]
        rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
        exact ht
      · rintro ⟨q, a, ht⟩
        dsimp only [c, H] at ht
        split_ifs at ht with hc
        · exact ⟨q, a, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ht⟩
        · exact False.elim ht
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    dsimp only [c]
    split_ifs
    · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · exact MeasurableSet.empty

  have hmeas_old (n : ℕ) : MeasurableSet (oldSkirt n) := by
    let c (q a : ℕ) : Set ℝ :=
      if 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q then
        {t : ℝ | (H₁ n : ℝ) / ((q : ℝ) * (n : ℝ)) < |t - (a : ℝ) / (q : ℝ)|} ∩
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}
      else ∅
    have heq : oldSkirt n = ⋃ q : ℕ, ⋃ a : ℕ, c q a := by
      ext t
      simp only [oldSkirt, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, hlt, hle⟩
        refine ⟨q, a, ?_⟩
        dsimp only [c]
        rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
        exact ⟨hlt, hle⟩
      · rintro ⟨q, a, ht⟩
        dsimp only [c] at ht
        split_ifs at ht with hc
        · exact ⟨q, a, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ht.1, ht.2⟩
        · exact False.elim ht
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    dsimp only [c]
    split_ifs
    · exact (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet.inter
        (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · exact MeasurableSet.empty

  have hmeas_new (n : ℕ) : MeasurableSet (newDenom n) := by
    let c (q a : ℕ) : Set ℝ :=
      if Q₁ n < q ∧ q ≤ Q₂ n ∧ a ≤ q ∧ Nat.Coprime a q then
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (H₂ n : ℝ) / ((q : ℝ) * (n : ℝ))}
      else ∅
    have heq : newDenom n = ⋃ q : ℕ, ⋃ a : ℕ, c q a := by
      ext t
      simp only [newDenom, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, hle⟩
        refine ⟨q, a, ?_⟩
        dsimp only [c]
        rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
        exact hle
      · rintro ⟨q, a, ht⟩
        dsimp only [c] at ht
        split_ifs at ht with hc
        · exact ⟨q, a, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ht⟩
        · exact False.elim ht
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    dsimp only [c]
    split_ifs
    · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · exact MeasurableSet.empty

  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨N₀, hN₀⟩ := swap_eventually (ε / 3) he3
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 3) he3
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 3) he3
  refine ⟨max (2 ^ 200) (max N₀ (max N₁ N₂)), ?_⟩
  intro n hn hEven
  have hn200 : 2 ^ 200 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₁ : N₁ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn

  obtain ⟨hn2, hswap_small⟩ := hN₀ n hnN₀
  obtain ⟨hQ12_lt, hsep⟩ := sep_scale n hn200
  have hn0 : 0 < n := by omega
  have hQ12 : Q₁ n ≤ Q₂ n := hQ12_lt.le
  have hH12 : H₁ n ≤ H₂ n := by
    dsimp only [H₁, H₂]
    gcongr

  -- Partition x7 n \ x6 n into oldSkirt n and newDenom n
  have hdisj : Disjoint (oldSkirt n) (newDenom n) := by
    rw [Set.disjoint_left]
    intro t htOld htNew
    rcases htOld with ⟨q, a, hq1, hqQ1, _, hcopa, _, hta⟩
    rcases htNew with ⟨r, b, hrQ1, hrQ2, _, hcopb, htb⟩
    have hr1 : 1 ≤ r := by omega
    have hqr := (q2_arc_unique hn0 hsep hq1 (hqQ1.trans hQ12) hcopa hta hr1 hrQ2 hcopb htb).1
    omega

  have hpart : x7 n \ x6 n = oldSkirt n ∪ newDenom n := by
    ext t
    constructor
    · rintro ⟨ht7, ht6⟩
      rcases ht7 with ⟨q, a, hq1, hqQ2, haq, hcop, hta⟩
      by_cases hqQ1 : q ≤ Q₁ n
      · left
        have hgt : (H₁ n : ℝ) / ((q : ℝ) * (n : ℝ)) < |t - (a : ℝ) / (q : ℝ)| := by
          by_contra hnot
          apply ht6
          exact ⟨q, a, hq1, hqQ1, haq, hcop, le_of_not_gt hnot⟩
        exact ⟨q, a, hq1, hqQ1, haq, hcop, hgt, hta⟩
      · right
        exact ⟨q, a, lt_of_not_ge hqQ1, hqQ2, haq, hcop, hta⟩
    · rintro (htOld | htNew)
      · rcases htOld with ⟨q, a, hq1, hqQ1, haq, hcop, hgt, hta⟩
        refine ⟨⟨q, a, hq1, hqQ1.trans hQ12, haq, hcop, hta⟩, ?_⟩
        rintro ⟨r, b, hr1, hrQ1, _, hcopb, htb1⟩
        have htb2 : |t - (b : ℝ) / (r : ℝ)| ≤ (H₂ n : ℝ) / ((r : ℝ) * (n : ℝ)) :=
          htb1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hH12) (by positivity))
        obtain ⟨hqr, hab⟩ :=
          q2_arc_unique hn0 hsep hq1 (hqQ1.trans hQ12) hcop hta hr1 (hrQ1.trans hQ12) hcopb htb2
        subst hqr
        subst hab
        exact (not_lt_of_ge htb1) hgt
      · rcases htNew with ⟨q, a, hqQ1, hqQ2, haq, hcop, hta⟩
        have hq1 : 1 ≤ q := by omega
        refine ⟨⟨q, a, hq1, hqQ2, haq, hcop, hta⟩, ?_⟩
        rintro ⟨r, b, hr1, hrQ1, _, hcopb, htb1⟩
        have htb2 : |t - (b : ℝ) / (r : ℝ)| ≤ (H₂ n : ℝ) / ((r : ℝ) * (n : ℝ)) :=
          htb1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hH12) (by positivity))
        have hqr :=
          (q2_arc_unique hn0 hsep hq1 hqQ2 hcop hta hr1 (hrQ1.trans hQ12) hcopb htb2).1
        subst hqr
        exact (not_lt_of_ge hrQ1) hqQ1

  -- Split the von Mangoldt integral across the disjoint partition
  have hcont_fΛ : Continuous (fΛ n) := by
    have hp := continuous_poly n Λ
    dsimp only [fΛ, phase]
    fun_prop
  have hfΛ_int := hcont_fΛ.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hint_old : IntervalIntegrable ((oldSkirt n).indicator (fΛ n)) MeasureTheory.volume 0 1 :=
    ⟨hfΛ_int.1.indicator (hmeas_old n), hfΛ_int.2.indicator (hmeas_old n)⟩
  have hint_new : IntervalIntegrable ((newDenom n).indicator (fΛ n)) MeasureTheory.volume 0 1 :=
    ⟨hfΛ_int.1.indicator (hmeas_new n), hfΛ_int.2.indicator (hmeas_new n)⟩
  have hind_split : (x7 n \ x6 n).indicator (fΛ n) =
      fun t => (oldSkirt n).indicator (fΛ n) t + (newDenom n).indicator (fΛ n) t := by
    rw [hpart]
    funext t
    by_cases hA : t ∈ oldSkirt n
    · have hB : t ∉ newDenom n := Set.disjoint_left.mp hdisj hA
      simp [Set.indicator, hA, hB]
    · by_cases hB : t ∈ newDenom n <;> simp [Set.indicator, hA, hB]
  have hint_eq : masked (x7 n \ x6 n) n Λ =
      (∫ t in (0 : ℝ)..(1 : ℝ), (oldSkirt n).indicator (fΛ n) t) +
        (∫ t in (0 : ℝ)..(1 : ℝ), (newDenom n).indicator (fΛ n) t) := by
    change (∫ t in (0 : ℝ)..(1 : ℝ), (x7 n \ x6 n).indicator (fΛ n) t) = _
    rw [hind_split, intervalIntegral.integral_add hint_old hint_new]

  -- Combine swap bound with the two child floors
  have hmeas_band : MeasurableSet (x7 n \ x6 n) :=
    (hmeas_x5 (Q₂ n) n).diff (hmeas_x5 (Q₁ n) n)
  have hswap_norm : ‖masked (x7 n \ x6 n) n Λ - masked (x7 n \ x6 n) n weight‖ ≤
      (ε / 3) * (n : ℝ) := by
    refine (swap_masked (x7 n \ x6 n) hmeas_band n Λ weight).trans ?_
    refine le_trans ?_ hswap_small
    exact mul_le_mul (Real.sqrt_le_sqrt (swap_diff_energy n hn2))
      (Real.sqrt_le_sqrt (swap_sum_energy n hn2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hre_diff : (masked (x7 n \ x6 n) n Λ).re - (masked (x7 n \ x6 n) n weight).re ≤
      (ε / 3) * (n : ℝ) := by
    have h0 := (abs_le.mp (Complex.abs_re_le_norm
      (masked (x7 n \ x6 n) n Λ - masked (x7 n \ x6 n) n weight))).2
    rw [Complex.sub_re] at h0
    linarith
  have hfloor1 : -((ε / 3) * (n : ℝ)) ≤
      (∫ t in (0 : ℝ)..(1 : ℝ), (oldSkirt n).indicator (fΛ n) t).re := hN₁ n hnN₁ hEven
  have hfloor2 : -((ε / 3) * (n : ℝ)) ≤
      (∫ t in (0 : ℝ)..(1 : ℝ), (newDenom n).indicator (fΛ n) t).re := hN₂ n hnN₂ hEven
  have hre_sum : (masked (x7 n \ x6 n) n Λ).re =
      (∫ t in (0 : ℝ)..(1 : ℝ), (oldSkirt n).indicator (fΛ n) t).re +
        (∫ t in (0 : ℝ)..(1 : ℝ), (newDenom n).indicator (fΛ n) t).re := by
    rw [hint_eq, Complex.add_re]
  have hgoal_eq : x8 (x7 n \ x6 n) n n = masked (x7 n \ x6 n) n weight := rfl
  rw [hgoal_eq]
  linarith
