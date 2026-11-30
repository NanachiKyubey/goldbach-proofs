import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

-- Cut of L-goldbach-cut-e7ca1fb8874d544a4dd69907 (root: L-goldbach-grimmelt-log-endpoint)
-- via Grimmelt's nonnegative-model circle method (arXiv:1910.05187v2, Sections 2 to 5).
-- The theorem below formalizes the sharpened short-interval Fourier L2 transfer
-- (Proposition 2.1 via a tent-kernel Parseval and AM-GM argument) together with the
-- truncated singular-series lower bound (Section 5 via GoldbachMajorArc.arithmetic_floor),
-- isolating the three independent analytic inputs:
-- (1) unconditional upper-bound sieve approximation to the explicit major-arc model (Section 4),
-- (2) short-scale prime minorant on (Y, 2Y] at polylog endpoint Y^(1/9) * (log Y)^B2 (Section 3, Lemma 5.1),
-- (3) long-scale prime minorant on [X-3Y, X-Y] at polylog endpoint X^(21/40) * (log X)^B1 (Harman Thm 10.8, Lemma 5.1).

-- child 1 zh: 非负筛模型对显式主弧模型的短弧 Fourier 逼近（Grimmelt 引理 4.2）：对任意整数 A ≥ 2，存在常数 C > 0 与阈值 Y₀，使对所有 Y ≥ Y₀，记 Q = ⌊(log Y)^A⌋ 与 M(n) = ∑_{1≤q≤Q} (μ(q)/φ(q)) ∑_{a<q, (a,q)=1} cos(2πan/q)，存在在 (Y, 2Y] 上非负的函数 T，使对所有 α ∈ ℝ，T - M 在 (Y, 2Y] 上的指数和平方在 [-Y^(-1/10), Y^(-1/10)] 上的积分不超过 C·Y/(log Y)^A。
-- child 1 en: Nonnegative sieve model approximation to the explicit major-arc model (Grimmelt Lemma 4.2): for every integer A >= 2 there exist C > 0 and Y0 such that for all Y >= Y0, with Q = floor((log Y)^A) and M(n) = sum_{1<=q<=Q} (mu(q)/phi(q)) sum_{a<q, coprime(a,q)} cos(2*pi*a*n/q), there is a function T nonnegative on (Y, 2Y] whose exponential sum difference with M on (Y, 2Y] has L2 integral over [alpha - Y^(-1/10), alpha + Y^(-1/10)] at most C * Y / (log Y)^A for every real alpha.
-- child 2 zh: 短尺度素数下界函数在 Y^(1/9)·(log Y)^B2 端点处对主弧模型的短弧 Fourier 逼近（Grimmelt 第 3 节与引理 5.1）：对任意整数 A ≥ 2，存在常数 B₂, c, C > 0 与阈值 Y₀，使对所有 Y ≥ Y₀，存在在 (Y, 2Y] 上以素数对数权为上界的函数 ν，使 ν - c·M 在 (Y, 2Y] 上的指数和平方在半径 (Y^(1/9)·(log Y)^B₂)^(-1) 的任意短弧上的积分不超过 C·Y/(log Y)^A。
-- child 2 en: Short-scale prime minorant Fourier approximation at the polylogarithmic endpoint Y^(1/9)*(log Y)^B2 (Grimmelt Section 3 and Lemma 5.1): for every integer A >= 2 there exist B2, c, C > 0 and Y0 such that for all Y >= Y0 there is a minorant nu of the logarithmic prime weight on (Y, 2Y] whose exponential sum difference with c*M on (Y, 2Y] has L2 integral over every arc of half-width 1 / (Y^(1/9) * (log Y)^B2) at most C * Y / (log Y)^A.
-- child 3 zh: 长尺度素数下界函数在 Y = ⌊X^(21/40)·(log X)^B1⌋ 处的一致 L2 界与有理相位等分布（BHP / Harman 定理 10.8 与 Grimmelt 引理 5.1）：存在固定指数 D ∈ ℕ，使对任意整数 A ≥ 2，存在 B₁, c, C > 0 与 X₀，使对所有 X ≥ X₀，记 Y = ⌊X^(21/40)·(log X)^B₁⌋ 与 Q = ⌊(log Y)^A⌋，存在 [X-3Y, X-Y] 上的素数对数权下界函数 ω，其 L2 平方和不超过 C·Y·(log X)^D，且对所有 1 ≤ q ≤ Q、与 q 互素的 a < q 及 n ∈ [X-Y, X]，指数和 ∑_{m∈(Y,2Y]} ω(n-m) e(-a(n-m)/q) 逼近 (μ(q)/φ(q))·c·Y 的误差不超过 c·Y/(12Q)。
-- child 3 en: Long-scale prime minorant at Y = floor(X^(21/40)*(log X)^B1) with fixed-exponent L2 bound and rational-phase equidistribution (BHP / Harman Theorem 10.8 and Grimmelt Lemma 5.1): there is a fixed D in N such that for every integer A >= 2 there exist B1, c, C > 0 and X0 such that for all X >= X0, with Y = floor(X^(21/40)*(log X)^B1) and Q = floor((log Y)^A), there is a minorant omega of the logarithmic prime weight on [X-3Y, X-Y] with squared L2 sum at most C * Y * (log X)^D and rational-phase exponential sums over m in (Y, 2Y] approximating (mu(q)/phi(q)) * c * Y within c * Y / (12 * Q) for all 1 <= q <= Q, coprime a < q, and n in [X-Y, X].

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cut234136eddf8c3d86b55aec51
    (h₁ : ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      let Q : ℕ := ⌊(Real.log (Y : ℝ)) ^ A⌋₊
      let M : ℕ → ℝ := fun n =>
        @Finset.sum ℕ ℝ _ (Finset.Icc (1 : ℕ) Q) fun q =>
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) *
            @Finset.sum ℕ ℝ _ ((Finset.range q).filter (fun a => Nat.Coprime a q)) fun a =>
              Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ))
      ∃ T : ℕ → ℝ, (∀ n ∈ Finset.Ioc Y (2 * Y), 0 ≤ T n) ∧
        ∀ α : ℝ,
          intervalIntegral
            (fun β => ‖@Finset.sum ℕ ℂ _ (Finset.Ioc Y (2 * Y)) fun n =>
              ((T n - M n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (α + β) * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ))
            (-(1 / (Y : ℝ) ^ (1 / 10 : ℝ))) (1 / (Y : ℝ) ^ (1 / 10 : ℝ)) MeasureTheory.volume
            ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A)
    (h₂ : ∀ A : ℕ, 2 ≤ A → ∃ B₂ c C : ℝ, 0 < B₂ ∧ 0 < c ∧ 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      let Q : ℕ := ⌊(Real.log (Y : ℝ)) ^ A⌋₊
      let M : ℕ → ℝ := fun n =>
        @Finset.sum ℕ ℝ _ (Finset.Icc (1 : ℕ) Q) fun q =>
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) *
            @Finset.sum ℕ ℝ _ ((Finset.range q).filter (fun a => Nat.Coprime a q)) fun a =>
              Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ))
      let r : ℝ := 1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂)
      ∃ ν : ℕ → ℝ,
        (∀ n ∈ Finset.Ioc Y (2 * Y), ν n ≤ if Nat.Prime n then Real.log (n : ℝ) else 0) ∧
        ∀ α : ℝ,
          intervalIntegral
            (fun β => ‖@Finset.sum ℕ ℂ _ (Finset.Ioc Y (2 * Y)) fun n =>
              ((ν n - c * M n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (α + β) * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ))
            (-r) r MeasureTheory.volume
            ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A)
    (h₃ : ∃ D : ℕ, ∀ A : ℕ, 2 ≤ A → ∃ B₁ c C : ℝ, 0 < B₁ ∧ 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let Y : ℕ := ⌊(X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁⌋₊
      let Q : ℕ := ⌊(Real.log (Y : ℝ)) ^ A⌋₊
      ∃ ω : ℕ → ℝ,
        (∀ k ∈ Finset.Icc (X - 3 * Y) (X - Y), ω k ≤ if Nat.Prime k then Real.log (k : ℝ) else 0) ∧
        (@Finset.sum ℕ ℝ _ (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (ω k) ^ (2 : ℕ))
          ≤ C * (Y : ℝ) * (Real.log (X : ℝ)) ^ D ∧
        ∀ q ∈ Finset.Icc (1 : ℕ) Q, ∀ a ∈ Finset.range q, Nat.Coprime a q →
          ∀ n ∈ Finset.Icc (X - Y) X,
            ‖(@Finset.sum ℕ ℂ _ (Finset.Ioc Y (2 * Y)) fun m =>
                (ω (n - m) : ℂ) * Complex.exp (((-(2 * Real.pi * (a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) -
              ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) * c * (Y : ℝ) : ℝ) : ℂ)‖
            ≤ c * (Y : ℝ) / (12 * (Q : ℝ))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → x9 ^ (2 : ℕ) ≤ x8 → (2 : ℕ) * x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x5 ≤ ↑x9 → ↑{x15 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x15 ∧ Even x15 ∧ ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}.card ≤ x6 * ↑x9 / Real.log ↑x8 ^ x1) := by
  classical
  -- Step 1: Complex additive character and elementary properties
  let e : ℝ → ℂ := fun u => Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
  have he_norm : ∀ u : ℝ, ‖e u‖ = 1 := fun u => by
    dsimp [e]
    exact Complex.norm_exp_ofReal_mul_I _
  have he_add : ∀ u v : ℝ, e (u + v) = e u * e v := fun u v => by
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_conj : ∀ u : ℝ, starRingEnd ℂ (e u) = e (-u) := fun u => by
    dsimp [e]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have he_re : ∀ u : ℝ, (e u).re = Real.cos (2 * Real.pi * u) := fun u => by
    dsimp [e]
    rw [Complex.exp_ofReal_mul_I_re]
  have he_im : ∀ u : ℝ, (e u).im = Real.sin (2 * Real.pi * u) := fun u => by
    dsimp [e]
    rw [Complex.exp_ofReal_mul_I_im]
  have he_add_int : ∀ (u : ℝ) (k : ℤ), e (u + (k : ℝ)) = e u := fun u k => by
    rw [he_add]
    have hk : e (k : ℝ) = 1 := by
      dsimp [e]
      have harg : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hk, mul_one]
  -- Step 2: Match GoldbachMajorArc.ram q 1 to ArithmeticFunction.moebius q
  have h_ram_one : ∀ q : ℕ, 1 ≤ q →
      Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram q 1 =
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    intro q
    induction q using Nat.recOnPrimeCoprime with
    | zero => intro h; omega
    | prime_pow p k hp =>
      intro _
      cases k with
      | zero =>
        simp [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram_one]
      | succ j =>
        rw [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram_primePower p j 1 hp]
        cases j with
        | zero =>
          have hndvd : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
          simp [hndvd, ArithmeticFunction.moebius_apply_prime hp]
        | succ m =>
          have hndvd1 : ¬ p ^ (m + 2) ∣ 1 := fun h =>
            hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega : m + 2 ≠ 0)).trans h))
          have hndvd2 : ¬ p ^ (m + 1) ∣ 1 := fun h =>
            hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega : m + 1 ≠ 0)).trans h))
          have hnsq : ¬ Squarefree (p ^ (m + 2)) := by
            intro hsq
            have h2 : p * p ∣ p ^ (m + 2) := by
              rw [← sq]
              exact pow_dvd_pow p (by omega : 2 ≤ m + 2)
            exact hp.not_isUnit (hsq p h2)
          simp [hndvd1, hndvd2, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    | coprime a b ha hb hcop iha ihb =>
      intro _
      rw [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram_mul
          (by omega) (by omega) hcop 1,
        iha (by omega), ihb (by omega),
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
  -- Step 3: Truncated singular series lower bound via GoldbachMajorArc.arithmetic_floor
  have h_series_floor : ∀ Q n : ℕ, 1 ≤ Q → Even n →
      (1 / 3 : ℝ) ≤ Finset.sum (Finset.Icc 1 Q) fun q =>
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 *
          Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) fun a =>
            Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) := by
    intro Q n hQ hn
    let W : ℕ → ℝ := fun q => if q ≤ Q then 1 else 0
    have hfl := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.arithmetic_floor
      (Q := Q) hn W
      (fun q => by dsimp [W]; split_ifs <;> norm_num)
      (fun i j _ hij => by
        dsimp [W]
        by_cases hj : j ≤ Q
        · have hi : i ≤ Q := hij.trans hj
          simp [hi, hj]
        · by_cases hi : i ≤ Q <;> simp [hi, hj])
      (fun q hq => by dsimp [W]; simp [not_le.mpr hq])
    have hW1 : W 1 / 3 = (1 / 3 : ℝ) := by dsimp [W]; simp [hQ]
    rw [hW1] at hfl
    refine hfl.trans_eq ?_
    apply Finset.sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hWq : W q = 1 := by dsimp [W]; simp [hqQ]
    rw [hWq, mul_one]
    unfold Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient
    rw [h_ram_one q hq1]
    have hcoef : ((((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2) =
        (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoef, Complex.re_ofReal_mul, Complex.conj_re]
    congr 1
    unfold Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  -- Step 4: Fourier orthogonality on [0, 1]
  have h_fourier_mode : ∀ m : ℤ,
      (∫ t in (0 : ℝ)..1, e ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
    intro m
    by_cases hm : m = 0
    · subst m
      simp [e]
    · let c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      have hc : c ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hm)
          (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      have heq : ∀ t : ℝ, e ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := fun t => by
        dsimp [e, c]
        congr 1
        push_cast
        ring
      simp_rw [heq]
      rw [integral_exp_mul_complex hc]
      have h1 : Complex.exp c = 1 := by
        rw [show c = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [c]]
        exact Complex.exp_int_mul_two_pi_mul_I m
      simp [hm, h1]
  -- Step 5: Shifted Parseval identity for finite exponential polynomials
  have h_parseval_shift : ∀ (N : ℕ) (c : ℕ → ℂ) (γ : ℝ),
      let P : ℝ → ℂ := fun α => Finset.sum (Finset.range N) (fun n => c n * e (α * (n : ℝ)))
      (∫ α in (0 : ℝ)..1, P α * starRingEnd ℂ (P (α - γ))) =
        Finset.sum (Finset.range N) (fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ) * e (γ * (n : ℝ))) := by
    intro N c γ P
    have hexpand : ∀ α : ℝ, P α * starRingEnd ℂ (P (α - γ)) =
        Finset.sum (Finset.range N) fun n =>
          Finset.sum (Finset.range N) fun m =>
            (c n * starRingEnd ℂ (c m) * e (γ * (m : ℝ))) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      dsimp [P]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_mul, he_conj]
      have hphase : e (α * (n : ℝ)) * e (-((α - γ) * (m : ℝ))) =
          e (γ * (m : ℝ)) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
        rw [← he_add, ← he_add]
        congr 1
        push_cast
        ring
      calc
        c n * e (α * (n : ℝ)) * (starRingEnd ℂ (c m) * e (-((α - γ) * (m : ℝ))))
            = c n * starRingEnd ℂ (c m) * (e (α * (n : ℝ)) * e (-((α - γ) * (m : ℝ)))) := by ring
        _ = c n * starRingEnd ℂ (c m) * (e (γ * (m : ℝ)) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) := by
            rw [hphase]
        _ = (c n * starRingEnd ℂ (c m) * e (γ * (m : ℝ))) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by ring
    simp_rw [hexpand]
    have hcont : ∀ n m : ℕ, Continuous (fun α : ℝ =>
        (c n * starRingEnd ℂ (c m) * e (γ * (m : ℝ))) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) := by
      intro n m
      dsimp [e]
      fun_prop
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (by have : Continuous (fun α : ℝ => Finset.sum (Finset.range N) (fun m =>
            (c n * starRingEnd ℂ (c m) * e (γ * (m : ℝ))) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))) := by
            dsimp [e]; fun_prop
          exact this.intervalIntegrable _ _))]
    apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum (fun m _ => (hcont n m).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, h_fourier_mode]
    rw [Finset.sum_eq_single n]
    · simp only [sub_self, ↓reduceIte, mul_one]
      have hmul : c n * starRingEnd ℂ (c n) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul]
    · intro m _ hmn
      have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hne]
    · intro hnot
      exact False.elim (hnot hn)
  -- Step 6: Tent kernel Fourier integral properties
  have h_tent_integral : ∀ (a : ℝ), 0 < a → ∀ r : ℤ,
      let I : ℝ := ∫ γ in (-a)..a, (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)
      (∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e ((r : ℝ) * γ)) = (I : ℂ) ∧
      0 ≤ I ∧
      (|(r : ℝ)| ≤ 1 / (2 * a) → 4 * a / Real.pi ^ 2 ≤ I) := by
    intro a ha r I
    have hcont_c : Continuous (fun γ : ℝ => (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) := by
      fun_prop
    have hcont_s : Continuous (fun γ : ℝ => (1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ)) := by
      fun_prop
    have hsin_zero : (∫ γ in (-a)..a, (1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ)) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun γ : ℝ => (1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ)) (a := -a) (b := a)
      have hodd : ∀ γ : ℝ, (1 - |-γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * (-γ)) =
          -((1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ)) := fun γ => by
        rw [abs_neg, mul_neg, Real.sin_neg]
        ring
      simp only [neg_neg] at hneg
      simp_rw [hodd, intervalIntegral.integral_neg] at hneg
      linarith
    have h_cx : (∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e ((r : ℝ) * γ)) = (I : ℂ) := by
      have hsplit : ∀ γ : ℝ, ((1 - |γ| / a : ℝ) : ℂ) * e ((r : ℝ) * γ) =
          (((1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) : ℝ) : ℂ) +
          (((1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ) : ℝ) : ℂ) * Complex.I := by
        intro γ
        dsimp [e]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have harg : 2 * Real.pi * ((r : ℝ) * γ) = 2 * Real.pi * (r : ℝ) * γ := by ring
        rw [harg]
        push_cast
        ring
      simp_rw [hsplit]
      have hint1 : IntervalIntegrable (fun γ : ℝ => (((1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) : ℝ) : ℂ))
          MeasureTheory.volume (-a) a :=
        (Complex.continuous_ofReal.comp hcont_c).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun γ : ℝ => (((1 - |γ| / a) * Real.sin (2 * Real.pi * (r : ℝ) * γ) : ℝ) : ℂ) * Complex.I)
          MeasureTheory.volume (-a) a :=
        ((Complex.continuous_ofReal.comp hcont_s).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero]
      simp [I]
    have hI_half : I = 2 * ∫ γ in (0 : ℝ)..a, (1 - γ / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) := by
      have hsplit0 : I = (∫ γ in (-a)..(0 : ℝ), (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) +
          (∫ γ in (0 : ℝ)..a, (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_c.intervalIntegrable _ _) (hcont_c.intervalIntegrable _ _)).symm
      have hleft : (∫ γ in (-a)..(0 : ℝ), (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) =
          ∫ γ in (0 : ℝ)..a, (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun γ : ℝ => (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) (a := -a) (b := 0)
        simp only [neg_zero, neg_neg] at hcomp
        have heven : ∀ γ : ℝ, (1 - |-γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * (-γ)) =
            (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) := fun γ => by
          rw [abs_neg, mul_neg, Real.cos_neg]
        simp_rw [heven] at hcomp
        exact hcomp
      have hpos_eq : (∫ γ in (0 : ℝ)..a, (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)) =
          ∫ γ in (0 : ℝ)..a, (1 - γ / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ) := by
        apply intervalIntegral.integral_congr
        intro γ hγ
        dsimp only
        rw [Set.uIcc_of_le ha.le] at hγ
        rw [abs_of_nonneg hγ.1]
      rw [hsplit0, hleft, hpos_eq]
      ring
    have hI_zero_val : r = 0 → I = a := by
      intro hr
      subst hr
      rw [hI_half]
      have h0 : ∀ γ : ℝ, (1 - γ / a) * Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * γ) = 1 - γ / a := fun γ => by
        simp
      simp_rw [h0]
      have hF : ∀ γ ∈ Set.uIcc (0 : ℝ) a,
          HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * a)) (1 - γ / a) γ := by
        intro γ _
        have h1 : HasDerivAt (fun x : ℝ => x) 1 γ := hasDerivAt_id γ
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * a)) (2 * γ / (2 * a)) γ := by
          simpa [pow_one] using (hasDerivAt_pow 2 γ).div_const (2 * a)
        convert h1.sub h2 using 1
        field_simp [ha.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.sub (continuous_id.div_const a)).intervalIntegrable _ _)]
      field_simp [ha.ne']
      ring
    have hI_nz_val : r ≠ 0 → I = Real.sin (Real.pi * (r : ℝ) * a) ^ 2 / (a * Real.pi ^ 2 * (r : ℝ) ^ 2) := by
      intro hr
      let w : ℝ := 2 * Real.pi * (r : ℝ)
      have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hr)
      rw [hI_half]
      let F : ℝ → ℝ := fun x => (1 - x / a) * Real.sin (w * x) / w - Real.cos (w * x) / (a * w ^ 2)
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F ((1 - x / a) * Real.cos (w * x)) x := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ => 1 - t / a) (-(1 / a)) x := by
          have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := (hasDerivAt_id x).div_const a
          convert h1.sub h2 using 1
          ring
        have hwx : HasDerivAt (fun t : ℝ => w * t) w x := by
          simpa using (hasDerivAt_id x).const_mul w
        have hsin : HasDerivAt (fun t : ℝ => Real.sin (w * t)) (Real.cos (w * x) * w) x :=
          (Real.hasDerivAt_sin (w * x)).comp x hwx
        have hcos : HasDerivAt (fun t : ℝ => Real.cos (w * t)) (-Real.sin (w * x) * w) x :=
          (Real.hasDerivAt_cos (w * x)).comp x hwx
        have hpart1 : HasDerivAt (fun t : ℝ => (1 - t / a) * Real.sin (w * t) / w)
            ((-(1 / a) * Real.sin (w * x) + (1 - x / a) * (Real.cos (w * x) * w)) / w) x :=
          (hd1.mul hsin).div_const w
        have hpart2 : HasDerivAt (fun t : ℝ => Real.cos (w * t) / (a * w ^ 2))
            ((-Real.sin (w * x) * w) / (a * w ^ 2)) x :=
          hcos.div_const (a * w ^ 2)
        convert hpart1.sub hpart2 using 1
        field_simp [ha.ne', hw]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub (continuous_id.div_const a)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
      dsimp [F]
      have hcos2 : Real.cos (w * a) = 1 - 2 * Real.sin (Real.pi * (r : ℝ) * a) ^ 2 := by
        have hwa : w * a = 2 * (Real.pi * (r : ℝ) * a) := by dsimp [w]; ring
        rw [hwa, Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (r : ℝ) * a)]
      rw [div_self ha.ne', sub_self, zero_mul, zero_div, zero_sub, zero_div, sub_zero, mul_zero,
        Real.sin_zero, Real.cos_zero, hcos2]
      dsimp [w]
      field_simp [ha.ne', Real.pi_ne_zero, (show (r : ℝ) ≠ 0 by exact_mod_cast hr)]
      ring
    refine ⟨h_cx, ?_, ?_⟩
    · by_cases hr : r = 0
      · rw [hI_zero_val hr]; exact ha.le
      · rw [hI_nz_val hr]; positivity
    · intro hrb
      by_cases hr : r = 0
      · rw [hI_zero_val hr, div_le_iff₀ (pow_pos Real.pi_pos 2)]
        have hpi : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [ha, hpi]
      · rw [hI_nz_val hr]
        let u : ℝ := Real.pi * |(r : ℝ)| * a
        have hu0 : 0 ≤ u := by dsimp [u]; positivity
        have hu1 : u ≤ Real.pi / 2 := by
          dsimp [u]
          have h1 : |(r : ℝ)| * a ≤ 1 / 2 := by
            have := mul_le_mul_of_nonneg_right hrb ha.le
            field_simp [ha.ne'] at this ⊢
            linarith
          nlinarith [Real.pi_pos]
        have hjordan : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hu1
        have hsin_abs : Real.sin (Real.pi * (r : ℝ) * a) ^ 2 = Real.sin u ^ 2 := by
          dsimp [u]
          rcases le_or_gt (0 : ℝ) (r : ℝ) with hrp | hrn
          · rw [abs_of_nonneg hrp]
          · rw [abs_of_neg hrn]
            have : Real.pi * -(r : ℝ) * a = -(Real.pi * (r : ℝ) * a) := by ring
            rw [this, Real.sin_neg, neg_sq]
        have hsq : (2 * |(r : ℝ)| * a) ^ 2 ≤ Real.sin u ^ 2 := by
          have hlhs : 2 / Real.pi * u = 2 * |(r : ℝ)| * a := by
            dsimp [u]
            field_simp [Real.pi_ne_zero]
          rw [hlhs] at hjordan
          exact pow_le_pow_left₀ (by positivity) hjordan 2
        rw [hsin_abs]
        have hr_pos : 0 < (r : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hr)
        have hden_pos : 0 < a * Real.pi ^ 2 * (r : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ (pow_pos Real.pi_pos 2) hden_pos]
        have hsq' : 4 * (r : ℝ) ^ 2 * a ^ 2 ≤ Real.sin u ^ 2 := by
          have : (2 * |(r : ℝ)| * a) ^ 2 = 4 * (r : ℝ) ^ 2 * a ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
          linarith
        nlinarith [pow_pos Real.pi_pos 2]
  -- Step 7: Short-interval Fourier L2 transfer (Grimmelt Proposition 2.1, sharpened via AM-GM)
  have h_short_parseval : ∀ (X Y H : ℕ) (f g : ℕ → ℝ) (M : ℝ),
      2 ≤ H → H < Y → 3 * Y < X → 0 ≤ M →
      (∀ α : ℝ,
        intervalIntegral
          (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
            (g m : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2)
          (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤ M) →
      (Finset.sum (Finset.Icc (X - H) X) fun n =>
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => f (n - m) * g m) ^ 2) ≤
      (Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
        (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (f k) ^ 2) * M := by
    intro X Y H f g M hH2 hHY h3YX hM hGbound
    let S₁ := Finset.Icc (X - 3 * Y) (X - Y)
    let S₂ := Finset.Ioc Y (2 * Y)
    let F : ℝ → ℂ := fun α => Finset.sum S₁ (fun k => (f k : ℂ) * e (α * (k : ℝ)))
    let G : ℝ → ℂ := fun α => Finset.sum S₂ (fun m => (g m : ℂ) * e (α * (m : ℝ)))
    let N : ℕ := X + Y + 1
    let c : ℕ → ℂ := fun n =>
      Finset.sum S₁ fun k => Finset.sum S₂ fun m => if k + m = n then ((f k * g m : ℝ) : ℂ) else 0
    have hFG_eq : ∀ α : ℝ, F α * G α = Finset.sum (Finset.range N) (fun n => c n * e (α * (n : ℝ))) := by
      intro α
      dsimp [F, G, c]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      trans Finset.sum S₁ (fun k => Finset.sum S₂ (fun m =>
        Finset.sum (Finset.range N) fun n =>
          (if k + m = n then ((f k * g m : ℝ) : ℂ) else 0) * e (α * (n : ℝ))))
      · apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro m hm
        have hkm : k + m ∈ Finset.range N := by
          have hk' := Finset.mem_Icc.mp hk
          have hm' := Finset.mem_Ioc.mp hm
          exact Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (k + m)]
        · simp only [↓reduceIte, Complex.ofReal_mul]
          have hph : e (α * ((k + m : ℕ) : ℝ)) = e (α * (k : ℝ)) * e (α * (m : ℝ)) := by
            rw [← he_add]; congr 1; push_cast; ring
          rw [hph]
          ring
        · intro n _ hne
          simp [Ne.symm hne]
        · intro hnot
          exact False.elim (hnot hkm)
      · trans Finset.sum S₁ (fun k => Finset.sum (Finset.range N) (fun n => Finset.sum S₂ (fun m =>
          (if k + m = n then ((f k * g m : ℝ) : ℂ) else 0) * e (α * (n : ℝ)))))
        · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
    have hc_val : ∀ n ∈ Finset.Icc (X - H) X,
        c n = ((Finset.sum S₂ (fun m => f (n - m) * g m) : ℝ) : ℂ) := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      dsimp [c]
      rw [Finset.sum_comm, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      have hsub : n - m ∈ S₁ := Finset.mem_Icc.mpr (by omega)
      rw [Finset.sum_eq_single (n - m)]
      · have heq : n - m + m = n := by omega
        simp [heq]
      · intro k _ hne
        have hne' : k + m ≠ n := by omega
        simp [hne']
      · intro hnot
        exact False.elim (hnot hsub)
    let a : ℝ := 1 / ((H : ℝ) + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    let n₀ : ℕ := X - H / 2
    let I : ℤ → ℝ := fun r => ∫ γ in (-a)..a, (1 - |γ| / a) * Real.cos (2 * Real.pi * (r : ℝ) * γ)
    have hlower : (4 * a / Real.pi ^ 2) *
        (Finset.sum (Finset.Icc (X - H) X) fun n =>
          (Finset.sum S₂ fun m => f (n - m) * g m) ^ 2) ≤
        Finset.sum (Finset.range N) (fun n => ‖c n‖ ^ 2 * I ((n : ℤ) - (n₀ : ℤ))) := by
      rw [Finset.mul_sum]
      have hsub : Finset.Icc (X - H) X ⊆ Finset.range N := fun n hn =>
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
      calc
        Finset.sum (Finset.Icc (X - H) X) (fun n => (4 * a / Real.pi ^ 2) * (Finset.sum S₂ fun m => f (n - m) * g m) ^ 2)
            ≤ Finset.sum (Finset.Icc (X - H) X) (fun n => ‖c n‖ ^ 2 * I ((n : ℤ) - (n₀ : ℤ))) := by
              apply Finset.sum_le_sum
              intro n hn
              rw [hc_val n hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              have hdist : |(((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ)| ≤ 1 / (2 * a) := by
                have hn' := Finset.mem_Icc.mp hn
                have h1 : 1 / (2 * a) = ((H : ℝ) + 1) / 2 := by dsimp [a]; field_simp
                rw [h1, abs_le]
                have hlo : -((H : ℤ) + 1) ≤ 2 * ((n : ℤ) - (n₀ : ℤ)) := by dsimp [n₀]; omega
                have hhi : 2 * ((n : ℤ) - (n₀ : ℤ)) ≤ (H : ℤ) + 1 := by dsimp [n₀]; omega
                have hlo' : -(((H : ℝ) + 1)) ≤ 2 * (((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlo
                have hhi' : 2 * (((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hhi
                constructor <;> linarith
              have hI := (h_tent_integral a ha ((n : ℤ) - (n₀ : ℤ))).2.2 hdist
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hI (sq_nonneg _)
        _ ≤ Finset.sum (Finset.range N) (fun n => ‖c n‖ ^ 2 * I ((n : ℤ) - (n₀ : ℤ))) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro n _ _
              exact mul_nonneg (sq_nonneg _) (h_tent_integral a ha ((n : ℤ) - (n₀ : ℤ))).2.1
    have hsum_eq_int : Finset.sum (Finset.range N) (fun n => ‖c n‖ ^ 2 * I ((n : ℤ) - (n₀ : ℤ))) =
        (∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ)))).re := by
      have hinner : ∀ γ : ℝ,
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))) =
          Finset.sum (Finset.range N) (fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ) * e (γ * (n : ℝ))) := by
        intro γ
        simp_rw [hFG_eq]
        exact h_parseval_shift N c γ
      simp_rw [hinner]
      have hterm : ∀ γ : ℝ,
          ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
            Finset.sum (Finset.range N) (fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ) * e (γ * (n : ℝ))) =
          Finset.sum (Finset.range N) (fun n =>
            ((‖c n‖ ^ 2 : ℝ) : ℂ) * (((1 - |γ| / a : ℝ) : ℂ) * e ((((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) * γ))) := by
        intro γ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        have hph : e (-(n₀ : ℝ) * γ) * e (γ * (n : ℝ)) = e ((((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) * γ) := by
          rw [← he_add]; congr 1; push_cast; ring
        calc
          ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) * (((‖c n‖ ^ 2 : ℝ) : ℂ) * e (γ * (n : ℝ)))
              = ((‖c n‖ ^ 2 : ℝ) : ℂ) * (((1 - |γ| / a : ℝ) : ℂ) * (e (-(n₀ : ℝ) * γ) * e (γ * (n : ℝ)))) := by ring
          _ = _ := by rw [hph]
      simp_rw [hterm]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [(h_tent_integral a ha ((n : ℤ) - (n₀ : ℤ))).1, Complex.re_ofReal_mul, Complex.ofReal_re]
      · intro n _
        have hc : Continuous (fun γ : ℝ =>
            ((‖c n‖ ^ 2 : ℝ) : ℂ) * (((1 - |γ| / a : ℝ) : ℂ) * e ((((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) * γ))) := by
          dsimp [e]
          fun_prop
        exact hc.intervalIntegrable _ _
    have hcontF : Continuous F := by dsimp [F, e]; fun_prop
    have hcontG : Continuous G := by dsimp [G, e]; fun_prop
    have hupper_re : (∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ)))).re ≤
        ∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1,
          (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖) := by
      have h1 : (∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ)))).re ≤
        ‖∫ γ in (-a)..a, ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ)))‖ :=
        Complex.re_le_norm _
      refine h1.trans ?_
      have h2 := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) (a := -a) (b := a) (by linarith : -a ≤ a)
        (f := fun γ : ℝ => ((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
          (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))))
      refine h2.trans ?_
      apply intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
      · have hcont_inner : Continuous (fun γ : ℝ =>
            ∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))) := by
          have : (fun γ : ℝ => ∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))) =
              (fun γ : ℝ => Finset.sum (Finset.range N) (fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ) * e (γ * (n : ℝ)))) := by
            funext γ; simp_rw [hFG_eq]; exact h_parseval_shift N c γ
          rw [this]; dsimp [e]; fun_prop
        have hc : Continuous (fun γ : ℝ => ‖((1 - |γ| / a : ℝ) : ℂ) * e (-(n₀ : ℝ) * γ) *
            (∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ)))‖) := by
          refine Continuous.norm ?_
          dsimp [e] at hcont_inner ⊢
          exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const a))).mul
            (by fun_prop)).mul hcont_inner
        exact hc.intervalIntegrable _ _
      · have hc : Continuous (fun γ : ℝ => ∫ α in (0 : ℝ)..1,
            (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) := by
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
          have h1c : Continuous (fun p : ℝ × ℝ => ‖F p.2‖) := hcontF.norm.comp continuous_snd
          have h2c : Continuous (fun p : ℝ × ℝ => ‖G (p.2 - p.1)‖) :=
            hcontG.norm.comp (continuous_snd.sub continuous_fst)
          have h3c : Continuous (fun p : ℝ × ℝ => ‖G p.2‖) := hcontG.norm.comp continuous_snd
          have h4c : Continuous (fun p : ℝ × ℝ => ‖F (p.2 - p.1)‖) :=
            hcontF.norm.comp (continuous_snd.sub continuous_fst)
          exact (h1c.mul h2c).mul (h3c.mul h4c)
        exact hc.intervalIntegrable _ _
      · intro γ hγ
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one]
        have hwt_nonneg : 0 ≤ 1 - |γ| / a := by
          have habs : |γ| ≤ a := abs_le.mpr ⟨hγ.1, hγ.2⟩
          have : |γ| / a ≤ 1 := (div_le_one ha).mpr habs
          linarith
        have hwt_le1 : |1 - |γ| / a| ≤ 1 := by
          rw [abs_of_nonneg hwt_nonneg]
          have : 0 ≤ |γ| / a := div_nonneg (abs_nonneg γ) ha.le
          linarith
        have hinner_norm : ‖∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖ ≤
            ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖) := by
          calc
            ‖∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖
                ≤ ∫ α in (0 : ℝ)..1, ‖(F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖ :=
                  intervalIntegral.norm_integral_le_integral_norm (by norm_num)
            _ = ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖) := by
                  apply intervalIntegral.integral_congr
                  intro α _
                  dsimp only
                  rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
                  ring
        calc
          |1 - |γ| / a| * ‖∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖
              ≤ 1 * ‖∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖ :=
                mul_le_mul_of_nonneg_right hwt_le1 (norm_nonneg _)
          _ = ‖∫ α in (0 : ℝ)..1, (F α * G α) * starRingEnd ℂ (F (α - γ) * G (α - γ))‖ := one_mul _
          _ ≤ _ := hinner_norm
    -- Apply pointwise AM-GM and 1-periodicity to collapse the double integral
    have hF_per : Function.Periodic (fun α : ℝ => ‖F α‖ ^ 2) 1 := by
      intro α
      have hFeq : F (α + 1) = F α := by
        dsimp [F]
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        have : (α + 1) * (k : ℝ) = α * (k : ℝ) + ((k : ℤ) : ℝ) := by push_cast; ring
        rw [this, he_add_int]
      dsimp only
      rw [hFeq]
    have hG_per : Function.Periodic (fun α : ℝ => ‖G α‖ ^ 2) 1 := by
      intro α
      have hGeq : G (α + 1) = G α := by
        dsimp [G]
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        have : (α + 1) * (m : ℝ) = α * (m : ℝ) + ((m : ℤ) : ℝ) := by push_cast; ring
        rw [this, he_add_int]
      dsimp only
      rw [hGeq]
    have hamgm : (∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) ≤
        ∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2 := by
      have hpoint : ∀ γ : ℝ,
          (∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) ≤
          (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) := by
        intro γ
        have hc1 : Continuous (fun α : ℝ => (1 / 2 : ℝ) * (‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2)) :=
          continuous_const.mul ((hcontF.norm.pow 2).mul ((hcontG.comp (continuous_id.sub continuous_const)).norm.pow 2))
        have hc2 : Continuous (fun α : ℝ => (1 / 2 : ℝ) * (‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2)) :=
          continuous_const.mul ((hcontG.norm.pow 2).mul ((hcontF.comp (continuous_id.sub continuous_const)).norm.pow 2))
        have hc0 : Continuous (fun α : ℝ => (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) :=
          (hcontF.norm.mul (hcontG.comp (continuous_id.sub continuous_const)).norm).mul
            (hcontG.norm.mul (hcontF.comp (continuous_id.sub continuous_const)).norm)
        have hsum_int : (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) +
            (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) =
            ∫ α in (0 : ℝ)..1, ((1 / 2 : ℝ) * (‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) +
              (1 / 2 : ℝ) * (‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2)) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        rw [hsum_int]
        apply intervalIntegral.integral_mono_on (by norm_num) (hc0.intervalIntegrable _ _)
          ((hc1.add hc2).intervalIntegrable _ _)
        intro α _
        have hsq := sq_nonneg (‖F α‖ * ‖G (α - γ)‖ - ‖G α‖ * ‖F (α - γ)‖)
        change (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖) ≤
          (1 / 2 : ℝ) * (‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) + (1 / 2 : ℝ) * (‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2)
        nlinarith only [hsq]
      have hshift_eq : ∀ γ : ℝ,
          (∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) =
          ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2 := by
        intro γ
        have hper : Function.Periodic (fun α : ℝ => ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2) 1 := by
          intro α
          have h1 : ‖F (α + 1)‖ ^ 2 = ‖F α‖ ^ 2 := hF_per α
          have h2 : ‖G (α + 1 + γ)‖ ^ 2 = ‖G (α + γ)‖ ^ 2 := by
            rw [show α + 1 + γ = (α + γ) + 1 by ring]; exact hG_per (α + γ)
          dsimp only
          rw [h1, h2]
        have h1 := intervalIntegral.integral_comp_sub_right
          (f := fun α : ℝ => ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2) (a := (0 : ℝ)) (b := 1) γ
        have h2 : (∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) =
            ∫ α in (0 : ℝ)..1, ‖F (α - γ)‖ ^ 2 * ‖G ((α - γ) + γ)‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro α _
          dsimp only
          rw [sub_add_cancel, mul_comm]
        rw [h2, h1]
        have hper_eq := hper.intervalIntegral_add_eq (-γ) 0
        simpa [sub_eq_add_neg, add_comm] using hper_eq
      have hneg_eq : (∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) =
          ∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2 := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun γ : ℝ => ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2) (a := -a) (b := a)
        simp only [neg_neg] at hcomp
        rw [← hcomp]
        apply intervalIntegral.integral_congr
        intro γ _
        apply intervalIntegral.integral_congr
        intro α _
        dsimp only
        rw [sub_eq_add_neg]
      have hcont_left : Continuous (fun γ : ℝ => ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        exact ((hcontF.norm.comp continuous_snd).mul (hcontG.norm.comp (continuous_snd.sub continuous_fst))).mul
          ((hcontG.norm.comp continuous_snd).mul (hcontF.norm.comp (continuous_snd.sub continuous_fst)))
      have hcont_r1 : Continuous (fun γ : ℝ => ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        exact ((hcontF.norm.pow 2).comp continuous_snd).mul
          ((hcontG.norm.pow 2).comp (continuous_snd.sub continuous_fst))
      have hcont_r2 : Continuous (fun γ : ℝ => ∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        exact ((hcontG.norm.pow 2).comp continuous_snd).mul
          ((hcontF.norm.pow 2).comp (continuous_snd.sub continuous_fst))
      have hr1 : Continuous (fun γ : ℝ => (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) :=
        continuous_const.mul hcont_r1
      have hr2 : Continuous (fun γ : ℝ => (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2) :=
        continuous_const.mul hcont_r2
      have hmono : (∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖)) ≤
          ∫ γ in (-a)..a, ((1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α - γ)‖ ^ 2) +
            (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..1, ‖G α‖ ^ 2 * ‖F (α - γ)‖ ^ 2)) :=
        intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
          (hcont_left.intervalIntegrable (-a) a)
          ((hr1.add hr2).intervalIntegrable (-a) a)
          (fun γ _ => hpoint γ)
      rw [intervalIntegral.integral_add (hr1.intervalIntegrable (-a) a) (hr2.intervalIntegrable (-a) a),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hneg_eq] at hmono
      simp_rw [hshift_eq] at hmono
      linarith only [hmono]
    -- Swap the two integrals via MeasureTheory.integral_integral_swap on Ioc
    have hswap : (∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2) =
        ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * (∫ γ in (-a)..a, ‖G (α + γ)‖ ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hint : MeasureTheory.Integrable
          (Function.uncurry fun (γ : ℝ) (α : ℝ) => ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2)
          ((MeasureTheory.volume.restrict (Set.Ioc (-a) a)).prod
            (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have hcont_pair : Continuous (fun p : ℝ × ℝ => ‖F p.2‖ ^ 2 * ‖G (p.2 + p.1)‖ ^ 2) :=
          ((hcontF.norm.pow 2).comp continuous_snd).mul
            ((hcontG.norm.pow 2).comp (continuous_snd.add continuous_fst))
        have hcomp : IsCompact (Set.Icc (-a) a ×ˢ Set.Icc (0 : ℝ) 1) :=
          isCompact_Icc.prod isCompact_Icc
        have hint_icc : MeasureTheory.IntegrableOn
            (fun p : ℝ × ℝ => ‖F p.2‖ ^ 2 * ‖G (p.2 + p.1)‖ ^ 2)
            (Set.Icc (-a) a ×ˢ Set.Icc (0 : ℝ) 1)
            (MeasureTheory.volume.prod MeasureTheory.volume) :=
          hcont_pair.continuousOn.integrableOn_compact hcomp
        rw [MeasureTheory.Measure.prod_restrict]
        exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [MeasureTheory.integral_integral_swap hint]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with α
      rw [MeasureTheory.integral_const_mul]
    have hparseval_F : (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) = Finset.sum S₁ (fun k => (f k) ^ 2) := by
      let cf : ℕ → ℂ := fun k => if k ∈ S₁ then (f k : ℂ) else 0
      have hF_eq : ∀ α : ℝ, F α = Finset.sum (Finset.range (X + 1)) (fun k => cf k * e (α * (k : ℝ))) := by
        intro α
        dsimp [F, cf]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (X + 1)).filter (fun k => k ∈ S₁) = S₁ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, S₁, Finset.mem_Icc]
          omega
        rw [hfilt]
      have hp0 := h_parseval_shift (X + 1) cf 0
      have hre : (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) =
          (∫ α in (0 : ℝ)..1, F α * starRingEnd ℂ (F (α - 0))).re := by
        simp only [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, intervalIntegral.integral_ofReal,
          Complex.ofReal_re]
      rw [hre]
      have hsame : (∫ α in (0 : ℝ)..1, F α * starRingEnd ℂ (F (α - 0))) =
          Finset.sum (Finset.range (X + 1)) (fun k => ((‖cf k‖ ^ 2 : ℝ) : ℂ) * e (0 * (k : ℝ))) := by
        simp_rw [hF_eq]
        exact hp0
      rw [hsame]
      simp only [zero_mul, show e 0 = 1 by simp [e], mul_one, ← Complex.ofReal_sum, Complex.ofReal_re]
      dsimp [cf]
      trans Finset.sum (Finset.range (X + 1)) (fun k => if k ∈ S₁ then (f k) ^ 2 else 0)
      · apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp [Complex.norm_real, sq_abs]
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.range (X + 1)).filter (fun k => k ∈ S₁) = S₁ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, S₁, Finset.mem_Icc]
          omega
        rw [hfilt]
    have houter : (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * (∫ γ in (-a)..a, ‖G (α + γ)‖ ^ 2)) ≤
        (Finset.sum S₁ (fun k => (f k) ^ 2)) * M := by
      have hc_l : Continuous (fun α : ℝ => ‖F α‖ ^ 2 * (∫ γ in (-a)..a, ‖G (α + γ)‖ ^ 2)) := by
        refine (hcontF.norm.pow 2).mul ?_
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-a) a
        exact (hcontG.norm.pow 2).comp (continuous_fst.add continuous_snd)
      calc
        (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * (∫ γ in (-a)..a, ‖G (α + γ)‖ ^ 2))
            ≤ ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * M := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                (hc_l.intervalIntegrable _ _)
                (((hcontF.norm.pow 2).mul continuous_const).intervalIntegrable _ _)
              intro α _
              exact mul_le_mul_of_nonneg_left (hGbound α) (sq_nonneg _)
        _ = (∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2) * M := intervalIntegral.integral_mul_const _ _
        _ = (Finset.sum S₁ (fun k => (f k) ^ 2)) * M := by rw [hparseval_F]
    have htotal : (4 * a / Real.pi ^ 2) *
        (Finset.sum (Finset.Icc (X - H) X) fun n =>
          (Finset.sum S₂ fun m => f (n - m) * g m) ^ 2) ≤
        (Finset.sum S₁ (fun k => (f k) ^ 2)) * M := by
      calc
        _ ≤ Finset.sum (Finset.range N) (fun n => ‖c n‖ ^ 2 * I ((n : ℤ) - (n₀ : ℤ))) := hlower
        _ = _ := hsum_eq_int
        _ ≤ ∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, (‖F α‖ * ‖G (α - γ)‖) * (‖G α‖ * ‖F (α - γ)‖) := hupper_re
        _ ≤ ∫ γ in (-a)..a, ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * ‖G (α + γ)‖ ^ 2 := hamgm
        _ = ∫ α in (0 : ℝ)..1, ‖F α‖ ^ 2 * (∫ γ in (-a)..a, ‖G (α + γ)‖ ^ 2) := hswap
        _ ≤ (Finset.sum S₁ (fun k => (f k) ^ 2)) * M := houter
    have hpos_coeff : 0 < 4 * a / Real.pi ^ 2 := by positivity
    have hinv : (Real.pi ^ 2 / 4) * ((H : ℝ) + 1) = (4 * a / Real.pi ^ 2)⁻¹ := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
    have hmul := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hpos_coeff.le)
    rw [inv_mul_cancel_left₀ hpos_coeff.ne', ← hinv] at hmul
    simpa [mul_assoc] using hmul
  -- Step 8: Truncated singular series lower bound for omega * M
  have h_singular_floor : ∀ (X Y Q : ℕ) (cω : ℝ) (ω : ℕ → ℝ),
      1 ≤ Q → 3 * Y < X → 0 < cω →
      (∀ q ∈ Finset.Icc (1 : ℕ) Q, ∀ a ∈ Finset.range q, Nat.Coprime a q →
        ∀ n ∈ Finset.Icc (X - Y) X,
          ‖(@Finset.sum ℕ ℂ _ (Finset.Ioc Y (2 * Y)) fun m =>
              (ω (n - m) : ℂ) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ))) -
            ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) * cω * (Y : ℝ) : ℝ) : ℂ)‖
          ≤ cω * (Y : ℝ) / (12 * (Q : ℝ))) →
      ∀ n ∈ Finset.Icc (X - Y) X, Even n →
        (1 / 4 : ℝ) * cω * (Y : ℝ) ≤
          Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
            ω (n - m) *
              Finset.sum (Finset.Icc 1 Q) fun q =>
                ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) *
                  Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) fun a =>
                    Real.cos (2 * Real.pi * (a : ℝ) * (m : ℝ) / (q : ℝ)) := by
    intro X Y Q cω ω hQ h3YX hcω hphase n hn heven
    let U : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)
    let inner : ℕ → ℕ → ℂ := fun q a =>
      Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
        (ω (n - m) : ℂ) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ))
    let main_qa : ℕ → ℂ := fun q =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) * cω * (Y : ℝ) : ℝ) : ℂ)
    let Z : ℂ := Finset.sum (Finset.Icc 1 Q) fun q =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
        Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * inner q a
    let Zmain : ℂ := Finset.sum (Finset.Icc 1 Q) fun q =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
        Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * main_qa q
    have hZ_re : Z.re =
        Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ω (n - m) *
            Finset.sum (Finset.Icc 1 Q) fun q =>
              ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) *
                Finset.sum (U q) fun a =>
                  Real.cos (2 * Real.pi * (a : ℝ) * (m : ℝ) / (q : ℝ)) := by
      have hZ_eq : Z = Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          (ω (n - m) : ℂ) *
            Finset.sum (Finset.Icc 1 Q) fun q =>
              ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
                Finset.sum (U q) fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
        dsimp [Z, inner]
        have hstep1 : ∀ q ∈ Finset.Icc 1 Q,
            Finset.sum (U q) (fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
              Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => (ω (n - m) : ℂ) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ)))) =
            Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => (ω (n - m) : ℂ) *
              Finset.sum (U q) (fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ)))) := by
          intro q _
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro a _
          have hmn : m ≤ n := by
            have := (Finset.mem_Icc.mp hn).1
            have := (Finset.mem_Ioc.mp hm).2
            omega
          have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
          have hph : e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ)) =
              e ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
            rw [← he_add, hsub]
            congr 1
            ring
          calc
            e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * ((ω (n - m) : ℂ) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ)))
                = (ω (n - m) : ℂ) * (e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ))) := by ring
            _ = (ω (n - m) : ℂ) * e ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by rw [hph]
        calc
          Finset.sum (Finset.Icc 1 Q) (fun q => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
              Finset.sum (U q) (fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
                Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => (ω (n - m) : ℂ) * e (-(a : ℝ) * ((n - m : ℕ) : ℝ) / (q : ℝ)))))
              = Finset.sum (Finset.Icc 1 Q) (fun q => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
                  Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => (ω (n - m) : ℂ) *
                    Finset.sum (U q) (fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ))))) :=
                Finset.sum_congr rfl (fun q hq => congrArg _ (hstep1 q hq))
          _ = Finset.sum (Finset.Icc 1 Q) (fun q => Finset.sum (Finset.Ioc Y (2 * Y)) (fun m =>
                ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
                  ((ω (n - m) : ℂ) * Finset.sum (U q) (fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ)))))) :=
                Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
          _ = Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => Finset.sum (Finset.Icc 1 Q) (fun q =>
                ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
                  ((ω (n - m) : ℂ) * Finset.sum (U q) (fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ)))))) :=
                Finset.sum_comm
          _ = Finset.sum (Finset.Ioc Y (2 * Y)) (fun m => (ω (n - m) : ℂ) *
                Finset.sum (Finset.Icc 1 Q) (fun q => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
                  Finset.sum (U q) (fun a => e ((a : ℝ) * (m : ℝ) / (q : ℝ))))) := by
                apply Finset.sum_congr rfl
                intro m _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q _
                ring
      rw [hZ_eq, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [he_re]
      congr 1
      ring
    have hZmain_re : (1 / 3 : ℝ) * cω * (Y : ℝ) ≤ Zmain.re := by
      have heq : Zmain.re = (cω * (Y : ℝ)) *
          Finset.sum (Finset.Icc 1 Q) fun q =>
            (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 *
              Finset.sum (U q) fun a => Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) := by
        dsimp [Zmain, main_qa]
        rw [Complex.re_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [Complex.re_ofReal_mul, Complex.re_sum]
        have hsum_re : (Finset.sum (U q) fun a =>
            (e ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
              ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) * cω * (Y : ℝ) : ℝ) : ℂ)).re) =
            (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) * cω * (Y : ℝ)) *
              Finset.sum (U q) fun a => Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [mul_comm, Complex.re_ofReal_mul, he_re]
          congr 2
          ring
        rw [hsum_re]
        ring
      rw [heq]
      have hfl := h_series_floor Q n hQ heven
      have hnonneg : 0 ≤ cω * (Y : ℝ) := mul_nonneg hcω.le (Nat.cast_nonneg Y)
      calc
        (1 / 3 : ℝ) * cω * (Y : ℝ) = (cω * (Y : ℝ)) * (1 / 3 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfl hnonneg
    have herr : ‖Z - Zmain‖ ≤ (1 / 12 : ℝ) * cω * (Y : ℝ) := by
      have hdiff : Z - Zmain = Finset.sum (Finset.Icc 1 Q) fun q =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
            Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * (inner q a - main_qa q) := by
        dsimp [Z, Zmain]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro q _
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hdiff]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ q ∈ Finset.Icc 1 Q,
          ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
            Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * (inner q a - main_qa q)‖
          ≤ cω * (Y : ℝ) / (12 * (Q : ℝ)) := by
        intro q hq
        have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
        have hφpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφpos]
        have hmu : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
          have hmi : |ArithmeticFunction.moebius q| ≤ 1 := by
            by_cases hs : Squarefree q
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs, abs_pow, abs_neg, abs_one, one_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast hmi
        have hsum_u : ‖Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * (inner q a - main_qa q)‖ ≤
            (q.totient : ℝ) * (cω * (Y : ℝ) / (12 * (Q : ℝ))) := by
          refine (norm_sum_le _ _).trans ?_
          have hcard : (U q).card = q.totient := by
            dsimp [U]
            rw [Nat.totient_eq_card_coprime]
            congr 1
            ext a
            simp only [Finset.mem_filter, Nat.coprime_comm]
          calc
            Finset.sum (U q) (fun a => ‖e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * (inner q a - main_qa q)‖)
                ≤ Finset.sum (U q) (fun _ => cω * (Y : ℝ) / (12 * (Q : ℝ))) := by
                  apply Finset.sum_le_sum
                  intro a ha
                  have ha' := Finset.mem_filter.mp ha
                  rw [norm_mul, he_norm, one_mul]
                  exact hphase q hq a ha'.1 ha'.2 n hn
            _ = ((U q).card : ℝ) * (cω * (Y : ℝ) / (12 * (Q : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = (q.totient : ℝ) * (cω * (Y : ℝ) / (12 * (Q : ℝ))) := by rw [hcard]
        calc
          |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (q.totient : ℝ) *
              ‖Finset.sum (U q) fun a => e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * (inner q a - main_qa q)‖
              ≤ (1 / (q.totient : ℝ)) * ((q.totient : ℝ) * (cω * (Y : ℝ) / (12 * (Q : ℝ)))) :=
                mul_le_mul (div_le_div_of_nonneg_right hmu hφpos.le) hsum_u (norm_nonneg _) (by positivity)
          _ = cω * (Y : ℝ) / (12 * (Q : ℝ)) := by field_simp [hφpos.ne']
      calc
        Finset.sum (Finset.Icc 1 Q) _
            ≤ Finset.sum (Finset.Icc 1 Q) (fun _ => cω * (Y : ℝ) / (12 * (Q : ℝ))) :=
              Finset.sum_le_sum hterm_le
        _ = (Q : ℝ) * (cω * (Y : ℝ) / (12 * (Q : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Icc, show Q + 1 - 1 = Q by omega, nsmul_eq_mul]
        _ = (1 / 12 : ℝ) * cω * (Y : ℝ) := by
              have hQpos : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
              field_simp [hQpos]
    have hre_diff : Zmain.re - Z.re ≤ ‖Z - Zmain‖ := by
      have : Zmain.re - Z.re = (-(Z - Zmain)).re := by simp
      rw [this]
      exact (Complex.re_le_norm _).trans (by rw [norm_neg])
    rw [← hZ_re]
    linarith
  -- Step 9: Combine all three premises to prove the target theorem
  intro x1 hx1 _ hx1le1
  obtain ⟨D, h3D⟩ := h₃
  let A : ℕ := max D 2 + 4
  have hA2 : 2 ≤ A := by dsimp [A]; omega
  obtain ⟨B₁, cω, C₃, hB₁, hcω, hC₃, X₃, h3A⟩ := h3D A hA2
  obtain ⟨B₂, cν, C₂, hB₂, hcν, hC₂, Y₂, h2A⟩ := h₂ A hA2
  obtain ⟨C₁, hC₁, Y₁, h1A⟩ := h₁ A hA2
  let x5 : ℝ := B₁ / 9 + B₂
  have hx5 : 0 < x5 := by dsimp [x5]; positivity
  let M₁ : ℝ := C₁
  let M₂ : ℝ := 2 * C₂ + 2 * cν ^ 2 * C₁
  let numConst : ℝ := Real.pi ^ 2 * (cν ^ 2 * C₃ * M₁ + 3 * M₂) * (2 : ℝ) ^ A
  let denomConst : ℝ := ((1 / 4 : ℝ) * cν * cω) ^ 2
  have hdenom_pos : 0 < denomConst := by dsimp [denomConst]; positivity
  have hnum_pos : 0 < numConst := by dsimp [numConst, M₁, M₂]; positivity
  let x6 : ℝ := numConst / denomConst
  have hx6 : 0 < x6 := div_pos hnum_pos hdenom_pos
  -- Choose threshold X0 via asymptotic comparisons
  have hev_log : ∀ᶠ X : ℕ in Filter.atTop, Real.log (X : ℝ) ≥ 4 := by
    have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 : ℝ)
    exact h1
  have hev_3Y : ∀ᶠ X : ℕ in Filter.atTop,
      (3 : ℝ) * ((X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁) < (X : ℝ) := by
    have hlo := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop B₁ (by norm_num : (0 : ℝ) < 19 / 40)).bound
        (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hlo, Filter.eventually_ge_atTop 16] with X hX hX16
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogp : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogp _),
      abs_of_nonneg (Real.rpow_nonneg hXp.le _)] at hX
    have hmul := mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hXp.le (21 / 40 : ℝ))
    have hpow : (X : ℝ) ^ (21 / 40 : ℝ) * (X : ℝ) ^ (19 / 40 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    nlinarith
  have hev_Ybig : ∀ᶠ X : ℕ in Filter.atTop,
      (max (max Y₁ Y₂) 16 : ℝ) + 1 ≤ (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ := by
    have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 21 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop ((max (max Y₁ Y₂) 16 : ℝ) + 1)
    filter_upwards [hpow, hev_log] with X hX hlog
    have hlog1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ B₁ :=
      Real.one_le_rpow (by linarith) hB₁.le
    calc
      (max (max Y₁ Y₂) 16 : ℝ) + 1 ≤ (X : ℝ) ^ (21 / 40 : ℝ) := hX
      _ = (X : ℝ) ^ (21 / 40 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ :=
        mul_le_mul_of_nonneg_left hlog1 (by positivity)
  have hev_sqrtY : ∀ᶠ X : ℕ in Filter.atTop,
      Real.sqrt (X : ℝ) + 2 ≤ (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ := by
    have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ)
    filter_upwards [hpow, hev_log, Filter.eventually_ge_atTop 16] with X hX hlog hX16
    simp only [Function.comp_apply] at hX
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXp.le]; exact_mod_cast (by omega : 1 ≤ X)
    have hlog1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ B₁ := Real.one_le_rpow (by linarith) hB₁.le
    have hsplit : (X : ℝ) ^ (21 / 40 : ℝ) = Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 40 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXp]; norm_num
    have hstep1 : Real.sqrt (X : ℝ) + 2 ≤ (X : ℝ) ^ (21 / 40 : ℝ) := by
      rw [hsplit]
      nlinarith only [hsq1, hX]
    have hstep2 : (X : ℝ) ^ (21 / 40 : ℝ) ≤ (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ :=
      le_mul_of_one_le_right (Real.rpow_nonneg hXp.le _) hlog1
    linarith
  have hev_tenth : ∀ᶠ X : ℕ in Filter.atTop,
      ((X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁) ^ (1 / 10 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) := by
    have hlo := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (B₁ / 10) (by norm_num : (0 : ℝ) < 7 / 1200)).bound
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hlo, Filter.eventually_ge_atTop 16] with X hX hX16
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogp : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogp _),
      abs_of_nonneg (Real.rpow_nonneg hXp.le _), one_mul] at hX
    rw [Real.mul_rpow (Real.rpow_nonneg hXp.le _) (Real.rpow_nonneg hlogp _),
      ← Real.rpow_mul hXp.le, ← Real.rpow_mul hlogp]
    have he1 : (21 / 40 : ℝ) * (1 / 10 : ℝ) = 21 / 400 := by norm_num
    have he2 : B₁ * (1 / 10 : ℝ) = B₁ / 10 := by ring
    rw [he1, he2]
    calc
      (X : ℝ) ^ (21 / 400 : ℝ) * (Real.log (X : ℝ)) ^ (B₁ / 10)
          ≤ (X : ℝ) ^ (21 / 400 : ℝ) * (X : ℝ) ^ (7 / 1200 : ℝ) :=
            mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hXp.le _)
      _ = (X : ℝ) ^ (7 / 120 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
  have hev_H2 : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) := by
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 120)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  have hev_all := hev_log.and (hev_3Y.and (hev_Ybig.and (hev_sqrtY.and (hev_tenth.and
    (hev_H2.and (Filter.eventually_ge_atTop (max X₃ 16)))))))
  obtain ⟨x7, hx7⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨x5, x6, hx5, hx6, x7, ?_⟩
  intro X H hX7 hHX hHsq h2HX hHlow
  obtain ⟨hlog4, h3Y_r, hYbig_r, hsqrtY_r, htenth_r, hH2_r, hXmax⟩ := hx7 X hX7
  have hX3 : X₃ ≤ X := (le_max_left _ _).trans hXmax
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hXmax
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  let Y : ℕ := ⌊(X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁⌋₊
  let Q : ℕ := ⌊(Real.log (Y : ℝ)) ^ A⌋₊
  have hY_le_r : (Y : ℝ) ≤ (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ :=
    Nat.floor_le (by positivity)
  have hY_gt_r : (X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁ - 1 < (Y : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁)
    linarith
  have hY_max : max (max Y₁ Y₂) 16 ≤ Y := by
    have h1 : ((max (max Y₁ Y₂) 16 : ℕ) : ℝ) < (Y : ℝ) := by
      have hc : ((max (max Y₁ Y₂) 16 : ℕ) : ℝ) = max (max (Y₁ : ℝ) (Y₂ : ℝ)) 16 := by
        push_cast; simp
      rw [hc]
      linarith
    exact le_of_lt (by exact_mod_cast h1)
  have hY1 : Y₁ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY_max)
  have hY2 : Y₂ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY_max)
  have hY16 : 16 ≤ Y := (le_max_right _ _).trans hY_max
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h3YX : 3 * Y < X := by
    have : (3 * Y : ℝ) < (X : ℝ) := by linarith
    exact_mod_cast this
  have hsqrtX_lt_Y : Real.sqrt (X : ℝ) < (Y : ℝ) := by linarith
  have hH_le_sqrt : (H : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg H) hXp.le]
    have : (H ^ 2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hHsq
    linarith
  have hHY : H < Y := by
    have : (H : ℝ) < (Y : ℝ) := lt_of_le_of_lt hH_le_sqrt hsqrtX_lt_Y
    exact_mod_cast this
  have hH2 : 2 ≤ H := by
    have hlogB : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ x5 := Real.one_le_rpow hlogX_ge1 hx5.le
    have h1 : (2 : ℝ) ≤ (H : ℝ) := calc
      (2 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) := hH2_r
      _ = (X : ℝ) ^ (7 / 120 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ x5 :=
        mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hXp.le _)
      _ ≤ (H : ℝ) := hHlow
    exact_mod_cast h1
  have hlogY_ge_half : Real.log (X : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr hXp) hsqrtX_lt_Y.le
    rw [Real.log_sqrt hXp.le] at h1
    linarith
  have hlogY_ge2 : (2 : ℝ) ≤ Real.log (Y : ℝ) := by linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYp (by exact_mod_cast (by omega : Y ≤ X))
  have hQ1 : 1 ≤ Q := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (Real.log (Y : ℝ)) ^ A := by
      simpa using one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log (Y : ℝ))
    exact Nat.le_floor h1
  -- Specialize the three premises
  let Mfn : ℕ → ℝ := fun n =>
    @Finset.sum ℕ ℝ _ (Finset.Icc (1 : ℕ) Q) fun q =>
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) *
        @Finset.sum ℕ ℝ _ ((Finset.range q).filter (fun a => Nat.Coprime a q)) fun a =>
          Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ))
  obtain ⟨T, hT_nonneg, hT_fourier⟩ := h1A Y hY1
  obtain ⟨ν, hν_le, hν_fourier⟩ := h2A Y hY2
  obtain ⟨ω, hω_le, hω_l2, hω_phase⟩ := h3A X hX3
  -- Transfer Fourier bounds from canonical radii to 1 / (H + 1)
  have ha_le_tenth : 1 / ((H : ℝ) + 1) ≤ 1 / (Y : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (Y : ℝ) ^ (1 / 10 : ℝ) ≤ (H : ℝ) + 1 := by
      have hlogB : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ x5 := Real.one_le_rpow hlogX_ge1 hx5.le
      calc
        (Y : ℝ) ^ (1 / 10 : ℝ)
            ≤ ((X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁) ^ (1 / 10 : ℝ) :=
              Real.rpow_le_rpow hYp.le hY_le_r (by norm_num)
        _ ≤ (X : ℝ) ^ (7 / 120 : ℝ) := htenth_r
        _ = (X : ℝ) ^ (7 / 120 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ x5 :=
              mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hXp.le _)
        _ ≤ (H : ℝ) := hHlow
        _ ≤ (H : ℝ) + 1 := by linarith
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hYp _) h1
  have ha_le_r : 1 / ((H : ℝ) + 1) ≤ 1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂) := by
    have h1 : (Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂ ≤ (H : ℝ) + 1 := by
      have hy9 : (Y : ℝ) ^ (1 / 9 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ (B₁ / 9) := by
        calc
          (Y : ℝ) ^ (1 / 9 : ℝ)
              ≤ ((X : ℝ) ^ (21 / 40 : ℝ) * (Real.log (X : ℝ)) ^ B₁) ^ (1 / 9 : ℝ) :=
                Real.rpow_le_rpow hYp.le hY_le_r (by norm_num)
          _ = ((X : ℝ) ^ (21 / 40 : ℝ)) ^ (1 / 9 : ℝ) * ((Real.log (X : ℝ)) ^ B₁) ^ (1 / 9 : ℝ) :=
                Real.mul_rpow (Real.rpow_nonneg hXp.le _) (Real.rpow_nonneg hlogX_pos.le _)
          _ = (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ (B₁ / 9) := by
                rw [← Real.rpow_mul hXp.le, ← Real.rpow_mul hlogX_pos.le]
                congr 2 <;> ring
      have hlb : (Real.log (Y : ℝ)) ^ B₂ ≤ (Real.log (X : ℝ)) ^ B₂ :=
        Real.rpow_le_rpow hlogY_pos.le hlogY_le hB₂.le
      calc
        (Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂
            ≤ ((X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ (B₁ / 9)) * (Real.log (X : ℝ)) ^ B₂ :=
              mul_le_mul hy9 hlb (Real.rpow_nonneg hlogY_pos.le _) (by positivity)
        _ = (X : ℝ) ^ (7 / 120 : ℝ) * ((Real.log (X : ℝ)) ^ (B₁ / 9) * (Real.log (X : ℝ)) ^ B₂) := by ring
        _ = (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log (X : ℝ)) ^ x5 := by
              rw [← Real.rpow_add hlogX_pos]
        _ ≤ (H : ℝ) := hHlow
        _ ≤ (H : ℝ) + 1 := by linarith
    exact one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos hYp _) (Real.rpow_pos_of_pos hlogY_pos _)) h1
  have hH_neg_le : -(1 / ((H : ℝ) + 1)) ≤ 1 / ((H : ℝ) + 1) := by
    have hpos : (0 : ℝ) ≤ 1 / ((H : ℝ) + 1) := by positivity
    linarith
  have hTM_H : ∀ α : ℝ,
      intervalIntegral
        (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2)
        (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤
      M₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by
    intro α
    have hcont : Continuous (fun β : ℝ => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
        ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2) := by
      dsimp [e]; fun_prop
    have hmono := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
      (neg_le_neg ha_le_tenth) hH_neg_le ha_le_tenth
      (Filter.Eventually.of_forall (fun β => sq_nonneg _))
      (hcont.intervalIntegrable _ _)
    refine hmono.trans ?_
    have hcongr : intervalIntegral
        (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2)
        (-(1 / (Y : ℝ) ^ (1 / 10 : ℝ))) (1 / (Y : ℝ) ^ (1 / 10 : ℝ)) MeasureTheory.volume =
        intervalIntegral
        (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((T m - Mfn m : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (α + β) * (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        (-(1 / (Y : ℝ) ^ (1 / 10 : ℝ))) (1 / (Y : ℝ) ^ (1 / 10 : ℝ)) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro β _
      dsimp only
      congr 2
      apply Finset.sum_congr rfl
      intro m _
      dsimp [e]
      congr 4
      ring
    rw [hcongr]
    exact hT_fourier α
  have hνT_H : ∀ α : ℝ,
      intervalIntegral
        (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((ν m - cν * T m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2)
        (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤
      M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by
    intro α
    let f1 : ℝ → ℝ := fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
      ((ν m - cν * Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2
    let f2 : ℝ → ℝ := fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
      ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2
    have hc1 : Continuous f1 := by dsimp [f1, e]; fun_prop
    have hc2 : Continuous f2 := by dsimp [f2, e]; fun_prop
    have hc0 : Continuous (fun β : ℝ => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
        ((ν m - cν * T m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2) := by
      dsimp [e]; fun_prop
    have hpt : ∀ β : ℝ,
        ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((ν m - cν * T m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2 ≤
        2 * f1 β + (2 * cν ^ 2) * f2 β := by
      intro β
      have hdecomp : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((ν m - cν * T m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))) =
          (Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
            ((ν m - cν * Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))) -
          (cν : ℂ) * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
            ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        push_cast
        ring
      rw [hdecomp]
      have htri := norm_sub_le
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ((ν m - cν * Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ)))
        ((cν : ℂ) * Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcν] at htri
      dsimp [f1, f2]
      have hsq1 : (‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ((ν m - cν * Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ -
          cν * ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ((T m - Mfn m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖) ^ 2 ≥ 0 :=
        sq_nonneg _
      have hsq2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith
    have hνM_H : intervalIntegral f1 (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤
        C₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by
      have hmono := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
        (neg_le_neg ha_le_r) hH_neg_le ha_le_r
        (Filter.Eventually.of_forall (fun β => sq_nonneg _))
        (hc1.intervalIntegrable _ _)
      refine hmono.trans ?_
      have hcongr : intervalIntegral f1
          (-(1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂)))
          (1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂)) MeasureTheory.volume =
          intervalIntegral
          (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
            ((ν m - cν * Mfn m : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (α + β) * (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
          (-(1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂)))
          (1 / ((Y : ℝ) ^ (1 / 9 : ℝ) * (Real.log (Y : ℝ)) ^ B₂)) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro β _
        dsimp only [f1]
        congr 2
        apply Finset.sum_congr rfl
        intro m _
        dsimp [e]
        congr 4
        ring
      rw [hcongr]
      exact hν_fourier α
    have hTM_H' : intervalIntegral f2 (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤
        C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by
      exact hTM_H α
    have h2f1 : Continuous (fun β : ℝ => 2 * f1 β) := continuous_const.mul hc1
    have h2f2 : Continuous (fun β : ℝ => (2 * cν ^ 2) * f2 β) := continuous_const.mul hc2
    have hint_mono : intervalIntegral
        (fun β => ‖Finset.sum (Finset.Ioc Y (2 * Y)) fun m =>
          ((ν m - cν * T m : ℝ) : ℂ) * e ((α + β) * (m : ℝ))‖ ^ 2)
        (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume ≤
        intervalIntegral (fun β => 2 * f1 β + (2 * cν ^ 2) * f2 β)
        (-(1 / ((H : ℝ) + 1))) (1 / ((H : ℝ) + 1)) MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hH_neg_le
        (hc0.intervalIntegrable _ _) ((h2f1.add h2f2).intervalIntegrable _ _)
        (fun β _ => hpt β)
    rw [intervalIntegral.integral_add (h2f1.intervalIntegrable _ _) (h2f2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
    calc
      _ ≤ 2 * (C₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A) +
          (2 * cν ^ 2) * (C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A) := by
            linarith [mul_le_mul_of_nonneg_left hνM_H (by norm_num : (0 : ℝ) ≤ 2),
              mul_le_mul_of_nonneg_left hTM_H' (by positivity : (0 : ℝ) ≤ 2 * cν ^ 2)]
      _ = M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by dsimp [M₂]; ring
  -- Apply short-interval Parseval to both error convolutions
  let aWt : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  have haWt_l2 : (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (aWt k) ^ 2) ≤
      3 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hpt : ∀ k ∈ Finset.Icc (X - 3 * Y) (X - Y), (aWt k) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := by
      intro k hk
      dsimp [aWt]
      split_ifs with hpk
      · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpk.pos
        have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hk).2.trans (Nat.sub_le X Y))
        have hkl0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hpk.one_le)
        exact pow_le_pow_left₀ hkl0 (Real.log_le_log hkpos hkX) 2
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
    calc
      (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (aWt k) ^ 2)
          ≤ Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun _ => (Real.log (X : ℝ)) ^ 2 :=
            Finset.sum_le_sum hpt
      _ = ((Finset.Icc (X - 3 * Y) (X - Y)).card : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (Y : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            rw [Nat.card_Icc]
            have hle : X - Y + 1 - (X - 3 * Y) ≤ 3 * Y := by omega
            exact_mod_cast hle
  have herr_sum1 := h_short_parseval X Y H ω (fun m => T m - Mfn m)
    (M₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A) hH2 hHY h3YX (by dsimp [M₁]; positivity) hTM_H
  have herr_sum2 := h_short_parseval X Y H aWt (fun m => ν m - cν * T m)
    (M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A) hH2 hHY h3YX (by dsimp [M₂]; positivity) hνT_H
  -- Bound the exceptional set via the pointwise minorant chain
  let E := {x15 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x15 ∧ Even x15 ∧
    ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}
  have hE_pt : ∀ n ∈ E,
      denomConst * (Y : ℝ) ^ 2 ≤
        2 * cν ^ 2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) ^ 2 +
        2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) ^ 2 := by
    intro n hn
    obtain ⟨hnI, _, heven, hno⟩ := Finset.mem_filter.mp hn
    have hnY : n ∈ Finset.Icc (X - Y) X := by
      have := Finset.mem_Icc.mp hnI
      exact Finset.mem_Icc.mpr (by omega)
    have hfl := h_singular_floor X Y Q cω ω hQ1 h3YX hcω (by
      intro q hq a ha hcop m hm
      have hp := hω_phase q hq a ha hcop m hm
      have hsum_eq : (Finset.sum (Finset.Ioc Y (2 * Y)) fun k =>
          (ω (m - k) : ℂ) * e (-(a : ℝ) * ((m - k : ℕ) : ℝ) / (q : ℝ))) =
          Finset.sum (Finset.Ioc Y (2 * Y)) fun k =>
            (ω (m - k) : ℂ) * Complex.exp (((-(2 * Real.pi * (a : ℝ) * ((m - k : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        dsimp [e]
        congr 1
        congr 1
        congr 1
        ring
      rw [hsum_eq]
      exact hp) n hnY heven
    have hzero : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * aWt m) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      have hmn : m < n + 1 := by
        have := (Finset.mem_Icc.mp hnY).1
        omega
      have hnot := hno m (Finset.mem_range.mpr hmn)
      dsimp [aWt]
      split_ifs with hp1 hp2
      · exact False.elim (hnot ⟨hp2, hp1⟩)
      · simp
      · simp
      · simp
    have hstep1 : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * ν m) ≤ 0 := by
      rw [← hzero]
      apply Finset.sum_le_sum
      intro m hm
      have ha_nn : 0 ≤ aWt (n - m) := by
        dsimp [aWt]
        split_ifs with hp
        · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (hν_le m hm) ha_nn
    have hstep2 : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (cν * T m)) ≤
        Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (cν * T m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      have hnm : n - m ∈ Finset.Icc (X - 3 * Y) (X - Y) := by
        have := Finset.mem_Icc.mp hnY
        exact Finset.mem_Icc.mpr (by omega)
      exact mul_le_mul_of_nonneg_right (hω_le (n - m) hnm) (mul_nonneg hcν.le (hT_nonneg m hm))
    have hdecomp1 : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * ν m) =
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (cν * T m)) +
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _; ring
    have hdecomp2 : (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (cν * T m)) =
        cν * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * Mfn m) +
        cν * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _; ring
    have hmain : (1 / 4 : ℝ) * cν * cω * (Y : ℝ) ≤
        cν * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * Mfn m) := by
      have := mul_le_mul_of_nonneg_left hfl hcν.le
      linarith
    have hlin : (1 / 4 : ℝ) * cν * cω * (Y : ℝ) ≤
        -(cν * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m))) +
        -(Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) := by
      linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 4 : ℝ) * cν * cω * (Y : ℝ)) hlin 2
    have ham := sq_nonneg (-(cν * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m))) -
        -(Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)))
    dsimp [denomConst]
    nlinarith
  have hE_sum : (E.card : ℝ) * (denomConst * (Y : ℝ) ^ 2) ≤
      2 * cν ^ 2 * (Finset.sum (Finset.Icc (X - H) X) fun n =>
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) ^ 2) +
      2 * (Finset.sum (Finset.Icc (X - H) X) fun n =>
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) ^ 2) := by
    have hsub : E ⊆ Finset.Icc (X - H) X := Finset.filter_subset _ _
    calc
      (E.card : ℝ) * (denomConst * (Y : ℝ) ^ 2)
          = Finset.sum E (fun _ => denomConst * (Y : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Finset.sum E (fun n =>
            2 * cν ^ 2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) ^ 2 +
            2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) ^ 2) :=
          Finset.sum_le_sum hE_pt
      _ ≤ Finset.sum (Finset.Icc (X - H) X) (fun n =>
            2 * cν ^ 2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) ^ 2 +
            2 * (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Simplify log powers and cancel Y^2
  have hH1_le : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    linarith
  have hlog_inv : 1 / (Real.log (Y : ℝ)) ^ A ≤ (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A := by
    have h1 : (Real.log (X : ℝ)) ^ A ≤ (2 * Real.log (Y : ℝ)) ^ A :=
      pow_le_pow_left₀ hlogX_pos.le hlogY_ge_half A
    rw [mul_pow] at h1
    rw [div_le_div_iff₀ (pow_pos hlogY_pos A) (pow_pos hlogX_pos A)]
    linarith
  have hlogD_le : (Real.log (X : ℝ)) ^ D / (Real.log (X : ℝ)) ^ A ≤ 1 / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hlogX_pos A) hlogX_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hlogX_ge1 (by dsimp [A]; omega)
  have hlog2_le : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ A ≤ 1 / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hlogX_pos A) hlogX_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hlogX_ge1 (by dsimp [A]; omega)
  have htermA : 2 * cν ^ 2 * (Finset.sum (Finset.Icc (X - H) X) fun n =>
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => ω (n - m) * (T m - Mfn m)) ^ 2) ≤
      (Real.pi ^ 2 * cν ^ 2 * C₃ * M₁ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * ((H : ℝ) / Real.log (X : ℝ)) := by
    have h1 : 2 * cν ^ 2 * ((Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
          (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (ω k) ^ 2) *
          (M₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A)) ≤
        (Real.pi ^ 2 * cν ^ 2 * C₃ * M₁ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * ((H : ℝ) / Real.log (X : ℝ)) := by
      calc
        2 * cν ^ 2 * ((Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
              (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (ω k) ^ 2) *
              (M₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A))
            ≤ 2 * cν ^ 2 * ((Real.pi ^ 2 / 4) * (2 * (H : ℝ)) *
                (C₃ * (Y : ℝ) * (Real.log (X : ℝ)) ^ D) *
                (M₁ * (Y : ℝ) * ((2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hM1_le : M₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A ≤
                  M₁ * (Y : ℝ) * ((2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) := by
                rw [div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left hlog_inv (by dsimp [M₁]; positivity)
              have hmid : (Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
                    (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (ω k) ^ 2) ≤
                  (Real.pi ^ 2 / 4) * (2 * (H : ℝ)) * (C₃ * (Y : ℝ) * (Real.log (X : ℝ)) ^ D) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hH1_le (by positivity)
                · exact hω_l2
                · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
                · positivity
              exact mul_le_mul hmid hM1_le (by dsimp [M₁]; positivity) (by positivity)
        _ = (Real.pi ^ 2 * cν ^ 2 * C₃ * M₁ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * (H : ℝ) *
              ((Real.log (X : ℝ)) ^ D / (Real.log (X : ℝ)) ^ A) := by ring
        _ ≤ (Real.pi ^ 2 * cν ^ 2 * C₃ * M₁ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * (H : ℝ) *
              (1 / Real.log (X : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hlogD_le (by dsimp [M₁]; positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left herr_sum1 (by positivity)).trans h1
  have htermB : 2 * (Finset.sum (Finset.Icc (X - H) X) fun n =>
        (Finset.sum (Finset.Ioc Y (2 * Y)) fun m => aWt (n - m) * (ν m - cν * T m)) ^ 2) ≤
      (Real.pi ^ 2 * 3 * M₂ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * ((H : ℝ) / Real.log (X : ℝ)) := by
    have h1 : 2 * ((Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
          (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (aWt k) ^ 2) *
          (M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A)) ≤
        (Real.pi ^ 2 * 3 * M₂ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * ((H : ℝ) / Real.log (X : ℝ)) := by
      calc
        2 * ((Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
              (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (aWt k) ^ 2) *
              (M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A))
            ≤ 2 * ((Real.pi ^ 2 / 4) * (2 * (H : ℝ)) *
                (3 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) *
                (M₂ * (Y : ℝ) * ((2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hM2_le : M₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A ≤
                  M₂ * (Y : ℝ) * ((2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) := by
                rw [div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left hlog_inv (by dsimp [M₂]; positivity)
              have hmid : (Real.pi ^ 2 / 4) * ((H : ℝ) + 1) *
                    (Finset.sum (Finset.Icc (X - 3 * Y) (X - Y)) fun k => (aWt k) ^ 2) ≤
                  (Real.pi ^ 2 / 4) * (2 * (H : ℝ)) * (3 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hH1_le (by positivity)
                · exact haWt_l2
                · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
                · positivity
              exact mul_le_mul hmid hM2_le (by dsimp [M₂]; positivity) (by positivity)
        _ = (Real.pi ^ 2 * 3 * M₂ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * (H : ℝ) *
              ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ A) := by ring
        _ ≤ (Real.pi ^ 2 * 3 * M₂ * (2 : ℝ) ^ A) * (Y : ℝ) ^ 2 * (H : ℝ) *
              (1 / Real.log (X : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hlog2_le (by dsimp [M₂]; positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left herr_sum2 (by positivity)).trans h1
  have hE_log1 : (E.card : ℝ) ≤ x6 * (H : ℝ) / Real.log (X : ℝ) := by
    have hcomb : (E.card : ℝ) * (denomConst * (Y : ℝ) ^ 2) ≤
        (numConst * ((H : ℝ) / Real.log (X : ℝ))) * (Y : ℝ) ^ 2 := by
      have hadd := add_le_add htermA htermB
      have htot := hE_sum.trans hadd
      dsimp [numConst]
      linarith
    have hY2pos : 0 < denomConst * (Y : ℝ) ^ 2 := mul_pos hdenom_pos (sq_pos_of_pos hYp)
    rw [show x6 * (H : ℝ) / Real.log (X : ℝ) = (numConst * ((H : ℝ) / Real.log (X : ℝ))) / denomConst by
      dsimp [x6]; ring]
    rw [le_div_iff₀ hdenom_pos]
    have hcancel := le_of_mul_le_mul_right (by linarith : (E.card : ℝ) * denomConst * (Y : ℝ) ^ 2 ≤
      numConst * ((H : ℝ) / Real.log (X : ℝ)) * (Y : ℝ) ^ 2) (sq_pos_of_pos hYp)
    exact hcancel
  have hlog_x1 : (Real.log (X : ℝ)) ^ x1 ≤ Real.log (X : ℝ) := by
    calc
      (Real.log (X : ℝ)) ^ x1 ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hx1le1
      _ = Real.log (X : ℝ) := Real.rpow_one _
  calc
    (E.card : ℝ) ≤ x6 * (H : ℝ) / Real.log (X : ℝ) := hE_log1
    _ ≤ x6 * (H : ℝ) / (Real.log (X : ℝ)) ^ x1 :=
      div_le_div_of_nonneg_left (mul_nonneg hx6.le (Nat.cast_nonneg H))
        (Real.rpow_pos_of_pos hlogX_pos x1) hlog_x1
