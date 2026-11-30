import Mathlib

/-!
Cut of L-goldbach-cut-68d1ccf7423b10d34ac0cf83 (Selberg second moment for
theta under RH on the scale tail x >= 10^19: for 0 < delta <= 10^(-13) with
delta x > 1, the integral over [1, x] of
(theta((1 + delta) t) - theta(t) - delta t)^2 is at most
2.5571 delta log(2.0001/delta) x^2).

This is the tail companion of L-goldbach-cut-165028150be5758c5fb9d421 and the
same reduction applies, with more room in the prime-power premise.

Blocker addressed: the parent is stated for theta, the sum of log p over
primes, while the explicit formula under RH speaks about psi, the sum of the
von Mangoldt function over prime powers. The difference psi - theta lives on
proper prime powers and is unrelated to the zeros.

Two premises, neither implying the parent alone:

* child 1 (the RH content, in the form the explicit formula gives): under RH,
  on the same range, the integral over [1, x] of
  (psi((1 + delta) t) - psi(t) - delta t)^2 is at most
  2.554 delta log(2.0001/delta) x^2.
* child 2 (proper prime powers, no RH): on the same range, the integral over
  [1, x] of ((psi - theta)((1 + delta) t) - (psi - theta)(t))^2 is at most
  delta x^2 / 100000. The diagonal part is about delta x^(3/2) (log x)/6,
  below 3 * 10^(-9) delta x^2 for x >= 10^19; on the tail the windows can be
  long, and the squared mean of the prime-power increment adds about
  delta^2 x^2 / 2, which is at most 5 * 10^(-14) delta x^2.

Combination proved here: write the theta integrand as a - b with a the psi
integrand and b the prime-power integrand; then
(a - b)^2 <= (1001/1000) a^2 + 1001 b^2 from (a + 1000 b)^2 >= 0. Integrate
(all integrands are squares of differences of nonnegative monotone functions,
hence interval integrable) and use log(2.0001/delta) >= 20, so that
1.001 * 2.554 * L + 1001/100000 <= 2.5571 * L.

Cost of the cut: child 1 asks for the constant 2.554 instead of 2.5571, a
strengthening by about 0.12 percent, which pays for the prime powers.
-/

-- child 1 zh: RH 内容（ψ 形式，尾段）：在 RH 下，x ≥ 10^19 时 (ψ((1+δ)t) − ψ(t) − δt)² 在 [1,x] 上的积分不超过 2.554·δ·log(2.0001/δ)·x²。
-- child 1 en: RH content in psi form on the tail: under RH, for x >= 10^19, the integral over [1, x] of (psi((1 + delta) t) - psi(t) - delta t)^2 is at most 2.554 delta log(2.0001/delta) x^2.
-- child 2 zh: 真素数幂部分（无 RH，尾段）：x ≥ 10^19 时 ((ψ−θ)((1+δ)t) − (ψ−θ)(t))² 在 [1,x] 上的积分不超过 δ·x²/100000。
-- child 2 en: Proper prime powers on the tail (no RH): for x >= 10^19, the integral over [1, x] of ((psi - theta)((1 + delta) t) - (psi - theta)(t))^2 is at most delta x^2 / 100000.

theorem Conjectures.Cuts.Cutc8ad00f5a4fc84ee01edd269
    (h₁ : (RiemannHypothesis → ∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → (10 : ℝ) ^ (19 : ℕ) ≤ x → (0 : ℝ) < δ → δ ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < δ * x →
      ∫ (t : ℝ) in (1 : ℝ)..x, (Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.psi t - δ * t) ^ (2 : ℕ)
        ≤ (2554 / 1000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ (2 : ℕ)))
    (h₂ : (∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → (10 : ℝ) ^ (19 : ℕ) ≤ x → (0 : ℝ) < δ → δ ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < δ * x →
      ∫ (t : ℝ) in (1 : ℝ)..x, (Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.theta (((1 : ℝ) + δ) * t) - (Chebyshev.psi t - Chebyshev.theta t)) ^ (2 : ℕ)
        ≤ (1 / 100000 : ℝ) * δ * x ^ (2 : ℕ))) : (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (10 : ℝ) ^ (19 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) := by
  intro rh x δ hx1 hx2 hδ hδ2 hδx
  have p1 := h₁ rh x δ hx1 hx2 hδ hδ2 hδx
  have p2 := h₂ x δ hx1 hx2 hδ hδ2 hδx
  have hx0 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by norm_num
    linarith
  have hI : Set.uIcc (1 : ℝ) x = Set.Icc 1 x := Set.uIcc_of_le hx0
  have sqint : ∀ m m' : ℝ → ℝ, Monotone m → Monotone m' → (∀ t, 1 ≤ t → 0 ≤ m t) →
      (∀ t, 1 ≤ t → 0 ≤ m' t) →
      IntervalIntegrable (fun t => (m t - m' t) ^ (2 : ℕ)) MeasureTheory.volume 1 x := by
    intro m m' hm hm' h0 h0'
    have e : (fun t => (m t - m' t) ^ (2 : ℕ))
        = fun t => (m * m) t - 2 * (m * m') t + (m' * m') t := by
      funext t
      simp only [Pi.mul_apply]
      ring
    have on0 : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 ≤ m t := fun t ht => h0 t (by rw [hI] at ht; exact ht.1)
    have on0' : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 ≤ m' t := fun t ht => h0' t (by rw [hI] at ht; exact ht.1)
    have i1 := ((hm.monotoneOn (Set.uIcc 1 x)).mul (hm.monotoneOn _) on0 on0).intervalIntegrable
      (μ := MeasureTheory.volume)
    have i2 := ((hm.monotoneOn (Set.uIcc 1 x)).mul (hm'.monotoneOn _) on0 on0').intervalIntegrable
      (μ := MeasureTheory.volume)
    have i3 := ((hm'.monotoneOn (Set.uIcc 1 x)).mul (hm'.monotoneOn _) on0' on0').intervalIntegrable
      (μ := MeasureTheory.volume)
    rw [e]
    exact (i1.sub (i2.const_mul 2)).add i3
  have hscale : Monotone fun t : ℝ => ((1 : ℝ) + δ) * t :=
    fun a b hab => mul_le_mul_of_nonneg_left hab (by linarith)
  have mps : Monotone fun t : ℝ => Chebyshev.psi (((1 : ℝ) + δ) * t) := Chebyshev.psi_mono.comp hscale
  have mts : Monotone fun t : ℝ => Chebyshev.theta (((1 : ℝ) + δ) * t) :=
    Chebyshev.theta_mono.comp hscale
  have mlin : Monotone fun t : ℝ => δ * t := fun a b hab => mul_le_mul_of_nonneg_left hab hδ.le
  have iA : IntervalIntegrable
      (fun t => (Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.psi t - δ * t) ^ (2 : ℕ))
      MeasureTheory.volume 1 x := by
    have h := sqint (fun t => Chebyshev.psi (((1 : ℝ) + δ) * t)) (fun t => Chebyshev.psi t + δ * t)
      mps (Chebyshev.psi_mono.add mlin) (fun t _ => Chebyshev.psi_nonneg _)
      (fun t ht => add_nonneg (Chebyshev.psi_nonneg _) (mul_nonneg hδ.le (by linarith)))
    refine h.congr ?_
    intro t _
    dsimp only
    ring
  have iB : IntervalIntegrable
      (fun t => (Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.theta (((1 : ℝ) + δ) * t)
        - (Chebyshev.psi t - Chebyshev.theta t)) ^ (2 : ℕ)) MeasureTheory.volume 1 x := by
    have h := sqint (fun t => Chebyshev.psi (((1 : ℝ) + δ) * t) + Chebyshev.theta t)
      (fun t => Chebyshev.theta (((1 : ℝ) + δ) * t) + Chebyshev.psi t)
      (mps.add Chebyshev.theta_mono) (mts.add Chebyshev.psi_mono)
      (fun t _ => add_nonneg (Chebyshev.psi_nonneg _) (Chebyshev.theta_nonneg _))
      (fun t _ => add_nonneg (Chebyshev.theta_nonneg _) (Chebyshev.psi_nonneg _))
    refine h.congr ?_
    intro t _
    dsimp only
    ring
  have iC : IntervalIntegrable
      (fun t => (Chebyshev.theta (((1 : ℝ) + δ) * t) - Chebyshev.theta t - δ * t) ^ (2 : ℕ))
      MeasureTheory.volume 1 x := by
    have h := sqint (fun t => Chebyshev.theta (((1 : ℝ) + δ) * t)) (fun t => Chebyshev.theta t + δ * t)
      mts (Chebyshev.theta_mono.add mlin) (fun t _ => Chebyshev.theta_nonneg _)
      (fun t ht => add_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg hδ.le (by linarith)))
    refine h.congr ?_
    intro t _
    dsimp only
    ring
  have mono := intervalIntegral.integral_mono_on hx0 iC
    ((iA.const_mul (1001 / 1000 : ℝ)).add (iB.const_mul (1001 : ℝ)))
    (fun t _ => by
      nlinarith [sq_nonneg ((Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.psi t - δ * t)
        + 1000 * (Chebyshev.psi (((1 : ℝ) + δ) * t) - Chebyshev.theta (((1 : ℝ) + δ) * t)
          - (Chebyshev.psi t - Chebyshev.theta t)))])
  rw [intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  have hL : (20 : ℝ) ≤ Real.log ((20001 / 10000 : ℝ) / δ) := by
    have hpos : (0 : ℝ) < (20001 / 10000 : ℝ) / δ := by positivity
    rw [Real.le_log_iff_exp_le hpos]
    have he : Real.exp 20 ≤ (3 : ℝ) ^ (20 : ℕ) := by
      have h1 : Real.exp 20 = Real.exp 1 ^ (20 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h1]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have hbig : (3 : ℝ) ^ (20 : ℕ) ≤ (20001 / 10000 : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      have h3 : (3 : ℝ) ^ (20 : ℕ) * δ ≤ (3 : ℝ) ^ (20 : ℕ) * ((1 : ℝ) / (10 : ℝ) ^ (13 : ℕ)) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h4 : (3 : ℝ) ^ (20 : ℕ) * ((1 : ℝ) / (10 : ℝ) ^ (13 : ℕ)) ≤ 20001 / 10000 := by norm_num
      linarith
    linarith
  have hy : (0 : ℝ) ≤ δ * x ^ (2 : ℕ) := by positivity
  have hprod : (0 : ℝ) ≤ δ * x ^ (2 : ℕ) * (Real.log ((20001 / 10000 : ℝ) / δ) - 20) :=
    mul_nonneg hy (by linarith)
  nlinarith [mono, p1, p2, hprod, hy]
