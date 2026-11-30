import Mathlib

/-!
Cut of L-goldbach-cut-ecc49321b47da9fbbe2a2b95 (fixed-105 major arcs on D*,
upper side: actual major-arc real integral at most Moebius model + 33n/20).

Blocker addressed: the parent mixes three unrelated difficulties in one
inequality, namely (a) the geometry of the arcs on the circle, (b) the
distribution of primes in progressions to moduli up to 105 near 10^19, and
(c) the size of the geometric-sum model. A direct proof has to do all three at
once, and the trivial bound (sup of S squared times the measure of the arcs)
is off by four orders of magnitude.

Notation: e(x) = exp(2 pi i x), S(alpha) = sum of Lambda(k) e(k alpha) over
k up to n, V(beta) = sum of e(k beta) over k up to n, M_q = mu(q)/phi(q) V,
and h_q = 105/(q n). Arcs are indexed by 1 <= q <= 105 and reduced a < q.

Three premises, none implying the parent alone:

* child 1 (geometry only, no primes): the integral over the part of the arcs
  inside the unit interval is at most the sum over (q, a) of the window
  integrals over beta in [-h_q, h_q] of S(a/q + beta)^2 e(-n(a/q + beta)).
  Inputs: Farey separation of the centres, 105 (q + s) < n, and periodicity
  to glue the two half arcs of q = 1 at 0 and 1.
* child 2 (the analytic input): the total L2 distance U between S and the
  model on the windows is at most n/10. This is where an explicit bound for
  psi(x; q, a) (Bennett, Martin, O Bryant, Rechnitzer, arXiv 1802.00085) and
  Abel summation enter; the route notes FR-9011 to FR-9013 estimate U/n < 3/40.
* child 3 (elementary, no primes): the total model energy V on the windows is
  at most 6 n. Each window lies inside one period, the full-period mean square
  of V is n, and the sum of mu(q)^2/phi(q) over q <= 105 is about 5.9824.

Combination proved here: on each window, with d = S - M and a unimodular
phase c, Re((S^2 - M^2) c) <= |d|^2 + 2 |M| |d| <= (35/4) |d|^2 + (4/31) |M|^2,
using (31 |d| - 4 |M|)^2 >= 0. Integrating and summing gives
major - model <= (35/4) U + (4/31) V <= (35/40 + 24/31) n = (2045/1240) n,
and 2045/1240 <= 33/20 = 2046/1240. The weight 31/4 is the rational choice
next to sqrt(60), the optimum of the Cauchy-Schwarz form A >= A0 - 2 sqrt(UV) - U
in the route notes (FR-9014), so no integral Cauchy-Schwarz is needed.

Difference from a one-premise reduction: U and V are separate closed targets
with their own constants, and the arc geometry is isolated from both, so the
BMOR input is needed for child 2 only.

Reference used: route notes research/problems/goldbach/routes/finite-rfc-third
(section Fixed major arcs) of this repository for the U, V budget.
-/

-- child 1 zh: 弧几何：单位区间内主弧上的积分实部不超过各 (q,a) 窗口积分实部之和（Farey 分离与周期性，不涉及素数）。
-- child 1 en: Arc geometry: the real integral over the arcs inside the unit interval is at most the sum over (q, a) of the window integrals of S(a/q + beta)^2 e(-n(a/q + beta)); no prime input.
-- child 2 zh: 逼近能量：各窗口上 S 与莫比乌斯模型之差的平方模积分总和不超过 n/10（算术级数素数分布的显式输入）。
-- child 2 en: Approximation energy: the sum over windows of the integral of |S(a/q + beta) - mu(q)/phi(q) V(beta)|^2 is at most n/10 (explicit primes in progressions input).
-- child 3 zh: 模型能量：各窗口上莫比乌斯模型平方模的积分总和不超过 6n（初等估计，不涉及素数）。
-- child 3 en: Model energy: the sum over windows of the integral of |mu(q)/phi(q) V(beta)|^2 is at most 6n; elementary, no prime input.

theorem Conjectures.Cuts.Cut58ca4ad8fdff53030ef36c23
    (h₁ : (have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E (↑k * t);
      have arcs : ℕ → Set ℝ := fun (n : ℕ) => {t : ℝ | ∃ (q : ℕ) (a : ℕ) (z : ℤ), (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ a.Coprime q ∧ |t - (↑a / ↑q + ↑z)| ≤ (105 : ℝ) / (↑q * ↑n)};
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        (∫ (t : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n, S n t ^ (2 : ℕ) * E (-↑n * t)).re ≤
          ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
            (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
              S n (↑a / ↑q + b) ^ (2 : ℕ) * E (-↑n * (↑a / ↑q + b))).re))
    (h₂ : (have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E (↑k * t);
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
          (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖S n (↑a / ↑q + b) - (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
          ≤ (↑n : ℝ) / (10 : ℝ)))
    (h₃ : (have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
          (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
          ≤ (6 : ℝ) * (↑n : ℝ))) : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) =>   ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x6 ∈ Finset.range x5 with x6.Coprime x5,       have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4);       (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x5, x2 x5 x9 ^ (2 : ℕ) * x1 (-↑x5 * x9)).re ≤ x4 x5 + (33 / 20 : ℝ) * ↑x5) := by
  have arc : ∀ (f m c : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous f → Continuous m → Continuous c →
      (∀ x, ‖c x‖ = 1) →
      (∫ x in a..b, f x ^ (2 : ℕ) * c x).re ≤
        (∫ x in a..b, m x ^ (2 : ℕ) * c x).re
          + (35 / 4 : ℝ) * (∫ x in a..b, ‖f x - m x‖ ^ (2 : ℕ))
          + (4 / 31 : ℝ) * (∫ x in a..b, ‖m x‖ ^ (2 : ℕ)) := by
    intro f m c a b hab hf hm hc hc1
    have hF : Continuous fun x => f x ^ (2 : ℕ) * c x := by fun_prop
    have hM : Continuous fun x => m x ^ (2 : ℕ) * c x := by fun_prop
    have hD : Continuous fun x => ‖f x - m x‖ ^ (2 : ℕ) := by fun_prop
    have hN : Continuous fun x => ‖m x‖ ^ (2 : ℕ) := by fun_prop
    have reF : (∫ x in a..b, f x ^ (2 : ℕ) * c x).re
        = ∫ x in a..b, (f x ^ (2 : ℕ) * c x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm
    have reM : (∫ x in a..b, m x ^ (2 : ℕ) * c x).re
        = ∫ x in a..b, (m x ^ (2 : ℕ) * c x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hM.intervalIntegrable a b)).symm
    have hFre : Continuous fun x => (f x ^ (2 : ℕ) * c x).re :=
      Complex.continuous_re.comp hF
    have hMre : Continuous fun x => (m x ^ (2 : ℕ) * c x).re :=
      Complex.continuous_re.comp hM
    have hR : Continuous fun x => (m x ^ (2 : ℕ) * c x).re
        + (35 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ) + (4 / 31 : ℝ) * ‖m x‖ ^ (2 : ℕ) := by
      fun_prop
    have point : ∀ x, (f x ^ (2 : ℕ) * c x).re ≤ (m x ^ (2 : ℕ) * c x).re
        + (35 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ) + (4 / 31 : ℝ) * ‖m x‖ ^ (2 : ℕ) := by
      intro x
      have e1 : f x ^ (2 : ℕ) * c x - m x ^ (2 : ℕ) * c x
          = ((f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)) * c x := by ring
      have e2 : (f x ^ (2 : ℕ) * c x).re - (m x ^ (2 : ℕ) * c x).re
          = (((f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)) * c x).re := by
        rw [← Complex.sub_re, e1]
      have b1 : (((f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)) * c x).re
          ≤ ‖((f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)) * c x‖ :=
        Complex.re_le_norm _
      have b2 : ‖((f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)) * c x‖
          ≤ ‖f x - m x‖ ^ (2 : ℕ) + 2 * ‖m x‖ * ‖f x - m x‖ := by
        rw [norm_mul, hc1 x, mul_one]
        calc ‖(f x - m x) ^ (2 : ℕ) + 2 * m x * (f x - m x)‖
            ≤ ‖(f x - m x) ^ (2 : ℕ)‖ + ‖2 * m x * (f x - m x)‖ := norm_add_le _ _
          _ = ‖f x - m x‖ ^ (2 : ℕ) + 2 * ‖m x‖ * ‖f x - m x‖ := by
            rw [norm_pow, norm_mul, norm_mul]
            simp
      have b3 : 2 * ‖m x‖ * ‖f x - m x‖
          ≤ (31 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ) + (4 / 31 : ℝ) * ‖m x‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (31 * ‖f x - m x‖ - 4 * ‖m x‖)]
      linarith
    rw [reF, reM]
    calc (∫ x in a..b, (f x ^ (2 : ℕ) * c x).re)
        ≤ ∫ x in a..b, ((m x ^ (2 : ℕ) * c x).re
            + (35 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ) + (4 / 31 : ℝ) * ‖m x‖ ^ (2 : ℕ)) :=
          intervalIntegral.integral_mono_on hab (hFre.intervalIntegrable a b)
            (hR.intervalIntegrable a b) (fun x _ => point x)
      _ = (∫ x in a..b, (m x ^ (2 : ℕ) * c x).re)
            + (35 / 4 : ℝ) * (∫ x in a..b, ‖f x - m x‖ ^ (2 : ℕ))
            + (4 / 31 : ℝ) * (∫ x in a..b, ‖m x‖ ^ (2 : ℕ)) := by
          have i1 : IntervalIntegrable (fun x => (m x ^ (2 : ℕ) * c x).re
              + (35 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ)) MeasureTheory.volume a b :=
            (hMre.add (continuous_const.mul hD)).intervalIntegrable a b
          have i2 : IntervalIntegrable (fun x => (4 / 31 : ℝ) * ‖m x‖ ^ (2 : ℕ))
              MeasureTheory.volume a b :=
            (continuous_const.mul hN).intervalIntegrable a b
          have i3 : IntervalIntegrable (fun x => (35 / 4 : ℝ) * ‖f x - m x‖ ^ (2 : ℕ))
              MeasureTheory.volume a b :=
            (continuous_const.mul hD).intervalIntegrable a b
          rw [intervalIntegral.integral_add i1 i2,
            intervalIntegral.integral_add (hMre.intervalIntegrable a b) i3,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only at h₁ h₂ h₃ ⊢
  intro n hC h30 hX
  have p1 := h₁ n hC h30 hX
  have p2 := h₂ n hC h30 hX
  have p3 := h₃ n hC h30 hX
  have hn : (0 : ℝ) ≤ (↑n : ℝ) := Nat.cast_nonneg n
  refine p1.trans ?_
  have step : ∀ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∀ a ∈ Finset.filter (fun a => a.Coprime q) (Finset.range q),
      (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
        (∑ k ∈ Finset.Icc (1 : ℕ) n, (↑(ArithmeticFunction.vonMangoldt k) : ℂ) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * (↑a / ↑q + b))) * Complex.I)) ^ (2 : ℕ)
          * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑n * (↑a / ↑q + b))) * Complex.I)).re
      ≤ (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
          ((↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * b)) * Complex.I)) ^ (2 : ℕ)
            * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑n * (↑a / ↑q + b))) * Complex.I)).re
        + (35 / 4 : ℝ) * (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖(∑ k ∈ Finset.Icc (1 : ℕ) n, (↑(ArithmeticFunction.vonMangoldt k) : ℂ) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * (↑a / ↑q + b))) * Complex.I))
              - (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * b)) * Complex.I)‖ ^ (2 : ℕ))
        + (4 / 31 : ℝ) * (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * b)) * Complex.I)‖ ^ (2 : ℕ)) := by
    intro q _ a _
    have hw : (0 : ℝ) ≤ (105 : ℝ) / (↑q * ↑n) := by positivity
    have hfc : Continuous fun (b : ℝ) => ∑ k ∈ Finset.Icc (1 : ℕ) n, (↑(ArithmeticFunction.vonMangoldt k) : ℂ) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * (↑a / ↑q + b))) * Complex.I) := by
      fun_prop
    have hmc : Continuous fun (b : ℝ) => (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * b)) * Complex.I) := by
      fun_prop
    have hcc : Continuous fun (b : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (-↑n * (↑a / ↑q + b))) * Complex.I) := by
      fun_prop
    have key := arc _ _ _
      (-((105 : ℝ) / (↑q * ↑n))) ((105 : ℝ) / (↑q * ↑n)) (by linarith) hfc hmc hcc
      (fun b => Complex.norm_exp_ofReal_mul_I _)
    exact key
  refine (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => step q hq a ha).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith
