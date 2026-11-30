import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2

open Finset hiding tsum_subtype
open Filter MeasureTheory
open scoped Topology

-- child 1 en: For integers above ten to the nineteenth, the sum of log p over primes strictly below n is at least (1 - 0.0000002) times n.
-- child 1 zh: 对大于十的十九次方的整数 n，严格小于 n 的素数的对数和至少为 n 的 0.9999998 倍。
-- child 2 en: Above ten to the nineteenth the upper Chebyshev error theta(t) - t is at most one millionth of t divided by log t.
-- child 2 zh: 对大于十的十九次方的实数 t，切比雪夫函数超过 t 的误差至多为 t 除以自然对数后的一百万分之一。

theorem Conjectures.Cuts.Cutf49ecabc459661c4a51964f0
    (hLower : ∀ n : ℕ, 10 ^ 19 < n →
      (1 - 2e-7 : ℝ) * n ≤ ∑ p ∈ (range n).filter Nat.Prime, Real.log (p : ℝ))
    (hUpper : ∀ t : ℝ, 10 ^ 19 < t →
      Chebyshev.theta t - t ≤ 1e-6 * t / Real.log t) : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x2 → (19 : ℝ) * Real.log (10 : ℝ) < Real.log ↑x2 → Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log ↑x2) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x6 ∈ Finset.range x2 with Nat.Prime x6, (1 : ℝ) / ↑x6) := by
  dsimp only
  intro n hn _ _
  have hnR : (10 : ℝ) ^ 19 < n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hlog (t : ℝ) (ht : (n : ℝ) ≤ t) : 1 < Real.log t := by
    apply (Real.lt_log_iff_exp_lt (by linarith : 0 < t)).2
    linarith [Real.exp_one_lt_three]
  let S := fun x : ℝ => ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p
  let R := ∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / p
  let T := ∑ p ∈ (range n).filter Nat.Prime, Real.log (p : ℝ)
  let θ := GoldbachMertensSum.theta
  let w := GoldbachMertensSum.w
  let g := GoldbachMertensSum.g
  have hθ (t : ℝ) : θ t = Chebyshev.theta t := by
    have hset : Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ := by
      ext p
      simp only [mem_Icc, mem_Ioc]
      omega
    simp only [θ, GoldbachMertensSum.theta, Chebyshev.theta, hset]
  have hprefix (f : ℕ → ℝ) :
      (∑ p ∈ (Ioc 0 n).filter Nat.Prime, f p) =
      (∑ p ∈ (range n).filter Nat.Prime, f p) + (if n.Prime then f n else 0) := by
    have heq : (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_Ioc, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, h⟩
        exact ⟨by omega, h⟩
      · rintro ⟨hp, h⟩
        exact ⟨⟨h.pos, by omega⟩, h⟩
    simp only [heq, sum_filter, sum_range_succ]
  -- At a prime n, log n times w n gives exactly the missing reciprocal.
  have hleft :
      (θ n - (n : ℝ)) * w n - (S n - R) = (T - (n : ℝ)) * w n := by
    have hs : S n = R + (if n.Prime then 1 / (n : ℝ) else 0) := by
      simpa only [S, R, Nat.floor_natCast] using hprefix (fun p => 1 / (p : ℝ))
    have ht : θ n = T + (if n.Prime then Real.log (n : ℝ) else 0) := by
      rw [hθ]
      simpa only [Chebyshev.theta, T, Nat.floor_natCast] using hprefix (fun p => Real.log (p : ℝ))
    rw [hs, ht]
    by_cases hp : n.Prime
    · simp only [hp, ite_true, w, GoldbachMertensSum.w]
      field_simp [(show (n : ℝ) ≠ 0 by linarith), (show Real.log (n : ℝ) ≠ 0 by linarith [hlog n le_rfl])]
      ring
    · simp [hp]
  have hLow : -(2e-7 : ℝ) / Real.log n ≤ (T - (n : ℝ)) * w n := by
    have hp : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) (by linarith [hlog n le_rfl])
    change _ ≤ (T - (n : ℝ)) * (1 / ((n : ℝ) * Real.log n))
    rw [mul_one_div, le_div_iff₀ hp]
    have he : -(2e-7 : ℝ) / Real.log n * ((n : ℝ) * Real.log n) = -(2e-7 : ℝ) * n := by
      field_simp [(show Real.log (n : ℝ) ≠ 0 by linarith [hlog n le_rfl])]
    rw [he]
    have := hLower n hn
    change (1 - 2e-7 : ℝ) * n ≤ T at this
    linarith
  -- The primitive of k is minus two millionths divided by the logarithm.
  let k := fun t : ℝ => (2e-6 : ℝ) / (t * Real.log t ^ 2)
  have hfinite (b : ℝ) (hab : (n : ℝ) ≤ b) :
      S b - Real.log (Real.log b) ≤ R - Real.log (Real.log n) + 2.2e-6 / Real.log n := by
    have hIntTheta : IntervalIntegrable (fun t => θ t * g t) volume n b := GoldbachMertensSum.theta_mul_g_integrable hn2 hab
    have hIntSmooth : IntervalIntegrable (fun t : ℝ => t * g t) volume n b := GoldbachMertensSmooth.baseline_integrable hn2 hab
    have hIntDelta : IntervalIntegrable (fun t => (θ t - t) * g t) volume n b := by
      simpa only [sub_mul] using hIntTheta.sub hIntSmooth
    have hk : ContinuousOn k (Set.Icc (n : ℝ) b) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hL : Real.log t ≠ 0 := by linarith [hlog t ht.1]
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ hL)
      unfold k
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIntK : IntervalIntegrable k volume n b := hk.intervalIntegrable_of_Icc hab
    have hmaj (t : ℝ) (ht : t ∈ Set.Icc (n : ℝ) b) : (θ t - t) * g t ≤ k t := by
      have hL := hlog t ht.1
      have ht0 : 0 < t := by linarith [ht.1]
      have hg : 0 ≤ g t := by
        change 0 ≤ (Real.log t + 1) / (t^2 * Real.log t ^ 2)
        positivity
      calc
        _ ≤ (1e-6 * t / Real.log t) * g t := by
          rw [hθ]
          exact mul_le_mul_of_nonneg_right (hUpper t (hnR.trans_le ht.1)) hg
        _ ≤ k t := by
          change _ * ((Real.log t + 1) / (t^2 * Real.log t ^ 2)) ≤ 2e-6 / (t * Real.log t ^ 2)
          field_simp [ht0, (show 0 < Real.log t by linarith)]
          nlinarith
    have hkderiv (t : ℝ) (ht : t ∈ Set.uIcc (n : ℝ) b) :
        HasDerivAt (fun x : ℝ => -(2e-6 : ℝ) / Real.log x) (k t) t := by
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hL : Real.log t ≠ 0 := by linarith [hlog t ht.1]
      convert (hasDerivAt_const t (-(2e-6 : ℝ))).div (Real.hasDerivAt_log ht0) hL using 1
      unfold k
      field_simp
      ring
    have hI := intervalIntegral.integral_mono_on hab hIntDelta hIntK hmaj
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hkderiv hIntK] at hI
    have hright : (θ b - b) * w b ≤ 2e-6 / Real.log b := by
      have hLb := hlog b hab
      have hb : 0 < b := by linarith
      have hw : 0 ≤ w b := by
        change 0 ≤ 1 / (b * Real.log b)
        positivity
      calc
        _ ≤ (1e-6 * b / Real.log b) * w b := by
          rw [hθ]
          exact mul_le_mul_of_nonneg_right (hUpper b (hnR.trans_le hab)) hw
        _ ≤ _ := by
          change _ * (1 / (b * Real.log b)) ≤ _
          field_simp [hb, (show 0 < Real.log b by linarith)]
          nlinarith
    have hsums : S n + (∑ p ∈ (Ioc n ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) = S b := by
      have hnb : n ≤ ⌊b⌋₊ := (Nat.le_floor hab)
      have he : Ioc 0 n ∪ Ioc n ⌊b⌋₊ = Ioc 0 ⌊b⌋₊ := by
        ext p
        simp only [mem_union, mem_Ioc]
        omega
      have hd : Disjoint (Ioc 0 n) (Ioc n ⌊b⌋₊) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        exact (not_lt_of_ge (mem_Ioc.mp hp).2) (mem_Ioc.mp hq).1
      simp only [S, Nat.floor_natCast, sum_filter, ← sum_union hd, he]
    have hA := GoldbachMertensSum.abel_reciprocal_sum hn2 hab
    simp only [Nat.floor_natCast] at hA
    change _ = θ b * w b - θ n * w n + ∫ t in (n : ℝ)..b, θ t * g t at hA
    have hB : b * w b - (n : ℝ) * w n + (∫ t in (n : ℝ)..b, t * g t) =
        Real.log (Real.log b) - Real.log (Real.log n) := GoldbachMertensSmooth.baseline hn2 hab
    have hSub : (∫ t in (n : ℝ)..b, (θ t - t) * g t) =
        (∫ t in (n : ℝ)..b, θ t * g t) - ∫ t in (n : ℝ)..b, t * g t := by
      simp only [sub_mul]
      exact intervalIntegral.integral_sub hIntTheta hIntSmooth
    rw [hSub] at hI
    simp only [sub_mul] at hright hleft hLow
    simp only [div_eq_mul_inv] at hI hright hLow ⊢
    linarith only [hsums, hA, hB, hI, hright, hleft, hLow]
  have hM : Mertens.M = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℕ)) + 1 / (p : ℕ) : ℝ) := by
    rw [Mertens.M.eq, Mertens.γ.eq_eulerMascheroni]
    congr 1
    trans ∑' p : ℕ, ({p : ℕ | p.Prime} : Set ℕ).indicator
      (fun q : ℕ => Real.log (1 - 1 / (q : ℝ)) + 1 / (q : ℝ)) p
    · apply tsum_congr
      intro p
      by_cases hp : p.Prime <;> simp [Set.indicator, hp]
    · exact (tsum_subtype {p : ℕ | p.Prime}
        (fun p : ℕ => Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))).symm
  have hErr : Tendsto Mertens.E₂p atTop (𝓝 (0 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hLim : Tendsto (fun b => S b - Real.log (Real.log b)) atTop (𝓝 Mertens.M) := by
    simpa only [Mertens.E₂p, sub_add_cancel, zero_add] using hErr.add_const Mertens.M
  have h := le_of_tendsto hLim ((eventually_ge_atTop (n : ℝ)).mono fun b hb => hfinite b hb)
  rw [hM] at h
  change Real.log (Real.log n) + _ - _ ≤ R
  have hbudget : (2.2e-6 : ℝ) / Real.log n ≤ 2964e-9 / Real.log n :=
    div_le_div_of_nonneg_right (by norm_num) (by linarith [hlog n le_rfl])
  linarith only [h, hbudget]
