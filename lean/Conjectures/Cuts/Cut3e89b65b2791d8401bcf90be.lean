import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Cut of L-goldbach-cut-ebce8481a6aa09f9c6a3c44d, the model integral bound
M(n) ≤ 2 Re ∫ Fs + ε n, into a prime side and a purely integer side.

M̃(n) replaces the prime log weight th p in M(n) by the mod 30 density weight
15/4 · [gcd(x, 30) = 1] on every integer x of the central window. Since the target weight
[gcd(n + 2j - 2 - x, 30) = 1] depends only on x mod 30, M(n) - M̃(n) is a sum over the eight
reduced classes r mod 30 of (log mass of primes ≡ r in the window - |I|/8) times a bounded factor.
-/

-- child 1 zh: 素数侧（等差数列素数定理）：对每个 ε>0，充分大的偶数 n 满足 M(n) ≤ M̃(n) + ε·n，其中 M̃ 把 M 中素数的对数权换成整数的模 30 密度权 15/4·[gcd(x,30)=1]。中心窗内落在每个模 30 既约类中的素数对数质量都是 |I|/8 + o(n)（Mathlib 的 tendsto_sum_log_prime_modEq_div_atTop），而目标权只依赖 x 模 30，故差为 o(n)。
-- child 1 en: Prime side (prime number theorem in progressions): for every ε>0 and every large even n, M(n) ≤ M̃(n) + ε·n, where M̃ replaces the prime log weight in M by the mod 30 density weight 15/4·[gcd(x,30)=1] on integers. The prime log mass of the central window in each reduced class mod 30 is |I|/8 + o(n) (tendsto_sum_log_prime_modEq_div_atTop in Mathlib), and the target weight depends only on x mod 30, so the difference is o(n).
-- child 2 zh: 纯整数侧（加权奇异级数）：对每个 ε>0，充分大的偶数 n 满足 M̃(n) ≤ 2·Re∫₀¹ Fs + ε·n。两边都不含素数：M̃ 是 |I| 乘模 30 局部因子之和，Re∫Fs 是 Ramanujan 和与 Dirichlet 核权重组成的加权截断奇异级数乘 |I|。
-- child 2 en: Integer side (weighted singular series): for every ε>0 and every large even n, M̃(n) ≤ 2·Re∫₀¹ Fs + ε·n. Neither side involves primes: M̃ is |I| times a sum of mod 30 local factors, and Re∫Fs is a weighted truncated singular series built from Ramanujan sums and Dirichlet kernel weights, times |I|.

theorem Conjectures.Cuts.Cut3e89b65b2791d8401bcf90be
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have th : ℕ → ℝ := fun (k : ℕ) => if Nat.Prime k then Real.log ↑k else (0 : ℝ);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      (∑ p ∈ I, ∑ j ∈ Finset.range (3 : ℕ), th p * if (n + (2 : ℕ) * j - (2 : ℕ) - p).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤
        (∑ x ∈ I, ∑ j ∈ Finset.range (3 : ℕ), (if x.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (n + (2 : ℕ) * j - (2 : ℕ) - x).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) + ε * ↑n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have e : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have Fs : ℝ → ℂ := fun (α : ℝ) => ∑ q ∈ Finset.Icc (1 : ℕ) Q, ∑ a ∈ Finset.range (q + (1 : ℕ)) with a.Coprime q,
        if |α - ↑a / ↑q| ≤ ↑Q / (↑q * ↑n) then
          ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ) * ∑ x ∈ I, e (↑x * (α - ↑a / ↑q))) *
            ∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * (α - ↑a / ↑q))) *
            ∑ j ∈ Finset.range (3 : ℕ), e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * α))
        else (0 : ℂ);
      (∑ x ∈ I, ∑ j ∈ Finset.range (3 : ℕ), (if x.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (n + (2 : ℕ) * j - (2 : ℕ) - x).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤
        (2 : ℝ) * (∫ α in (0 : ℝ)..(1 : ℝ), Fs α).re + ε * ↑n) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ Finset.Icc (1 : ℕ) x10, ∑ x13 ∈ Finset.range (x12 + (1 : ℕ)) with x13.Coprime x12, if |x11 - ↑x13 / ↑x12| ≤ ↑x10 / (↑x12 * ↑x4) then ((↑(ArithmeticFunction.moebius x12) ^ (2 : ℕ) / ↑x12.totient ^ (2 : ℕ) * ∑ x14 ∈ x9, x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x14 - (2 : ℕ)) * x11)) else (0 : ℂ);             (∑ x12 ∈ x9, ∑ x13 ∈ Finset.range (3 : ℕ), x7 x12 * if (x4 + (2 : ℕ) * x13 - (2 : ℕ) - x12).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x12).re + x1 * ↑x4) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hA := hN₁ n (le_trans (le_max_left _ _) hn) hEven
  have hB := hN₂ n (le_trans (le_max_right _ _) hn) hEven
  dsimp only at hA hB ⊢
  linarith
