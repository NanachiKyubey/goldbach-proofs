import Mathlib

-- child 1 zh: 约化：在 GRH 下，对 x ≥ 100、q ≥ 3、(a, q) = 1、q² < x 与 0 < δ ≤ 1/10，若每个整除 q 且 d ≥ 3 的模 d 本原特征的光滑和（y = x·e^δ，截断函数同已验证的光滑显式公式）的范数不超过 B，则 ψ(x; q, a) − x/φ(q) ≤ [x(e^{2δ} − 1) + √X·log²X/(8π)]/φ(q) + (1 − 1/φ(q))·(ω(q)·log X + B)，其中 X = x·e^{2δ}。证明用光滑优函数、特征正交、对主特征用 Schoenfeld 界（其假设由 GRH 在模 1 处给出），以及光滑和的本原化损失 ω(q)·log X。
-- child 1 en: Reduction: under GRH, for x ≥ 100, q ≥ 3, (a, q) = 1, q² < x and 0 < δ ≤ 1/10, if the smoothed sum (y = x·e^δ, with the cutoff of the verified smoothed explicit formula) of every primitive character modulo a divisor d ≥ 3 of q has norm at most B, then ψ(x; q, a) − x/φ(q) ≤ [x(e^{2δ} − 1) + √X·log²X/(8π)]/φ(q) + (1 − 1/φ(q))·(ω(q)·log X + B), where X = x·e^{2δ}. Proof: smoothed majorant, character orthogonality, the Schoenfeld bound for the principal character (its hypothesis is GRH at modulus 1), and the primitive reduction loss ω(q)·log X for smoothed sums.
-- child 2 zh: 单个本原特征的光滑和：在 GRH 下，对模 d ≥ 3 的本原特征、y ≥ 2、0 < δ ≤ 1/10，光滑和的范数不超过 √y·e^{δ/2}·W + 16(log(d·y/δ) + 4)² + 1，其中 W = log(1/δ)(log(1/δ) + 2 log d)/(2π) + (11/5) log d + 11。证明用已验证的光滑显式公式（取足够大的 T 使尾项不超过 1）、GRH 下零点实部为 1/2、核的 Mellin 界，以及对零点计数（Trudgian 型，已验证）的分部求和：高度不超过 2 的零点权重为 2，其余与 N⁺(t) 的导数积分。
-- child 2 en: One primitive character: under GRH, for a primitive character modulo d ≥ 3, y ≥ 2 and 0 < δ ≤ 1/10, the smoothed sum has norm at most √y·e^{δ/2}·W + 16(log(d·y/δ) + 4)² + 1, where W = log(1/δ)(log(1/δ) + 2 log d)/(2π) + (11/5) log d + 11. Proof: the verified smoothed explicit formula (with T large enough that the tail term is at most 1), real part 1/2 of zeros under GRH, the Mellin bound of the kernel, and summation by parts against the verified Trudgian-type zero count: zeros of height at most 2 get weight 2, the rest are integrated against the derivative of N⁺(t).
-- child 3 zh: 纯实数不等式：对 x ≥ 10^8、q ≥ 3、q² < x，存在 0 < δ ≤ 1/10，使上述两式组合后的上界（φ = φ(q)，ω = q 的不同素因子个数，W 取 d = q）不超过目标 √x·(log²x/(8π) + log q·log x/(2π) + (3/4) log x + (1/2) log q)。取 δ = min(1/10, φ(q)/√x) 时数值上最坏比值约 0.905（x = 10^8），之后保持在 1 以下。
-- child 3 en: Scalar inequality: for x ≥ 10^8, q ≥ 3 and q² < x there is 0 < δ ≤ 1/10 such that the combined bound of the two premises above (φ = φ(q), ω = number of distinct prime factors of q, W taken at d = q) is at most the target √x·(log²x/(8π) + log q·log x/(2π) + (3/4) log x + (1/2) log q). With δ = min(1/10, φ(q)/√x) the worst numerical ratio is about 0.905 (at x = 10^8) and it stays below 1 afterwards.

theorem Conjectures.Cuts.Cut4bdd9c58630607b8ff8e70ef
    (h₁ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q a : ℕ) (δ B : ℝ), (100 : ℝ) ≤ x → 3 ≤ q → a.Coprime q → (q : ℝ) ^ 2 < x → 0 < δ → δ ≤ 1 / 10 →
        (∀ (d : ℕ) (χ : DirichletCharacter ℂ d), d ∣ q → 3 ≤ d → χ.IsPrimitive →
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (x * Real.exp δ)⌋₊,
              ((ArithmeticFunction.vonMangoldt n *
                (fun w : ℝ => if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
                  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0)
                  (Real.log ((n : ℝ) / (x * Real.exp δ))) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤ B) →
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n - x / (q.totient : ℝ) ≤
          (x * (Real.exp (2 * δ) - 1) +
              Real.sqrt (x * Real.exp (2 * δ)) * Real.log (x * Real.exp (2 * δ)) ^ 2 / (8 * Real.pi)) /
              (q.totient : ℝ) +
            (1 - 1 / (q.totient : ℝ)) *
              ((q.primeFactors.card : ℝ) * Real.log (x * Real.exp (2 * δ)) + B))
    (h₂ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), 3 ≤ d → χ.IsPrimitive →
        ∀ (y δ : ℝ), 2 ≤ y → 0 < δ → δ ≤ 1 / 10 →
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n *
                (fun w : ℝ => if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
                  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0)
                  (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
            Real.sqrt y * Real.exp (δ / 2) *
                (Real.log (1 / δ) * (Real.log (1 / δ) + 2 * Real.log d) / (2 * Real.pi) +
                  11 / 5 * Real.log d + 11) +
              16 * (Real.log ((d : ℝ) * y / δ) + 4) ^ 2 + 1)
    (h₃ : ∀ (x : ℝ) (q : ℕ), (10 : ℝ) ^ 8 ≤ x → 3 ≤ q → (q : ℝ) ^ 2 < x →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧
        (x * (Real.exp (2 * δ) - 1) +
              Real.sqrt (x * Real.exp (2 * δ)) * Real.log (x * Real.exp (2 * δ)) ^ 2 / (8 * Real.pi)) /
              (q.totient : ℝ) +
            (1 - 1 / (q.totient : ℝ)) *
              ((q.primeFactors.card : ℝ) * Real.log (x * Real.exp (2 * δ)) +
                (Real.sqrt (x * Real.exp δ) * Real.exp (δ / 2) *
                    (Real.log (1 / δ) * (Real.log (1 / δ) + 2 * Real.log q) / (2 * Real.pi) +
                      11 / 5 * Real.log q + 11) +
                  16 * (Real.log ((q : ℝ) * (x * Real.exp δ) / δ) + 4) ^ 2 + 1)) ≤
          √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) +
            3 / 4 * Real.log x + 1 / 2 * Real.log q)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → (10 : ℝ) ^ (8 : ℕ) ≤ x2 → ∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x10 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x10 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x q a hx100 hq ha hqx hx8
  obtain ⟨δ, hδ0, hδ1, hineq⟩ := h₃ x q hx8 hq hqx
  have hx0 : 0 < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlδ : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    linarith
  have hy : 2 ≤ x * Real.exp δ := by
    have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
    nlinarith
  refine (h₁ hG x q a δ _ hx100 hq ha hqx hδ0 hδ1 ?_).trans hineq
  intro d χ hdq hd3 hχ
  have : NeZero d := ⟨by omega⟩
  refine (h₂ hG d χ hd3 hχ (x * Real.exp δ) δ hy hδ0 hδ1).trans ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdq' : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hdq
  have hlog : Real.log d ≤ Real.log q := Real.log_le_log hd0 hdq'
  have hpos : 0 ≤ Real.log ((d : ℝ) * (x * Real.exp δ) / δ) + 4 := by
    have : 1 ≤ (d : ℝ) * (x * Real.exp δ) / δ := by
      rw [le_div_iff₀ hδ0]
      have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
    linarith [Real.log_nonneg this]
  have hlog2 : Real.log ((d : ℝ) * (x * Real.exp δ) / δ) ≤ Real.log ((q : ℝ) * (x * Real.exp δ) / δ) := by
    apply Real.log_le_log (by positivity)
    gcongr
  have hW : Real.log (1 / δ) * (Real.log (1 / δ) + 2 * Real.log d) / (2 * Real.pi) + 11 / 5 * Real.log d + 11 ≤
      Real.log (1 / δ) * (Real.log (1 / δ) + 2 * Real.log q) / (2 * Real.pi) + 11 / 5 * Real.log q + 11 := by
    gcongr
  have hsq : (Real.log ((d : ℝ) * (x * Real.exp δ) / δ) + 4) ^ 2 ≤
      (Real.log ((q : ℝ) * (x * Real.exp δ) / δ) + 4) ^ 2 := by
    gcongr
  gcongr
