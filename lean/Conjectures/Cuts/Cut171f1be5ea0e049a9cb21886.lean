import Mathlib

-- child 1 zh: Broadbent 等《Bounds for Mertens sums》表 16 报告：对 e ≤ t ≤ exp(29.8)，∑_{p≤t} 1/p 严格大于 log(log t) + M，其中 M 是素数 Meissel–Mertens 常数。此子题需给出该符号界的形式化证明。
-- child 1 en: Table 16 of Bounds for Mertens sums by Broadbent et al. reports that for e ≤ t ≤ exp(29.8), the sum of 1/p over primes p ≤ t strictly exceeds log(log t) + M, where M is the prime Meissel–Mertens constant. This child asks for a formal proof of that sign.
-- child 2 zh: 设 a > 0，实函数 f 在 (a,b] 的每一点连续。若对 [a,b] 中每个 t 都有 f(t) ≤ ∑_{p≤t} 1/p，则对 (a,b] 中每个 x 都有 f(x) ≤ ∑_{p<x} 1/p。两处求和都只取素数。
-- child 2 en: Let a > 0 and let f be continuous at each point of (a,b]. If f(t) ≤ the sum of 1/p over primes p ≤ t for every t in [a,b], then f(x) ≤ the sum of 1/p over primes p < x for every x in (a,b].

theorem Conjectures.Cuts.Cut171f1be5ea0e049a9cb21886
    (h₁ : (let M : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.val : ℝ)) + 1 / (p.val : ℝ))
    ∀ t ∈ Set.Icc (Real.exp (1 : ℝ)) (Real.exp (29.8 : ℝ)),
      Real.log (Real.log t) + M -
        (∑ p ∈ Finset.Ioc 0 ⌊t⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) < 0))
    (h₂ : (∀ (f : ℝ → ℝ) (a b : ℝ), 0 < a →
      (∀ x ∈ Set.Ioc a b, ContinuousAt f x) →
      (∀ t ∈ Set.Icc a b,
        f t ≤ ∑ p ∈ Finset.Ioc 0 ⌊t⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) →
      ∀ x ∈ Set.Ioc a b,
        f x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  intro M x hx htop
  change ∀ t ∈ Set.Icc (Real.exp (1 : ℝ)) (Real.exp (29.8 : ℝ)),
    Real.log (Real.log t) + M -
      (∑ p ∈ Finset.Ioc 0 ⌊t⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) < 0 at h₁
  have ha : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlo : Real.exp (1 : ℝ) < x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10)).trans_lt hx
  have htop' : (10 : ℝ)^12 ≤ Real.exp (29.8 : ℝ) := by
    have he := Real.sum_le_exp_of_nonneg (x := (2.4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    have hlog : Real.log (10 : ℝ) ≤ (2.4 : ℝ) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)).2
      linarith
    apply (Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < 10^12)).1
    rw [Real.log_pow]
    norm_num
    linarith
  have hcont : ∀ y ∈ Set.Ioc (Real.exp (1 : ℝ)) (Real.exp (29.8 : ℝ)),
      ContinuousAt (fun t : ℝ => Real.log (Real.log t) + M) y := by
    intro y hy
    have hy1 : 1 < y := by linarith [hy.1]
    have hy0 : 0 < y := by linarith
    have hyl : 0 < Real.log y := Real.log_pos hy1
    fun_prop
  have hinclusive : ∀ t ∈ Set.Icc (Real.exp (1 : ℝ)) (Real.exp (29.8 : ℝ)),
      Real.log (Real.log t) + M ≤
        ∑ p ∈ Finset.Ioc 0 ⌊t⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    intro t ht
    exact (sub_neg.mp (h₁ t ht)).le
  have hs := h₂ (fun t => Real.log (Real.log t) + M)
    (Real.exp 1) (Real.exp 29.8) (Real.exp_pos 1) hcont hinclusive x ⟨hlo, htop.trans htop'⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have herr : 0 ≤ (2964e-9 : ℝ) / Real.log x := div_nonneg (by norm_num) hl.le
  linarith only [hs, herr]
