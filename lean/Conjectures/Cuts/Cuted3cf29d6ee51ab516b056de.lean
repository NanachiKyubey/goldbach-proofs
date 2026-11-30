import Mathlib

-- child 1 zh: Axler 2018（Integers 18，A52，命题 7 右侧不等式，原文对 x ≥ 46 909 074 成立）在 log x > 88 处：素数 p ≤ x 的倒数和不超过 log log x + B + 1/(20 log³x) + 3/(16 log⁴x)，B 为 Mertens 常数。
-- child 1 en: Axler 2018 (Integers 18, paper A52, Proposition 7, right-hand inequality, stated there for every x at least 46909074) for log x above 88: the sum of 1/p over primes p up to x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x), with B the Mertens constant.
-- child 2 zh: 剩余有限对数带：对 10^19 < x 且 log x ≤ 88，证明 6.836e-6/log x 的 Mertens 上界（Axler 的误差项在 log x 约 87.3 以下大于所需预算；该带可由 BKLNW 2021 表 8 的 θ 误差界经 Rosser–Schoenfeld 恒等式积分得到，余量约六倍）。
-- child 2 en: Residual logarithmic band: the Mertens upper bound with error 6.836e-6/log x for x above 10^19 with log x at most 88, where the Axler error term exceeds the budget (below log x of about 87.3); the band follows from the BKLNW 2021 Table 8 theta bounds integrated through the Rosser-Schoenfeld identity, with a margin of about six.
-- The sum over primes below the ceiling of x is at most the sum over primes up to x, and for log x above 88
-- the Axler error 1/(20 L^3) + 3/(16 L^4) is at most 6.732e-6/L, inside the budget 6.836e-6/L.

theorem Conjectures.Cuts.Cuted3cf29d6ee51ab516b056de
    (hAxler : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ x : ℝ, (88 : ℝ) < Real.log x →
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + B + 1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4))
    (hBand : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ x : ℝ, (10 : ℝ) ^ (19 : ℕ) < x → Real.log x ≤ 88 →
        ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + B + 6836e-9 / Real.log x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only at hAxler hBand ⊢
  intro x hx
  by_cases hL : Real.log x ≤ 88
  · exact hBand x hx hL
  · have hL' : (88 : ℝ) < Real.log x := lt_of_not_ge hL
    have hA := hAxler x hL'
    have hsub : (Finset.range ⌈x⌉₊).filter Nat.Prime ⊆ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := by
      apply Finset.filter_subset_filter
      exact Finset.range_subset_range.mpr (Nat.ceil_le_floor_add_one x)
    have hmono : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    set L := Real.log x with hLdef
    have hLpos : 0 < L := by linarith
    have hb : 1 / (20 * L ^ 3) ≤ 1 / (154880 * L) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : (7744 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    have hc : 3 / (16 * L ^ 4) ≤ 3 / (10903552 * L) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have h2 : (7744 : ℝ) ≤ L ^ 2 := by nlinarith
      have h3 : (681472 : ℝ) ≤ L ^ 3 := by nlinarith
      nlinarith
    have hsum : 1 / (154880 * L) + 3 / (10903552 * L) = (1 / 154880 + 3 / 10903552) / L := by
      field_simp
    have hfin : (1 / 154880 + 3 / 10903552 : ℝ) / L ≤ 6836e-9 / L :=
      div_le_div_of_nonneg_right (by norm_num) hLpos.le
    linarith
