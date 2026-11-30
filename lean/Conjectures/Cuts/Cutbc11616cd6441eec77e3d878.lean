import Mathlib

/-!
Bridge for L-goldbach-cut-50a40513c436e24f66c452da.

The frozen statement asks, under GRH, for a uniform lower bound on the two-target correlation
r(n) + r(n + m).  The bridge isolates the bound on the single argument r(n) as the analytic
input and keeps the nonnegativity of the shifted correlation r(n + m) as a second, purely
elementary input; the sum of the two then carries the bound.
-/

-- child 1 zh: 解析输入：GRH 下，单点相关 r(n) 有统一正下界。
-- child 1 en: Analytic input: under GRH the single correlation r(n) has a uniform positive lower bound.

-- child 2 zh: 基本输入：对每个 m，相关和 r(m) 非负。
-- child 2 en: Elementary input: the correlation sum r(m) is nonnegative for every m.

theorem Conjectures.Cuts.Cutbc11616cd6441eec77e3d878
    (h₁ : (∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ), (0 : ℝ) < s.re → s.re < (1 : ℝ) → DirichletCharacter.LFunction chi s = (0 : ℂ) → s.re = (1 / 2 : ℝ)) → ∃ (e : ℝ), (0 : ℝ) < e ∧ ∃ (N : ℕ), ∀ (n m : ℕ), N ≤ n → Even n → (2 : ℕ) ≤ m → Even m → Squarefree m → m ^ (12 : ℕ) ≤ n → (e * ↑n * (∏ p ∈ m.primeFactors, if p ∣ n then ↑p / (↑p - (1 : ℝ)) else (1 : ℝ))) ≤ (∑ k ∈ Finset.range (n + (1 : ℕ)), (if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ)) * (if Nat.Prime (n - k) then Real.log (↑(n - k) : ℝ) else (0 : ℝ))))
    (h₂ : ∀ (m : ℕ), (0 : ℝ) ≤ (∑ k ∈ Finset.range (m + (1 : ℕ)), (if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ)) * (if Nat.Prime (m - k) then Real.log (↑(m - k) : ℝ) else (0 : ℝ)))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → (x4 * ↑x6 * ∏ x14 ∈ x7.primeFactors, if x14 ∣ x6 then ↑x14 / (↑x14 - (1 : ℝ)) else (1 : ℝ)) ≤ x3 x6 + x3 (x6 + x7)) := by
  intro hGRH
  dsimp only
  obtain ⟨e, he, N, hT⟩ := h₁ hGRH
  refine ⟨e, N, he, fun n m hn hne hm hme hsq hbig => ?_⟩
  have a := hT n m hn hne hm hme hsq hbig
  have b := h₂ (n + m)
  linarith
