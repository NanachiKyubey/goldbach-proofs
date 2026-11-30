import Mathlib

-- child 1 zh: 认证 Meissel–Mertens 常数位于 0.261497 与 0.261498 之间。
-- child 1 en: Certify the numerical two-sided bounds for the Meissel–Mertens constant.
-- child 2 zh: 在全部 x ≥ 2 上证明分段误差的 Mertens 倒数素数和双侧估计。
-- child 2 en: Prove the piecewise-error reciprocal-prime estimate on the full range.

theorem Conjectures.Cuts.Cut5613e9db7f86fc46b5f5e90b
    (hConst : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      (0.261497 : ℝ) ≤ M0 ∧ M0 ≤ 0.261498)
    (hAnalytic : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      let E_lo : ℝ → ℝ := fun x => (2.964e-6 : ℝ) / Real.log x
      let E_hi : ℝ → ℝ := fun x => if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x
        else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x)
        else if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1
      ∀ x : ℝ, 2 ≤ x →
        Real.log (Real.log x) + M0 - E_lo x ≤
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + E_hi x) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); let E_lo : ℝ → ℝ := fun x => (2.964e-6 : ℝ) / Real.log x; let E_hi : ℝ → ℝ := fun x => if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x) else if Real.log x > 8.9 then (1.614e-3 : ℝ) else (1 : ℝ); (0.261497 ≤ M0 ∧ M0 ≤ 0.261498) ∧ ∀ x : ℝ, 2 ≤ x → Real.log (Real.log x) + M0 - E_lo x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + E_hi x) := by
  dsimp only
  exact ⟨hConst, hAnalytic⟩
