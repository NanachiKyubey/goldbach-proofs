import Mathlib

-- child 1 zh: 证明 Mertens 常数数值区间及 exp(10) 以下的有限范围界。
-- child 1 en: Certify the Mertens constant and the finite-range bounds up to exp(10).
-- child 2 zh: 证明 exp(10) 到 10^12 的中段 Mertens 界。
-- child 2 en: Prove the middle-range Mertens bounds from exp(10) to 10^12.
-- child 3 zh: 证明超过 10^12 的 Mertens 尾项界。
-- child 3 en: Prove the Mertens tail bounds beyond 10^12.
theorem Conjectures.Cuts.Cut16ff856362ca150303c224c7
    (hSmall :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      let E_lo : ℝ → ℝ := fun x => (2.964e-6 : ℝ) / Real.log x
      let E_hi : ℝ → ℝ := fun x =>
        if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x
        else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x)
        else if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1
      (0.261497 ≤ M0 ∧ M0 ≤ 0.261498) ∧
        ∀ x : ℝ, 2 ≤ x → x ≤ Real.exp 10 →
          Real.log (Real.log x) + M0 - E_lo x ≤
            (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
            Real.log (Real.log x) + M0 + E_hi x)
    (hMiddle :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x))
    (hTail :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x) :
    (let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
    let E_lo : ℝ → ℝ := fun x => (2.964e-6 : ℝ) / Real.log x
    let E_hi : ℝ → ℝ := fun x =>
      if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x
      else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x)
      else if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1
    (0.261497 ≤ M0 ∧ M0 ≤ 0.261498) ∧
      ∀ x : ℝ, 2 ≤ x →
        Real.log (Real.log x) + M0 - E_lo x ≤
          (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + E_hi x) := by
  dsimp only at hSmall hMiddle hTail ⊢
  constructor
  · exact hSmall.1
  · intro x hx
    by_cases hLarge : (10 : ℝ) ^ 12 < x
    · obtain ⟨hLower, hUpper⟩ := hTail x hLarge
      constructor
      · exact hLower
      · simpa [hLarge] using hUpper
    · by_cases hShort : x ≤ Real.exp 10
      · exact hSmall.2 x hx hShort
      · have hMiddleLo : Real.exp 10 < x := lt_of_not_ge hShort
        have hMiddleHi : x ≤ (10 : ℝ) ^ 12 := le_of_not_gt hLarge
        have hLog : 10 < Real.log x := by
          have h := Real.log_lt_log (by positivity : 0 < Real.exp 10) hMiddleLo
          simpa using h
        obtain ⟨hLower, hUpper⟩ := hMiddle x hMiddleLo hMiddleHi
        constructor
        · exact hLower
        · simpa [hLarge, hLog] using hUpper
