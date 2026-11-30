import Mathlib

-- child 1 zh: 在下端压力高度或上端宽主弧高度，证明原掩膜上的离散高值预算。
-- child 1 en: Prove the sampled high-value budget on the original mask in the lower pressure and upper wide-arc height ranges.
-- child 2 zh: 在两段已控制的高度之间，证明原掩膜上同一离散高值预算。
-- child 2 en: Prove the same sampled high-value budget on the original mask in the intervening height range.

open scoped Classical

theorem Conjectures.Cuts.Cut31f6bf46c768eae8e612a6cd
    (hOuter : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ), x5 / (16 : ℕ) ≤ x9 → x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) → have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ)); (10000*x9 ≤ 2601*x5+20000 ∨ (x2 : ℝ)^(1601/1000 : ℝ)/2 ≤ x12) → have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ)))
    (hMiddle : ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ), x5 / (16 : ℕ) ≤ x9 → x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) → have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ)); 2601*x5+20000 < 10000*x9 → x12 < (x2 : ℝ)^(1601/1000 : ℝ)/2 → have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ))) :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : Set ℝ := {x8 : ℝ | x8 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x9 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑x5} \ x7 (x6 ^ (2 : ℕ));       ∀ (x9 : ℕ),         x5 / (16 : ℕ) ≤ x9 →           x9 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             have x12 : ℝ := (2 : ℝ) ^ x9 * (↑x2 * ((1 : ℝ) + Real.log ↑x2) ^ (4 : ℕ));             have x13 : ℕ → ℝ := fun (x13 : ℕ) => if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ);             have x14 : ℝ → ℝ := fun (x14 : ℝ) => ‖∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x13 x15 - if x15 ^ (3 : ℕ) ≤ x2 then x13 x15 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x15 * x14)) * Complex.I)‖ ^ (2 : ℕ);             have x15 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);             have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑x16 / ↑x15;             have x17 : Set ℕ := {x17 : ℕ | x17 < x15 ∧ (∃ x18 ∈ x8, |x18 - x16 x17| ≤ (1 : ℝ) / ↑x15) ∧ x12 / (4 : ℝ) < x14 (x16 x17) ∧ x14 (x16 x17) ≤ (4 : ℝ) * x12};             x12 * (↑x17.ncard / ↑x15) ≤ ↑x2 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x2) ^ (2 : ℕ))) := by
  obtain ⟨N, hN⟩ := hOuter
  obtain ⟨M, hM⟩ := hMiddle
  refine ⟨max N M, ?_⟩
  intro n hn hEven
  dsimp only
  intro j hStart hEnd
  let L := max 1 (Nat.log 2 n / 2)
  let y := (2 : ℝ)^j*((n : ℝ)*(1+Real.log (n : ℝ))^4)
  have hN' := hN n ((le_max_left N M).trans hn) hEven j hStart hEnd
  have hM' := hM n ((le_max_right N M).trans hn) hEven j hStart hEnd
  change (10000*j ≤ 2601*L+20000 ∨ (n : ℝ)^(1601/1000 : ℝ)/2 ≤ y) → _ at hN'
  change 2601*L+20000 < 10000*j → y < (n : ℝ)^(1601/1000 : ℝ)/2 → _ at hM'
  by_cases hL : 10000*j ≤ 2601*L+20000
  · exact hN' (Or.inl hL)
  by_cases hU : (n : ℝ)^(1601/1000 : ℝ)/2 ≤ y
  · exact hN' (Or.inr hU)
  exact hM' (lt_of_not_ge hL) (lt_of_not_ge hU)
