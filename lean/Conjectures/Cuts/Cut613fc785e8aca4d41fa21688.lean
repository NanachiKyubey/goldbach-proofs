import Mathlib

open Finset

-- child 1 zh: 对每个既约分母，用随分母选取的截断排除 Vaughan 短项和两项 I 型和。在四分之五次幂可被目标宽度吸收时，直接控制全和。
-- child 1 en: Remove the short term and both Vaughan Type I sums using the square root of the target width as cutoff. Bound the whole sum outside the four-fifths range.
-- child 2 zh: 在有三次对数例外且满足素数乘积整除条件的分母上，只需控制目标宽度小于 N 的四分之五次幂时的长因子双重和。
-- child 2 en: Bound the long-long convolution only at cubic-log exceptional denominators divisible by the prescribed primorial, when the target width is below N to the four-fifths.
theorem Conjectures.Cuts.Cut613fc785e8aca4d41fa21688
    (rem : let S := fun (n : ℕ) (r : ℚ) (f : ℕ → ℝ) => ∑ j ∈ Finset.range n, (f j : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
      let W := fun (n q : ℕ) => (n : ℝ) / Real.sqrt q + Real.sqrt ((n : ℝ) * q)
      let B := fun (u n : ℕ) => ∑ xy ∈ n.divisorsAntidiagonal,
        (∑ d ∈ xy.1.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
          (if u < xy.2 then ArithmeticFunction.vonMangoldt xy.2 else 0)
      ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
        let w := W N r.den
        let t := if w < (N : ℝ) ^ (4 / 5 : ℝ) then S N r (B ⌊Real.sqrt w⌋₊) else 0
        2 * ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ (N : ℝ) ^ η * w)
    (bil : let S := fun (n : ℕ) (r : ℚ) (f : ℕ → ℝ) => ∑ j ∈ Finset.range n, (f j : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
      let W := fun (n q : ℕ) => (n : ℝ) / Real.sqrt q + Real.sqrt ((n : ℝ) * q)
      let B := fun (u n : ℕ) => ∑ xy ∈ n.divisorsAntidiagonal,
        (∑ d ∈ xy.1.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
          (if u < xy.2 then ArithmeticFunction.vonMangoldt xy.2 else 0)
      let bad := fun q : ℕ => ∃ r : ℚ, r.den = q ∧ ∃ H : ℕ, 2 ≤ H ∧ ∃ m ≤ H,
        2 * ((Nat.log 2 H : ℝ) + 3) ^ 3 * W H q < ‖S m r ArithmeticFunction.vonMangoldt‖
      let divisor := fun (n : ℕ) (η : ℝ) =>
        let b := ⌊(n : ℝ) ^ (η / 3)⌋₊
        primorial (Nat.findGreatest (fun k => primorial k ≤ b) b)
      ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
        bad r.den → divisor N η ∣ r.den →
        let w := W N r.den
        w < (N : ℝ) ^ (4 / 5 : ℝ) →
        2 * ‖S N r (B ⌊Real.sqrt w⌋₊)‖ ≤ (N : ℝ) ^ η * w) : (have x1 : ℕ → ℚ → ℂ := fun (x1 : ℕ) (x2 : ℚ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * (↑x2 : ℝ)) : ℂ) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (↑x2 : ℝ) / √(↑x3 : ℝ) + √((↑x2 : ℝ) * (↑x3 : ℝ)); have x3 : ℕ → Prop := fun (x3 : ℕ) => ∃ (x4 : ℚ), x4.den = x3 ∧ ∃ (x5 : ℕ), (2 : ℕ) ≤ x5 ∧ ∃ x6 ≤ x5, (2 : ℝ) * ((↑(Nat.log (2 : ℕ) x5) : ℝ) + (3 : ℝ)) ^ (3 : ℕ) * x2 x5 x3 < ‖x1 x6 x4‖; have x4 : ℕ → ℝ → ℕ := fun (x4 : ℕ) (x5 : ℝ) =>   have x6 : ℕ := ⌊(↑x4 : ℝ) ^ (x5 / (3 : ℝ))⌋₊;   primorial (Nat.findGreatest (fun (x7 : ℕ) => primorial x7 ≤ x6) x6); ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ x8 ≥ x7, (2 : ℕ) ≤ x8 → ∀ (x11 : ℚ), x3 x11.den → x4 x8 x5 ∣ x11.den → ‖x1 x8 x11‖ ≤ (↑x8 : ℝ) ^ x5 * x2 x8 x11.den) := by
  let S := fun (n : ℕ) (r : ℚ) (f : ℕ → ℝ) => ∑ j ∈ Finset.range n, (f j : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)
  let W := fun (n q : ℕ) => (n : ℝ) / Real.sqrt q + Real.sqrt ((n : ℝ) * q)
  let B := fun (u n : ℕ) => ∑ xy ∈ n.divisorsAntidiagonal,
        (∑ d ∈ xy.1.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
          (if u < xy.2 then ArithmeticFunction.vonMangoldt xy.2 else 0)
  let bad := fun q : ℕ => ∃ r : ℚ, r.den = q ∧ ∃ H : ℕ, 2 ≤ H ∧ ∃ m ≤ H,
        2 * ((Nat.log 2 H : ℝ) + 3) ^ 3 * W H q < ‖S m r ArithmeticFunction.vonMangoldt‖
  let divisor := fun (n : ℕ) (η : ℝ) =>
        let b := ⌊(n : ℝ) ^ (η / 3)⌋₊
        primorial (Nat.findGreatest (fun k => primorial k ≤ b) b)
  change ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
        let w := W N r.den
        let t := if w < (N : ℝ) ^ (4 / 5 : ℝ) then S N r (B ⌊Real.sqrt w⌋₊) else 0
        2 * ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ (N : ℝ) ^ η * w at rem
  change ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
        bad r.den → divisor N η ∣ r.den →
        let w := W N r.den
        w < (N : ℝ) ^ (4 / 5 : ℝ) →
        2 * ‖S N r (B ⌊Real.sqrt w⌋₊)‖ ≤ (N : ℝ) ^ η * w at bil
  change ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
    bad r.den → divisor N η ∣ r.den → ‖S N r ArithmeticFunction.vonMangoldt‖ ≤ (N : ℝ) ^ η * W N r.den
  intro η hη
  obtain ⟨K, hK⟩ := rem η hη
  obtain ⟨L, hL⟩ := bil η hη
  refine ⟨max K L, ?_⟩
  intro N hN hn r hr hd
  let w := W N r.den
  let z := S N r (B ⌊Real.sqrt w⌋₊)
  have h := hK N (by omega) hn r
  change 2 * ‖S N r ArithmeticFunction.vonMangoldt - (if w < (N : ℝ) ^ (4 / 5 : ℝ) then z else 0)‖ ≤ (N : ℝ) ^ η * w at h
  by_cases hc : w < (N : ℝ) ^ (4 / 5 : ℝ)
  · simp only [hc, ↓reduceIte] at h
    have ht : 2 * ‖z‖ ≤ (N : ℝ) ^ η * w := hL N (by omega) hn r hr hd hc
    have hsum : ‖S N r ArithmeticFunction.vonMangoldt‖ ≤ ‖S N r ArithmeticFunction.vonMangoldt - z‖ + ‖z‖ :=
      by simpa only [sub_add_cancel] using norm_add_le (S N r ArithmeticFunction.vonMangoldt - z) z
    change _ ≤ (N : ℝ) ^ η * w
    linarith
  · simp only [hc, ↓reduceIte, sub_zero] at h
    change _ ≤ (N : ℝ) ^ η * w
    linarith [norm_nonneg (S N r ArithmeticFunction.vonMangoldt)]
