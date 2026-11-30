import Mathlib
import Conjectures.Goldbach.VaughanCutoffIdentity

open Finset ArithmeticFunction

-- The collar comes from pillow0705, PR 4777:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4777
-- The endpoint and centering discussions are here:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5333
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5566
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5316
-- The asymmetric cutoffs keep the Type I counting cost below X and
-- leave the Type II estimate with its Möbius factor strictly above U.

-- child 1 zh: 取 Vaughan 截断 U=⌊X^(5/16)⌋、V=⌊X^(1/8)⌋，控制光滑模数端点带上短项及 I 型卷积相对于既约类平均值的最坏类误差之和。
-- child 1 en: Bound the summed worst reduced-class discrepancy of the short and Type I Vaughan terms in the smooth collar, centered at their coprime mean, with cutoffs given by the floored powers X^(5/16) and X^(1/8).
-- child 2 zh: 对同一截断的 II 型卷积作同样的中心化估计，保留每个模数独立选取既约类的量词。
-- child 2 en: Bound the corresponding centered discrepancy of the Vaughan Type II convolution, allowing the class to vary with the modulus.
-- child 3 zh: 在端点带上，控制 von Mangoldt 互素总量除以 φ(q) 后与 X/φ(q) 的绝对差之和。
-- child 3 en: Bound the sum of absolute shifts from the coprime mean of von Mangoldt weights to X divided by the totient.

set_option maxHeartbeats 600000 in
theorem Conjectures.Cuts.Cut0e0efb12d8761a7976448457
    (hTypeI : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let cut (T : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ T then g n else 0,
          (ite_eq_left (Nat.zero_le _)).trans g.map_zero⟩
      let a := cut (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (X ^ 5))))) (moebius : ArithmeticFunction ℝ)
      let b := cut (Nat.sqrt (Nat.sqrt (Nat.sqrt X))) vonMangoldt
      let f := b + a * ArithmeticFunction.log - a * b * (zeta : ArithmeticFunction ℝ)
      ∃ E : ℕ → ℝ,
        (∀ q ∈ Q, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ Q, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hTypeII : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let cut (T : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ T then g n else 0,
          (ite_eq_left (Nat.zero_le _)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let f := (m - cut (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (X ^ 5))))) m) * ((vonMangoldt - cut (Nat.sqrt (Nat.sqrt (Nat.sqrt X))) vonMangoldt) * (zeta : ArithmeticFunction ℝ))
      ∃ E : ℕ → ℝ,
        (∀ q ∈ Q, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ Q, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hMean : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      (∑ q ∈ Q, |(∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), vonMangoldt n) /
        (q.totient : ℝ) - (X : ℝ) / (q.totient : ℝ)|) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ Finset.Ioc x11 x10 with ∀ x13 ∈ x12.primeFactors, x13 ^ (4 : ℕ) ≤ x7, (↑(x9 x12) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B hA hB
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := hTypeI A B hA hB
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := hTypeII A B hA hB
  obtain ⟨C₃, hC₃, N₃, h₃⟩ := hMean A B hA hB
  refine ⟨C₁ + C₂ + C₃, by positivity, max N₁ (max N₂ N₃), ?_⟩
  intro X hX
  have hX₁ : N₁ ≤ X := (le_max_left _ _).trans hX
  have hX₂ : N₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX₃ : N₃ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊
        ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
  let cut (T : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ T then g n else 0,
          (ite_eq_left (Nat.zero_le _)).trans g.map_zero⟩
  let a := cut (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (X ^ 5))))) (moebius : ArithmeticFunction ℝ)
  let b := cut (Nat.sqrt (Nat.sqrt (Nat.sqrt X))) vonMangoldt
  let f₁ := b + a * ArithmeticFunction.log - a * b * (zeta : ArithmeticFunction ℝ)
  let f₂ := ((moebius : ArithmeticFunction ℝ) - a) *
    ((vonMangoldt - b) * (zeta : ArithmeticFunction ℝ))
  let inClass (q r : ℕ) := (Ioc 0 X).filter (fun n => Nat.mod n q = r)
  let congruentClass (q r : ℕ) := (Ioc 0 X).filter (fun n => Nat.ModEq q n r)
  let coprimeTo (q : ℕ) := (Ioc 0 X).filter (fun n => n.Coprime q)
  let avg (q : ℕ) (f : ArithmeticFunction ℝ) :=
    (∑ n ∈ coprimeTo q, f n) / (q.totient : ℝ)
  let centered (q r : ℕ) (f : ArithmeticFunction ℝ) :=
    (∑ n ∈ congruentClass q r, f n) - avg q f
  let shift (q : ℕ) := avg q vonMangoldt - (X : ℝ) / (q.totient : ℝ)
  have hIdentity : vonMangoldt = f₁ + f₂ :=
    Conjectures.Goldbach.VaughanCutoffIdentity (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (X ^ 5))))) (Nat.sqrt (Nat.sqrt (Nat.sqrt X)))
  have split (q r : ℕ) :
      centered q r (f₁ + f₂) = centered q r f₁ + centered q r f₂ := by
    simp only [centered, avg, add_apply, sum_add_distrib, add_div]
    ring
  obtain ⟨E₁, hE₁, hSum₁⟩ := h₁ X hX₁
  obtain ⟨E₂, hE₂, hSum₂⟩ := h₂ X hX₂
  change ∀ q ∈ Q, 0 ≤ E₁ q ∧ ∀ r < q, r.Coprime q → |centered q r f₁| ≤ E₁ q at hE₁
  change ∀ q ∈ Q, 0 ≤ E₂ q ∧ ∀ r < q, r.Coprime q → |centered q r f₂| ≤ E₂ q at hE₂
  have hSum₃ : (∑ q ∈ Q, |shift q|) ≤ C₃ * (X : ℝ) / Real.log (X : ℝ) ^ A := h₃ X hX₃
  let classError (q r : ℕ) : NNReal :=
    NNReal.mk |(∑ n ∈ inClass q r, vonMangoldt n) - (X : ℝ) / (q.totient : ℝ)| (abs_nonneg _)
  let err (q : ℕ) : NNReal := (range q).sup fun r => if r.Coprime q then classError q r else 0
  change (∑ q ∈ Q, (err q : ℝ)) ≤ _
  have pointwise (q : ℕ) (hq : q ∈ Q) :
      (err q : ℝ) ≤ E₁ q + E₂ q + |shift q| := by
    have nonneg₁ := (hE₁ q hq).1
    have nonneg₂ := (hE₂ q hq).1
    let cap : NNReal := ⟨E₁ q + E₂ q + |shift q|, by positivity⟩
    change (err q : ℝ) ≤ (cap : ℝ)
    apply NNReal.coe_le_coe.mpr
    refine Finset.sup_le fun r hr => ?_
    change (if r.Coprime q then classError q r else 0) ≤ cap
    by_cases hc : r.Coprime q
    · rw [ite_eq_left hc]
      apply NNReal.coe_le_coe.mp
      change |(∑ n ∈ inClass q r, vonMangoldt n) - (X : ℝ) / (q.totient : ℝ)| ≤ _
      have sameClass : inClass q r = congruentClass q r := by
        ext n
        simp only [inClass, congruentClass, mem_filter, Nat.ModEq,
          Nat.mod_eq_of_lt (mem_range.mp hr)]
        rfl
      have decomp :
          (∑ n ∈ inClass q r, vonMangoldt n) - (X : ℝ) / (q.totient : ℝ) =
            centered q r f₁ + centered q r f₂ + shift q := by
        rw [sameClass, ← split, ← hIdentity]
        simp only [centered, shift]
        ring
      rw [decomp]
      have e₁ : |centered q r f₁| ≤ E₁ q := (hE₁ q hq).2 r (mem_range.mp hr) hc
      have e₂ : |centered q r f₂| ≤ E₂ q := (hE₂ q hq).2 r (mem_range.mp hr) hc
      calc
        |centered q r f₁ + centered q r f₂ + shift q|
            ≤ |centered q r f₁ + centered q r f₂| + |shift q| := abs_add_le _ _
        _ ≤ (|centered q r f₁| + |centered q r f₂|) + |shift q| := by
          exact add_le_add (abs_add_le (centered q r f₁) (centered q r f₂)) (le_refl _)
        _ ≤ E₁ q + E₂ q + |shift q| := add_le_add (add_le_add e₁ e₂) (le_refl _)
    · rw [ite_eq_right hc]
      exact zero_le
  calc
    (∑ q ∈ Q, (err q : ℝ)) ≤ ∑ q ∈ Q, (E₁ q + E₂ q + |shift q|) := sum_le_sum pointwise
    _ ≤ (C₁ + C₂ + C₃) * (X : ℝ) / Real.log (X : ℝ) ^ A := by
      rw [sum_add_distrib, sum_add_distrib, add_mul, add_mul, add_div, add_div]
      exact add_le_add (add_le_add hSum₁ hSum₂) hSum₃
