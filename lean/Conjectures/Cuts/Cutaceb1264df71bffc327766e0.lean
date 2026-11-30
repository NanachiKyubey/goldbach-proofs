import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction

-- The smooth collar and the distinction from the classical cutoff:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4777
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5333
-- The cutoff change uses the exact Vaughan identity in Lemma 18:
-- https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/

-- child 1 zh: 将净光滑模数上的原 II 型权改写成截断后的 Möbius 函数与对数的卷积，并控制改动项的最坏既约类误差总和。新 Möbius 截断为 X 平方根除以 log(X) 的 A+1 次方的下取整。
-- child 1 en: Bound the centered correction from replacing the current Type II weight by the convolution of Möbius above the square root divided by log(X) to the A+1 power with the logarithm.
-- child 2 zh: 在相同净光滑模数端点带上，控制上述长 Möbius 对数卷积的最坏既约类误差总和。
-- child 2 en: Bound the centered long Möbius logarithm convolution on the same collar, allowing the worst reduced class to depend on the modulus.

set_option maxHeartbeats 700000 in
theorem Conjectures.Cuts.Cutaceb1264df71bffc327766e0
    (hCorrection : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let hi := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ hi).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let S := Q.filter (fun q => ¬ ∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ hi, d ^ (2 : ℕ) ∣ q)
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let D := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ (A + 1)⌋₊
      let f := (m - cut ⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊ m) *
        ((vonMangoldt - cut ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ vonMangoldt) *
          (zeta : ArithmeticFunction ℝ)) - ((m - cut D m) * ArithmeticFunction.log)
      ∃ E : ℕ → ℝ,
        (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ S, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hLong : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let hi := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ hi).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let S := Q.filter (fun q => ¬ ∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ hi, d ^ (2 : ℕ) ∣ q)
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let D := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ (A + 1)⌋₊
      let f := (m - cut D m) * ArithmeticFunction.log
      ∃ E : ℕ → ℝ,
        (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ S, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : Finset ℕ := {x9 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊ | ∀ x10 ∈ x9.primeFactors, x10 ^ (4 : ℕ) ≤ x7};               have x10 : Finset ℕ := {x10 ∈ x9 | ¬∃ x11 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊, x11 ^ (2 : ℕ) ∣ x10};               have x11 : ℕ → ArithmeticFunction ℝ → ArithmeticFunction ℝ := fun (x11 : ℕ) (x12 : ArithmeticFunction ℝ) => { toFun := fun (x13 : ℕ) => if x13 ≤ x11 then (x12 : ℕ → ℝ) x13 else (0 : ℝ), map_zero' := Eq.trans (ite_eq_left (Nat.zero_le x11)) ArithmeticFunction.map_zero : ZeroHom ℕ ℝ };               have x12 : ArithmeticFunction ℝ := (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ);               have x13 : ℕ → ℕ → ArithmeticFunction ℝ := fun (x13 x14 : ℕ) => (x12 - x11 x13 x12) * ((ArithmeticFunction.vonMangoldt - x11 x14 ArithmeticFunction.vonMangoldt) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ));               have x14 : ArithmeticFunction ℝ := x13 ⌊(↑x7 : ℝ) ^ (7 / 16 : ℝ)⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊;               ∃ (x15 : ℕ → ℝ), (∀ x16 ∈ x10, (0 : ℝ) ≤ x15 x16 ∧ ∀ x18 < x16, x18.Coprime x16 → |∑ x21 ∈ Finset.Ioc (0 : ℕ) x7 with x21 ≡ x18 [MOD x16], (x14 : ℕ → ℝ) x21 - (∑ x21 ∈ Finset.Ioc (0 : ℕ) x7 with x21.Coprime x16, (x14 : ℕ → ℝ) x21) / (↑x16.totient : ℝ)| ≤ x15 x16) ∧ ∑ x16 ∈ x10, x15 x16 ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B hA hB
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := hCorrection A B hA hB
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := hLong A B hA hB
  refine ⟨C₁ + C₂, by positivity, max N₁ N₂, ?_⟩
  intro X hX
  have hX₁ : N₁ ≤ X := (le_max_left _ _).trans hX
  have hX₂ : N₂ ≤ X := (le_max_right _ _).trans hX
  let hi := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
  let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ hi).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
  let S := Q.filter (fun q => ¬ ∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ hi, d ^ (2 : ℕ) ∣ q)
  let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
  let m : ArithmeticFunction ℝ := moebius
  let D := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ (A + 1)⌋₊
  let old := (m - cut ⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊ m) *
        ((vonMangoldt - cut ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ vonMangoldt) *
          (zeta : ArithmeticFunction ℝ))
  let next := (m - cut D m) * ArithmeticFunction.log
  let correction := old - next
  let error (q r : ℕ) (f : ArithmeticFunction ℝ) :=
    (∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)
  obtain ⟨E₁, hE₁, hSum₁⟩ := h₁ X hX₁
  obtain ⟨E₂, hE₂, hSum₂⟩ := h₂ X hX₂
  change ∀ q ∈ S, 0 ≤ E₁ q ∧ ∀ r < q, r.Coprime q → |error q r correction| ≤ E₁ q at hE₁
  change ∀ q ∈ S, 0 ≤ E₂ q ∧ ∀ r < q, r.Coprime q → |error q r next| ≤ E₂ q at hE₂
  have hSum₁' : ∑ q ∈ S, E₁ q ≤ C₁ * (X : ℝ) / Real.log (X : ℝ) ^ A := hSum₁
  have hSum₂' : ∑ q ∈ S, E₂ q ≤ C₂ * (X : ℝ) / Real.log (X : ℝ) ^ A := hSum₂
  have identity : old = correction + next := by
    dsimp only [correction]
    abel
  have distribute (q r : ℕ) : error q r old = error q r correction + error q r next := by
    conv_lhs => rw [identity]
    simp only [error, add_apply, sum_add_distrib, add_div]
    ring
  change ∃ E : ℕ → ℝ, (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q → |error q r old| ≤ E q) ∧
    (∑ q ∈ S, E q) ≤ (C₁ + C₂) * (X : ℝ) / Real.log (X : ℝ) ^ A
  refine ⟨fun q => E₁ q + E₂ q, ?_, ?_⟩
  · intro q hq
    refine ⟨add_nonneg (hE₁ q hq).1 (hE₂ q hq).1, ?_⟩
    intro r hr hc
    rw [distribute]
    exact (abs_add_le _ _).trans (add_le_add ((hE₁ q hq).2 r hr hc) ((hE₂ q hq).2 r hr hc))
  · rw [sum_add_distrib, add_mul, add_div]
    exact add_le_add hSum₁' hSum₂'
