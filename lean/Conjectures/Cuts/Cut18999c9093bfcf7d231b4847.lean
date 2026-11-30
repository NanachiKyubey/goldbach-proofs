import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction

-- Upstream smooth collar:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4777
-- The endpoint distinction is discussed here:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5333
-- The cutoff change uses the exact Vaughan identity in Lemma 18:
-- https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/

-- child 1 zh: 证明将两个 Vaughan 截断改为 X 的 7/16 次方和 1/32 次方的下取整时，改动的 II 型权重在光滑模数端点带上有任意对数节省。
-- child 1 en: Prove arbitrary logarithmic savings for the change in the centered Vaughan Type II weight when the cutoffs become the floored powers X^(7/16) and X^(1/32).
-- child 2 zh: 对新 II 型权重，控制含有平方因子 d² 且 d 超过 X 的 1/32 次方下取整的模数上的最坏既约类误差。
-- child 2 en: Bound the new centered Type II weight on moduli with a square divisor d² whose root exceeds the floored power X^(1/32).
-- child 3 zh: 对其余光滑模数，控制新 II 型权重的最坏既约类误差，并保留各模数独立选取余类的量词。
-- child 3 en: Bound the new centered Type II weight on the remaining smooth moduli, with the worst reduced class chosen separately for each modulus.

set_option maxHeartbeats 700000 in
theorem Conjectures.Cuts.Cut18999c9093bfcf7d231b4847
    (hChange : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊)).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let F (H K : ℕ) :=
        (m - cut H m) * ((vonMangoldt - cut K vonMangoldt) * (zeta : ArithmeticFunction ℝ))
      let f := F ((X ^ (5 : ℕ)).sqrt.sqrt.sqrt.sqrt) (X.sqrt.sqrt.sqrt) - F (⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊) (⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊)
      ∃ E : ℕ → ℝ,
        (∀ q ∈ Q, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ Q, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hSquare : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊)).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let S := Q.filter (fun q => ∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊), d ^ (2 : ℕ) ∣ q)
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let F (H K : ℕ) :=
        (m - cut H m) * ((vonMangoldt - cut K vonMangoldt) * (zeta : ArithmeticFunction ℝ))
      let f := F (⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊) (⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊)
      ∃ E : ℕ → ℝ,
        (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ S, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A)
    (hRest : ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊)).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let S := Q.filter (fun q => ¬ (∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊), d ^ (2 : ℕ) ∣ q))
      let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let F (H K : ℕ) :=
        (m - cut H m) * ((vonMangoldt - cut K vonMangoldt) * (zeta : ArithmeticFunction ℝ))
      let f := F (⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊) (⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊)
      ∃ E : ℕ → ℝ,
        (∀ q ∈ S, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ S, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : Finset ℕ := {x9 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊ | ∀ x10 ∈ x9.primeFactors, x10 ^ (4 : ℕ) ≤ x7};               have x10 : ℕ → ArithmeticFunction ℝ → ArithmeticFunction ℝ := fun (x10 : ℕ) (x11 : ArithmeticFunction ℝ) => { toFun := fun (x12 : ℕ) => if x12 ≤ x10 then (x11 : ℕ → ℝ) x12 else (0 : ℝ), map_zero' := Eq.trans (ite_eq_left (Nat.zero_le x10)) ArithmeticFunction.map_zero : ZeroHom ℕ ℝ };               have x11 : ArithmeticFunction ℝ := (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ);               have x12 : ArithmeticFunction ℝ := (x11 - x10 (x7 ^ (5 : ℕ)).sqrt.sqrt.sqrt.sqrt x11) * ((ArithmeticFunction.vonMangoldt - x10 x7.sqrt.sqrt.sqrt ArithmeticFunction.vonMangoldt) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ));               ∃ (x13 : ℕ → ℝ), (∀ x14 ∈ x9, (0 : ℝ) ≤ x13 x14 ∧ ∀ x16 < x14, x16.Coprime x14 → |∑ x19 ∈ Finset.Ioc (0 : ℕ) x7 with x19 ≡ x16 [MOD x14], (x12 : ℕ → ℝ) x19 - (∑ x19 ∈ Finset.Ioc (0 : ℕ) x7 with x19.Coprime x14, (x12 : ℕ → ℝ) x19) / (↑x14.totient : ℝ)| ≤ x13 x14) ∧ ∑ x14 ∈ x9, x13 x14 ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B hA hB
  obtain ⟨C₀, hC₀, N₀, h₀⟩ := hChange A B hA hB
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := hSquare A B hA hB
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := hRest A B hA hB
  refine ⟨C₀ + (C₁ + C₂), by positivity, max N₀ (max N₁ N₂), ?_⟩
  intro X hX
  have hX₀ : N₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁ : N₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX₂ : N₂ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let Q := (Ioc ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊)).filter
        (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
  let bad (q : ℕ) := ∃ d ∈ Ioc ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊), d ^ (2 : ℕ) ∣ q
  let cut (H : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then g n else 0, (ite_eq_left (Nat.zero_le H)).trans g.map_zero⟩
  let m : ArithmeticFunction ℝ := moebius
  let F (H K : ℕ) :=
    (m - cut H m) * ((vonMangoldt - cut K vonMangoldt) * (zeta : ArithmeticFunction ℝ))
  let old := F ((X ^ (5 : ℕ)).sqrt.sqrt.sqrt.sqrt) (X.sqrt.sqrt.sqrt)
  let next := F (⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊) (⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊)
  let correction := old - next
  let D (q r : ℕ) (f : ArithmeticFunction ℝ) :=
    (∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)
  obtain ⟨E₀, hE₀, hSum₀⟩ := h₀ X hX₀
  obtain ⟨E₁, hE₁, hSum₁⟩ := h₁ X hX₁
  obtain ⟨E₂, hE₂, hSum₂⟩ := h₂ X hX₂
  change ∀ q ∈ Q, 0 ≤ E₀ q ∧ ∀ r < q, r.Coprime q → |D q r correction| ≤ E₀ q at hE₀
  change ∀ q ∈ Q.filter bad, 0 ≤ E₁ q ∧ ∀ r < q, r.Coprime q → |D q r next| ≤ E₁ q at hE₁
  change ∀ q ∈ Q.filter (fun q => ¬ bad q), 0 ≤ E₂ q ∧
    ∀ r < q, r.Coprime q → |D q r next| ≤ E₂ q at hE₂
  have identity : old = correction + next := by
    dsimp only [correction]
    abel
  have distribute (q r : ℕ) : D q r old = D q r correction + D q r next := by
    conv_lhs => rw [identity]
    simp only [D, add_apply, sum_add_distrib, add_div]
    ring
  let E (q : ℕ) := E₀ q + if bad q then E₁ q else E₂ q
  change ∃ H : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ H q ∧ ∀ r < q, r.Coprime q → |D q r old| ≤ H q) ∧
    (∑ q ∈ Q, H q) ≤ (C₀ + (C₁ + C₂)) * (X : ℝ) / Real.log (X : ℝ) ^ A
  refine ⟨E, ?_, ?_⟩
  · intro q hq
    have part : 0 ≤ (if bad q then E₁ q else E₂ q) ∧
        ∀ r < q, r.Coprime q → |D q r next| ≤ (if bad q then E₁ q else E₂ q) := by
      by_cases h : bad q
      · simpa only [ite_eq_left h] using hE₁ q (mem_filter.mpr ⟨hq, h⟩)
      · simpa only [ite_eq_right h] using hE₂ q (mem_filter.mpr ⟨hq, h⟩)
    refine ⟨add_nonneg (hE₀ q hq).1 part.1, ?_⟩
    intro r hr hc
    rw [distribute]
    exact (abs_add_le _ _).trans (add_le_add ((hE₀ q hq).2 r hr hc) (part.2 r hr hc))
  · have hSum₀' : ∑ q ∈ Q, E₀ q ≤ C₀ * (X : ℝ) / Real.log (X : ℝ) ^ A := hSum₀
    have hSum₁' : ∑ q ∈ Q.filter bad, E₁ q ≤ C₁ * (X : ℝ) / Real.log (X : ℝ) ^ A := hSum₁
    have hSum₂' : ∑ q ∈ Q.filter (fun q => ¬ bad q), E₂ q ≤
        C₂ * (X : ℝ) / Real.log (X : ℝ) ^ A := hSum₂
    have partition : (∑ q ∈ Q, if bad q then E₁ q else E₂ q) =
        (∑ q ∈ Q.filter bad, E₁ q) + ∑ q ∈ Q.filter (fun q => ¬ bad q), E₂ q := by
      exact Finset.sum_ite (s := Q) (p := bad) E₁ E₂
    change (∑ q ∈ Q, (E₀ q + if bad q then E₁ q else E₂ q)) ≤ _
    rw [sum_add_distrib, partition, add_mul, add_mul, add_div, add_div]
    exact add_le_add hSum₀' (add_le_add hSum₁' hSum₂')
