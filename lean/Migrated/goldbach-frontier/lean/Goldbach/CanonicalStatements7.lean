import Goldbach.Barrier2
import Goldbach.SingleNPanGRH

/-! The exact dilution barrier and the single-target Pan identities. -/

namespace Goldbach.Canonical

open Finset
open scoped BigOperators Classical

theorem dilution_barrier_exact :
    ∀ N : ℕ, 17 ≤ N →
      let Λ₁ := fun n : ℕ => if n.Prime then Real.log n else 0
      let P := Nat.findGreatest (fun c =>
        ((((range N).filter (fun p => p.Prime ∧ p < N - p ∧ (N - p).Prime)).filter
          (fun p => p ≤ c)).card ≤ 3)) ((N - 1) / 2)
      ∃ w : ℕ → ℝ,
        ((∀ n, w n ≠ 0 → n.Prime ∧ n < N) ∧
          (∀ n, 0 ≤ w n ∧ w n ≤ 3 * Λ₁ n) ∧
          (∀ a b : ℕ, a + b = N → w a * w b = 0)) ∧
        (∀ n, w n ≤ 2 * Λ₁ n) ∧
        (∀ y ≤ N, |∑ n ∈ Icc 1 y, (w n - Λ₁ n)| ≤ 7 * Real.log N) ∧
        (∀ n ≤ P, w n = Λ₁ n) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
          ‖∑ n ∈ Icc 1 y, ((w n - Λ₁ n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
            26 * Real.sqrt ((y : ℝ) + 1) * Real.log N) ∧
        (∀ k ≤ N ^ 3, ∀ y ≤ N,
          ‖∑ n ∈ Icc 1 y, ((w n - Λ₁ n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.ofReal ((n : ℝ) * ((k : ℝ) / (N : ℝ) ^ 3)) * Complex.I)‖ ≤
            26 * Real.sqrt ((y : ℝ) + 1) * Real.log N) ∧
        (∀ f : ℕ → ℝ, |∑ n ∈ Icc 1 N, (w n - Λ₁ n) * f n| ≤
          7 * Real.log N * (|f N| + ∑ n ∈ Ico 1 N, |f (n + 1) - f n|)) ∧
        (|∑ n ∈ Icc 1 N, (w n - Λ₁ n) / (n : ℝ)| ≤ 7 * Real.log N / ((P : ℝ) + 1)) := by
  intro N hN
  obtain ⟨w, hw, htwo, hprefix, hcut, hchar, hexp, hf, hinv⟩ := Goldbach.dilution_barrier_exact N hN
  exact ⟨w, hw, htwo, hprefix, hcut, hchar, hexp, hf, hinv⟩

theorem propA_decomposition (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
      let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
      let M := -∑ d ∈ Icc 1 (N - 1), if N.Coprime d then
        (ArithmeticFunction.moebius d : ℝ) * Real.log d *
          (((N - d * (K + 1) : ℕ) : ℝ) / d.totient) else 0
      let T := ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 ((N - 1) / k),
        (ArithmeticFunction.moebius j : ℝ) * Real.log j * ArithmeticFunction.vonMangoldt (N - k * j)
      |(∑ m ∈ Icc 1 (N - 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)) -
        (M - T)| ≤ C * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3 := by
  simpa only [Goldbach.SingleN.rN, Goldbach.SingleN.panMain, Goldbach.SingleN.panT, Goldbach.SingleN.panCut]
    using Goldbach.SingleN.propA_decomposition H

theorem propA_goldbach_of_W1 (H : DirichletLZerosOnLine) (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hW1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
      let M := -∑ d ∈ Icc 1 (N - 1), if N.Coprime d then
        (ArithmeticFunction.moebius d : ℝ) * Real.log d *
          (((N - d * (K + 1) : ℕ) : ℝ) / d.totient) else 0
      let T := ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 ((N - 1) / k),
        (ArithmeticFunction.moebius j : ℝ) * Real.log j * ArithmeticFunction.vonMangoldt (N - k * j)
      T ≤ M - (N : ℝ) ^ (1 - δ) * Real.log N ^ 4) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  Goldbach.SingleN.propA_goldbach_of_W1 H δ hδ hW1

end Goldbach.Canonical
