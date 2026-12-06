import Goldbach.ShortIntervals
import Goldbach.WindowDensityStmt
import Goldbach.Semiprime
import Goldbach.Digits

/-! Local windows, semiprimes, and restricted digits. -/

namespace Goldbach.Canonical

open Finset Filter
open scoped BigOperators Classical

theorem goldbach_short_interval_log_square (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + C * Real.log x ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n :=
  Goldbach.goldbach_short_interval_log_square H

theorem goldbach_short_interval_count (H : DirichletLZerosOnLine) :
    ∃ (A c : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < c ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      c * (x : ℝ) * h / Real.log (x : ℝ) ^ 2 ≤
        ∑ n ∈ Ioc x (x + h),
          ((((x.primesLE).filter (fun p : ℕ => (1 / 4 : ℝ) * x < (p : ℝ) ∧
            (p : ℝ) ≤ (1 / 2 : ℝ) * x ∧ Nat.Prime (n - p)))).card : ℝ) := by
  have hp (x n : ℕ) : GoldbachBridge.GRHTransfer.mellinCentralGoldbachPairs x n =
      (x.primesLE).filter (fun p : ℕ => (1 / 4 : ℝ) * x < (p : ℝ) ∧
        (p : ℝ) ≤ (1 / 2 : ℝ) * x ∧ Nat.Prime (n - p)) := by
    ext p
    have hquarter : 0 ≤ (1 / 4 : ℝ) * x := by positivity
    have hhalf : 0 ≤ (1 / 2 : ℝ) * x := by positivity
    have hp₁ : p ≤ ⌊(1 / 2 : ℝ) * x⌋₊ ↔ (p : ℝ) ≤ (1 / 2 : ℝ) * x := Nat.le_floor_iff hhalf
    have hp₂ : p ≤ ⌊(1 / 4 : ℝ) * x⌋₊ ↔ (p : ℝ) ≤ (1 / 4 : ℝ) * x := Nat.le_floor_iff hquarter
    simp only [GoldbachBridge.GRHTransfer.mellinCentralGoldbachPairs, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hmem, hq⟩
      obtain ⟨hprime, hlo, hhi⟩ := GoldbachBridge.GRHTransfer.mellin_mem_central_primes hmem
      have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
      exact ⟨⟨Nat.cast_le.mp (show (p : ℝ) ≤ x by linarith), hprime⟩, by linarith, by linarith, hq⟩
    · rintro ⟨⟨_, hprime⟩, hlo, hhi, hq⟩
      refine ⟨mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₁.mpr hhi, hprime⟩, ?_⟩, hq⟩
      exact fun hp => (not_le_of_gt hlo) (hp₂.mp (Nat.mem_primesLE.mp hp).1)
  simpa only [hp] using Goldbach.goldbach_short_interval_count H

theorem goldbach_short_interval_positive_proportion (H : DirichletLZerosOnLine) :
    ∃ (A κ : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < κ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      κ * h ≤ (((Ioc x (x + h)).filter (fun n =>
        Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) :=
  Goldbach.goldbach_short_interval_positive_proportion H

theorem goldbach_window_density (H : DirichletLZerosOnLine) :
    ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
      c * Real.log x ^ 2 ≤
        (((Ioc ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).filter (fun n =>
          Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) := by
  simpa only [Goldbach.goldbachNumbersIn] using Goldbach.goldbach_window_density H

theorem goldbach_semiprime_exceptional (H : DirichletLZerosOnLine) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      let z : ℕ := ⌈(X : ℝ) ^ γ⌉₊
      (((Icc X (2 * X)).filter (fun n => Even n ∧
        ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
          z ≤ q₁ ∧ q₁ < 2 * z)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, hbound⟩ := Goldbach.goldbach_semiprime_exceptional H γ hγ hγ' θ hθ
  refine ⟨C, hC, fun X hX => ?_⟩
  convert hbound X hX using 3
  ext n
  simp only [Goldbach.semiprimeFailures, mem_filter]
  rfl

theorem goldbach_semiprime_exceptional_interval (H : DirichletLZerosOnLine) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      let z : ℕ := ⌈(X : ℝ) ^ γ⌉₊
      (((Icc X (2 * X)).filter (fun n => Even n ∧
        ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
          z ≤ q₁ ∧ q₁ < 2 * z ∧ q₁ * q₂ ∈ Ioc (X / 4) (X / 2))).card : ℝ) ≤
        C * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, hbound⟩ := Goldbach.goldbach_semiprime_exceptional_interval H γ hγ hγ' θ hθ
  refine ⟨C, hC, fun X hX => ?_⟩
  convert hbound X hX using 3
  ext n
  simp only [Goldbach.semiprimeIntervalFailures, mem_filter]
  rfl

theorem goldbach_semiprime_small_factor (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter (fun n => Even n ∧
        ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
          (q₁ : ℝ) ≤ (n : ℝ) ^ ε)).card : ℝ) ≤ C * (X : ℝ) ^ ε := by
  simpa only [Goldbach.semiprimeSmallFactorFailures] using Goldbach.goldbach_semiprime_small_factor H ε hε

theorem goldbach_digit_restricted (H : DirichletLZerosOnLine) :
    ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N :=
  Goldbach.goldbach_digit_restricted H

theorem goldbach_digit_restricted_count (H : DirichletLZerosOnLine) :
    ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        let k := Nat.log g N
        let D := (range g).erase b
        let A := Nat.rec (motive := fun _ => Finset ℕ) {0}
          (fun _ S => (S ×ˢ D).image (fun (a, d) => d + g * a)) k
        let s := (g : ℝ) / (Nat.totient g : ℝ) *
          ((D.filter (fun d => (N - d).Coprime g)).card : ℝ) / ((g : ℝ) - 1)
        |(∑ a ∈ A, ArithmeticFunction.vonMangoldt (N - a)) - s * ((g : ℝ) - 1) ^ k| ≤
          ε * ((g : ℝ) - 1) ^ k := by
  have h (g b k : ℕ) : Goldbach.Digits.digitSet g b k =
      Nat.rec (motive := fun _ => Finset ℕ) {0}
        (fun _ S => (S ×ˢ (range g).erase b).image (fun (a, d) => d + g * a)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Goldbach.DigitsSet.digitSet_succ, ih]
  simpa only [Goldbach.Digits.digitLam, Goldbach.Digits.singA, Goldbach.Digits.dset,
    Goldbach.Digits.kdig, h] using Goldbach.goldbach_digit_restricted_count H

end Goldbach.Canonical
