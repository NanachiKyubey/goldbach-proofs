import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

def semiprimeZ (γ : ℝ) (X : ℕ) : ℕ := ⌈(X : ℝ) ^ γ⌉₊

def semiprimeRepresented (γ : ℝ) (X n : ℕ) : Prop :=
  ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
    semiprimeZ γ X ≤ q₁ ∧ q₁ < 2 * semiprimeZ γ X

def semiprimeFailures (γ : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun n => Even n ∧ ¬ semiprimeRepresented γ X n

def semiprimeIntervalRepresented (γ : ℝ) (X n : ℕ) : Prop :=
  ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
    semiprimeZ γ X ≤ q₁ ∧ q₁ < 2 * semiprimeZ γ X ∧
    q₁ * q₂ ∈ Ioc (X / 4) (X / 2)

def semiprimeIntervalFailures (γ : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun n => Even n ∧ ¬ semiprimeIntervalRepresented γ X n

def semiprimeSmallFactorFailures (ε : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter fun n => Even n ∧
    ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ * q₂ ∧
      (q₁ : ℝ) ≤ (n : ℝ) ^ ε

end

end Goldbach
