import Goldbach.Defs

/-!
# Goldbach: statements for the sub-square-root exceptional-set theorem

Proof outline:

1. `MovingWindowBound`: under GRH, the mean square over starting points of prime character
   sums in a moving window is `≪ X h (log X)^B`, uniformly in the modulus.
2. `ProgressionSumBound`: hence every arithmetic progression of `H` integers, with any step,
   contains `≪ H^{2/3} (log X)^B` even numbers in `[X, 2X]` that are not sums of two primes.
3. `SumEnergyBound`: any set `A` of such exceptions has additive energy
   `≫ |A|^4 / (√X (log X)^B)`.
4. `DenseProgressionFromEnergy`: an additive-combinatorial input (Balog–Szemerédi–Gowers,
   Sanders's Bogolyubov–Ruzsa theorem, Plünnecke–Ruzsa), stated for finite sets of integers.
   It is stated here as a `Prop`; it is proved in `Goldbach.Main5`
   (`denseProgressionFromEnergy`) from `Goldbach.BSG` and `Goldbach.Bogolyubov`.
5. Conclusion: `#sumFailures X ≤ C √X exp(-(log X)^η)`.

Imports Mathlib only.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- Moving-window variance of prime character sums (statement (6) of the theory note, with
`Λ` in place of `ϑ`). -/
def MovingWindowBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X m h : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    3 ≤ X → m ≤ 4 * X ^ 2 → 1 ≤ h → h ≤ X →
    ∑ s ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc s (s + h), vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      C * (X : ℝ) * h * (Real.log (2 * X)) ^ B

/-- Few exceptions on every arithmetic progression, uniformly in the step. -/
def ProgressionSumBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
      C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

/-- Even `n ∈ [X, 2X]` that are not a difference `q - p` of primes with `q ≤ 4X`. -/
noncomputable def diffFailuresAt (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q)

/-- The same for differences. -/
def ProgressionDiffBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
      C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

/-- Sets of exceptions have large additive energy. -/
def SumEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ sumFailures X →
    ((A.card : ℝ)) ^ 4 ≤
      C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

/-- The same for differences. -/
def DiffEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ diffFailuresAt X →
    ((A.card : ℝ)) ^ 4 ≤
      C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

/-- Additive-combinatorial input.  If a finite nonempty set `A` of integers has additive
energy at least `|A|³ / K`, then some arithmetic progression of `H` terms contains at least
`H / K^c` elements of `A`, where `log |A| ≤ c (1 + log K)^c (1 + log H)`.

Derivation from the literature: Balog–Szemerédi–Gowers gives `B ⊆ A` with
`|B| ≥ |A| / (2K)^{c₁}` and `|B - B| ≤ (2K)^{c₁} |B|`; Sanders's Bogolyubov–Ruzsa theorem
(Analysis & PDE 5 (2012), Theorem 1.1) gives a proper generalized arithmetic progression in
`2B - 2B` of rank `O(log^{O(1)} K)` and size `≥ |B| exp(-O(log^{O(1)} K))`; its longest side is an
arithmetic progression `P₀` with `log |P₀| ≥ log |P| / rank`; and by Plünnecke–Ruzsa
`|B - P₀| ≤ |3B - 2B| ≤ (2K)^{5c₁} |B|`, so some translate of `P₀` contains at least
`|P₀| / (2K)^{5c₁}` elements of `B`. -/
def DenseProgressionFromEnergy : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
      Real.log (A.card : ℝ) ≤ c * (1 + Real.log K) ^ c * (1 + Real.log (H : ℝ)) ∧
      (H : ℝ) ≤ K ^ c * (((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ A)).card : ℝ)

/-- The target: a bound below `√X` by a factor `exp((log X)^η)`. -/
def SumSubrootBound : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

/-- The same for differences. -/
def DiffSubrootBound : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
    ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

end Goldbach
