import Mathlib
import GRHCompact.Statements
import Goldbach.Defs
import Goldbach.ClassicalForm
import Goldbach.Defs2
import Goldbach.GeneralDefs
import Goldbach.EnergyKDefs
import Goldbach.SemiprimeDefs
import Goldbach.LinnikDefs
import Goldbach.Linnik4Defs
import Goldbach.Linnik5Defs
import Goldbach.SingleNPan
import Goldbach.SingleNPanGRH
import Goldbach.DigitsDefs
import MellinGoldbachDensity
import Goldbach.DualFamily
import Goldbach.WindowDensityDefs
import Goldbach.ParityDefs
import Goldbach.ParityAux
import Goldbach.ParityTowerExt
import Goldbach.BarrierDefs
import Goldbach.Barrier2Defs
import Goldbach.DoubleSieve7PublishedBound

/-!
# Statement-only auditable challenge file

This module imports only Mathlib, `Statements` (from the vendored compact GRH proof),
and definition-bearing modules (no generated certificate data and no proof of GRH).
Each Level-1 theorem is stated as a `Prop`-valued `abbrev` with no `sorry` and no `axiom`,
so that a reader can audit every claim without building or reading the proofs.

`Goldbach.Unconditional` imports `Main` (the vendored compact GRH proof) and the proof
modules directly and proves every one of the 113 Level-1 statements below without hypotheses.

The final section states the Level-2 `19/150` theorem, which retains the explicitly stated
published Kloosterman-sum hypothesis `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`
(proved in `Goldbach.DoubleSieve7Data150Endpoint`).
-/

set_option linter.unusedVariables false

namespace Goldbach.Challenge

open Goldbach Finset Filter
open Goldbach.Digits Goldbach.DualFamily Goldbach.Parity
open GoldbachBridge.GRHTransfer

/-! ## Headline textbook-form exceptional-set theorem (`29/225`, all even `4 ≤ n ≤ X`) -/

/-- Headline unconditional theorem: for every `θ > 29/225`, at most `C·X^θ` even integers
`4 ≤ n ≤ X` are not a sum of two primes. -/
abbrev goldbach_unconditional_classical_twenty_nine_225ths_stmt : Prop :=
  ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-! ## Core unconditional theorems (1/4, 1/3, Buchstab, semiprimes, Linnik K = 5, single-N decomposition) -/

abbrev goldbach_unconditional_quarter_stmt : Prop :=
  ∀ θ : ℝ, (1 / 4 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_third_stmt : Prop :=
  ∀ θ : ℝ, (1 / 3 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_asymptotic_third_stmt : Prop :=
  ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          (X : ℝ) ^ (1 - δ) <
            |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|).card : ℝ)
          ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_many_representations_third_stmt : Prop :=
  ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          Even n ∧ (primePairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)).card : ℝ)
          ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_buchstab_stmt : Prop :=
  ∀ θ : ℝ, (1841084030870174 / 10000000000000000 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_third_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
          (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((1 / 3 : ℝ) + ε))

abbrev goldbach_unconditional_semiprime_exceptional_stmt : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < (1 / 2 : ℝ) → ∀ θ : ℝ, γ < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((semiprimeFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_semiprime_small_factor_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          ((semiprimeSmallFactorFailures ε X).card : ℝ) ≤ C * (X : ℝ) ^ ε

abbrev goldbach_unconditional_semiprime_exceptional_interval_stmt : Prop :=
  ∀ (γ : ℝ)
      (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ), ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((semiprimeIntervalFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev linnik_five_powers_unconditional_stmt : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧
            1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
            p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ + 2 ^ ν₅ = N

abbrev linnik_five_powers_weighted_unconditional_stmt : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        Even N → (Goldbach.Linnik5.margin5 - ε) * Goldbach.Linnik5.scale5 N ≤
          Goldbach.Linnik.primeCount N 5) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (1 / 2 : ℝ) * Goldbach.Linnik5.scale5 N ≤ Goldbach.Linnik.primeCount N 5

abbrev propA_decomposition_unconditional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
        |Goldbach.SingleN.rN N -
          (Goldbach.SingleN.panMain (Goldbach.SingleN.panCut δ N) N -
            Goldbach.SingleN.panT (Goldbach.SingleN.panCut δ N) N)| ≤
          C * (N : ℝ) ^ (1 - δ) * Real.log (N : ℝ) ^ 3

abbrev propA_goldbach_of_W1_unconditional_stmt : Prop :=
  ∀ δ ≤ (1 / 2 : ℝ),
        (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          Goldbach.SingleN.panT (Goldbach.SingleN.panCut δ N) N ≤
            Goldbach.SingleN.panMain (Goldbach.SingleN.panCut δ N) N -
              (N : ℝ) ^ (1 - δ) * Real.log (N : ℝ) ^ 4) →
        ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N

/-! ## Double-sieve hierarchy (2/15 through 29/225) -/

abbrev goldbach_unconditional_double_sieve_stmt : Prop :=
  ∀ θ : ℝ, (2 / 15 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_two_fifteenths_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
          (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((2 / 15 : ℝ) + ε))

abbrev goldbach_unconditional_energy_two_two_fifteenths_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(2 / 15 + ε))

abbrev goldbach_unconditional_exceptional_two_fifteenths_of_energy_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (2 / 15 + ε)

abbrev goldbach_unconditional_small_energy_two_fifteenths_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
        (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (2 / 15 + ε)

abbrev goldbach_unconditional_eleven_84ths_stmt : Prop :=
  ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_eleven_84ths_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
          (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((11 / 84 : ℝ) + ε))

abbrev goldbach_unconditional_energy_two_eleven_84ths_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((11 / 84 : ℝ) + ε))

abbrev goldbach_unconditional_exceptional_eleven_84ths_of_energy_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ ((11 / 84 : ℝ) + ε)

abbrev goldbach_unconditional_small_energy_eleven_84ths_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
        (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((11 / 84 : ℝ) + ε)

abbrev goldbach_unconditional_few_pairs_eleven_84ths_stmt : Prop :=
  ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          (((Finset.Icc X (2 * X)).filter fun n =>
            Even n ∧ (primePairs n : ℝ) < (1 / 192000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
            ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_seventeen_131sts_stmt : Prop :=
  ∀ θ : ℝ, (17 / 131 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_two_seventeen_131sts_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((17 / 131 : ℝ) + ε))

abbrev goldbach_unconditional_small_energy_seventeen_131sts_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
        (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((17 / 131 : ℝ) + ε)

abbrev goldbach_unconditional_few_pairs_seventeen_131sts_stmt : Prop :=
  ∀ θ : ℝ, (17 / 131 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          (((Finset.Icc X (2 * X)).filter fun n =>
            Even n ∧ (primePairs n : ℝ) < (1 / 96000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
            ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_eighty_three_641sts_stmt : Prop :=
  ∀ θ : ℝ, (83 / 641 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_two_eighty_three_641sts_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((83 / 641 : ℝ) + ε))

abbrev goldbach_unconditional_small_energy_eighty_three_641sts_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
        (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((83 / 641 : ℝ) + ε)

abbrev goldbach_unconditional_few_pairs_eighty_three_641sts_stmt : Prop :=
  ∀ θ : ℝ, (83 / 641 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
          (((Finset.Icc X (2 * X)).filter fun n =>
            Even n ∧ (primePairs n : ℝ) < (1 / 768000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
            ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_twenty_nine_225ths_stmt : Prop :=
  ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

abbrev goldbach_unconditional_energy_twenty_nine_225ths_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε))

abbrev goldbach_unconditional_energy_two_twenty_nine_225ths_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε))

abbrev goldbach_unconditional_small_energy_twenty_nine_225ths_stmt : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k)
      (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
        (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε)

/-! ## Companion theorems (digits, short intervals, dual family, energy, subroot, progressions, Linnik K = 4, major arcs, third summand) -/

abbrev goldbach_unconditional_digit_restricted_stmt : Prop :=
  ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N

abbrev goldbach_unconditional_digit_restricted_count_stmt : Prop :=
  ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          |digitLam g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N| ≤
            ε * ((g : ℝ) - 1) ^ kdig g N

abbrev goldbach_unconditional_short_interval_log_square_stmt : Prop :=
  ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
        ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + C * Real.log x ^ 2 ∧ Even n ∧
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

abbrev goldbach_unconditional_short_interval_count_stmt : Prop :=
  ∃ (A c : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < c ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
        A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
        c * (x : ℝ) * h / Real.log (x : ℝ) ^ 2 ≤
          ∑ n ∈ Ioc x (x + h), ((mellinCentralGoldbachPairs x n).card : ℝ)

abbrev goldbach_unconditional_short_interval_positive_proportion_stmt : Prop :=
  ∃ (A κ : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < κ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
        A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
        ∃ S : Finset ℕ, κ * h ≤ (S.card : ℝ) ∧
          ∀ n ∈ S, x < n ∧ n ≤ x + h ∧ Even n ∧
            ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

abbrev goldbach_unconditional_window_density_stmt : Prop :=
  ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
        c * Real.log x ^ 2 ≤ ((goldbachNumbersIn ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).card : ℝ)

abbrev goldbach_unconditional_iff_neg_one_mem_or_double_stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (hN : 3 ≤ N), (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
        ((-1 : (ZMod N)ˣ) ∈ ratioSet N ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p)

abbrev dual_family_exceptional_unconditional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
        (((Finset.univ : Finset (ZMod N)ˣ) \ ratioSet N).card : ℝ) ≤ C * Real.log N ^ 5

abbrev goldbach_unconditional_energy_two_third_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 3 + ε))

abbrev goldbach_unconditional_exceptional_third_of_energy_stmt : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (1 / 3 + ε)

abbrev goldbach_unconditional_exceptional_half_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B

abbrev goldbach_unconditional_diffAt_exceptional_half_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((diffFailuresAt X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B

abbrev goldbach_unconditional_diff_exceptional_half_range_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
        ((diffFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B

abbrev goldbach_unconditional_diff_exceptional_half_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
        ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (1 / 2 : ℝ) * (Real.log Y) ^ B

abbrev goldbach_unconditional_signed_exceptional_half_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B

abbrev goldbach_unconditional_sum_exceptional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (2 / 3 : ℝ) * (Real.log X) ^ 5

abbrev goldbach_unconditional_diff_exceptional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
        ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (2 / 3 : ℝ) * (Real.log Y) ^ 5

abbrev goldbach_unconditional_signed_exceptional_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (2 / 3 : ℝ) * (Real.log X) ^ 5

abbrev goldbach_unconditional_sum_exceptional_three_quarters_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log X) ^ 4

abbrev goldbach_unconditional_diff_exceptional_three_quarters_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
        ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ 4

abbrev goldbach_unconditional_signed_exceptional_three_quarters_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log X) ^ 4

abbrev goldbach_unconditional_power_saving_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ ((49 : ℝ) / 100)

abbrev goldbach_unconditional_power_saving_range_stmt : Prop :=
  ∀ (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 10), ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c)

abbrev goldbach_unconditional_power_saving_third_stmt : Prop :=
  ∀ (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 6), ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c)

abbrev goldbach_unconditional_subroot_stmt : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_diff_stmt : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
        ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_both_stmt : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
        (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
          C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_sixth_stmt : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_diff_sixth_stmt : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_both_sixth_stmt : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
          C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

abbrev goldbach_unconditional_subroot_fifth_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ)))

abbrev goldbach_unconditional_subroot_diff_fifth_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ)))

abbrev goldbach_unconditional_subroot_both_fifth_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
          C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ)))

abbrev goldbach_unconditional_subroot_quarter_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ)))

abbrev goldbach_unconditional_subroot_diff_quarter_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ)))

abbrev goldbach_unconditional_subroot_both_quarter_stmt : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
          C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ)))

abbrev goldbach_unconditional_sum_energy_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ sumFailures X →
        ((A.card : ℝ)) ^ 4 ≤
          C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

abbrev goldbach_unconditional_diff_energy_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ diffFailuresAt X →
        ((A.card : ℝ)) ^ 4 ≤
          C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

abbrev goldbach_unconditional_small_energy_sets_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ) (κ : ℝ), 3 ≤ X → A ⊆ sumFailures X →
        0 ≤ κ → (Finset.addEnergy A A : ℝ) ≤ κ * (A.card : ℝ) ^ 2 →
        ((A.card : ℝ)) ^ 2 ≤ C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B

abbrev goldbach_unconditional_progression_sum_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
          C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

abbrev goldbach_unconditional_progression_diff_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
          C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

abbrev goldbach_unconditional_progression_sum_sqrt_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
          C * Real.sqrt H * (Real.log (2 * X)) ^ B

abbrev goldbach_unconditional_progression_diff_sqrt_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
          C * Real.sqrt H * (Real.log (2 * X)) ^ B

abbrev goldbach_unconditional_row_sum_energy_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
        A ⊆ (range H).filter (fun j => n₀ + d * j ∈ sumFailures X) →
        (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

abbrev goldbach_unconditional_row_diff_energy_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
        A ⊆ (range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X) →
        (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

abbrev goldbach_unconditional_progression_contains_sum_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
        (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
        C * (Real.log (2 * X)) ^ B < (L : ℝ) →
        ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n₀ + d * j

abbrev goldbach_unconditional_progression_contains_diff_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
        (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
        C * (Real.log (2 * X)) ^ B < (L : ℝ) →
        ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + (n₀ + d * j) = q

abbrev goldbach_unconditional_nearby_both_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n d J : ℕ), Even n → 0 < d →
        C * (Real.log (2 * n)) ^ B < (J : ℝ) → 4 * d * J ≤ n →
        ∃ j, 1 ≤ j ∧ j ≤ J ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * d * j) ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * d * j) = q)

abbrev goldbach_unconditional_three_primes_stmt : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

abbrev goldbach_unconditional_four_primes_stmt : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
        ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n

abbrev goldbach_unconditional_plus_two_squares_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
        C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
        ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2

abbrev goldbach_unconditional_plus_two_squares_diff_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
        C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
        ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q

abbrev goldbach_unconditional_plus_two_squares_both_stmt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
        C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
        ∃ s, 1 ≤ s ∧ s ≤ S ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q)

abbrev linnik_four_powers_grh_unconditional_stmt : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
          p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N

abbrev linnik_four_powers_grh_weighted_unconditional_stmt : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
        (Goldbach.Linnik4.margin4 (Goldbach.Linnik4.cls N) - ε) * Goldbach.Linnik.scale N ≤
          Goldbach.Linnik4.TW N) ∧
        ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5 / 1000 : ℝ) * Goldbach.Linnik.scale N ≤
          Goldbach.Linnik.primeCount N 4

abbrev goldbach_unconditional_third_summand_stmt : Prop :=
  ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ),
          (∀ b ∈ B, 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b) → C * (N : ℝ) ^ θ < (B.card : ℝ) →
            ∃ b ∈ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q + b = N

abbrev three_primes_unconditional_stmt : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N

abbrev two_primes_and_kth_power_unconditional_stmt : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
        ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N

abbrev goldbach_unconditional_moving_window_stmt : Prop :=
  MovingWindowBound

abbrev charSumBound_unconditional_stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ CharSumBound K

abbrev majorArcBound_unconditional_stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
        ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
          K * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ 2

abbrev majorArcSqrtBound_log_sq_unconditional_stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
        ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
          K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2

/-! ## Elementary theorems (2-adic parity tower and dilution barriers) -/

abbrev parity_pair_count_of_stmt : Prop :=
  Goldbach.Parity.parity_pair_count

abbrev parity_two_shapes_of_stmt : Prop :=
  Goldbach.Parity.parity_two_shapes

abbrev parity_two_p_of_stmt : Prop :=
  Goldbach.Parity.parity_two_p

abbrev parity_two_pq_of_stmt : Prop :=
  Goldbach.Parity.parity_two_pq

abbrev parity_tower_of_stmt : Prop :=
  Goldbach.Parity.parity_tower

abbrev jacobiOdd_stmt : Prop :=
  Goldbach.Parity.JacobiOdd

abbrev parity_pair_count_valuation_stmt : Prop :=
  ∀ {M : ℕ} (hM : M % 8 = 7), padicValNat 2 (pairCount (2 * M)) + 3 = padicValNat 2 (ArithmeticFunction.sigma 1 M)

abbrev parity_rho_odd_iff_prime_pow_sq_stmt : Prop :=
  ∀ {a : ℕ} (ha : a % 8 = 3), rho a % 2 = 1 ↔ PrimePowSq a

abbrev parity_shape_pair_count_mod_two_stmt : Prop :=
  ∀ {N : ℕ} (hN : N % 16 = 14), shapePairCount N % 2 = (ArithmeticFunction.sigma 1 (N / 2) / 8) % 2

abbrev parity_prime_double_counts_stmt : Prop :=
  ∀ {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7), pairCount (2 * p) = (p + 1) / 8 ∧ shapePairCount (2 * p) % 2 = 1

abbrev parity_prime_double_split_shapes_stmt : Prop :=
  ∀ {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7), ∃ a b : ℕ, a + b = 2 * p ∧ a % 16 = 3 ∧ b % 16 = 11 ∧
        (∃ q k m : ℕ, q.Prime ∧ q % 8 = 3 ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2) ∧
        (∃ r l n : ℕ, r.Prime ∧ r % 8 = 3 ∧ Nat.Coprime r n ∧ b = r ^ (4 * l + 1) * n ^ 2)

abbrev dilution_barrier_stmt : Prop :=
  Goldbach.BarrierStatement

abbrev dilution_barrier_grh_stmt : Prop :=
  Goldbach.BarrierGRHStatement

abbrev dilution_barrier_exact_stmt : Prop :=
  Goldbach.Barrier2Statement

/-! ## Level-2 conditional theorem (`19/150`, explicit published Kloosterman hypothesis) -/

/-- Under `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)` and Dirichlet GRH
(`DirichletLZerosOnLine`, discharged unconditionally by `Main.LFunction_eq_zero_re`),
at most `C·X^θ` even `n ∈ [X, 2X]` are not sums of two primes for every `θ > 19/150`.
Proved in `Goldbach.DoubleSieve7Data150Endpoint`. -/
abbrev goldbach_level2_nineteen_150ths_stmt : Prop :=
  Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) →
    DirichletLZerosOnLine →
      ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The Level-2 bound with Dirichlet GRH discharged by `Main`: the published Kloosterman bound
is the only hypothesis. Proved in `Goldbach.Published.Spectral150`. -/
abbrev goldbach_nineteen_150ths_of_published_bound_stmt : Prop :=
  Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) →
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The same for the classical exceptional set: even `n` with `4 ≤ n ≤ X` that are not sums of
two primes. Proved in `Goldbach.Published.Spectral150`. -/
abbrev goldbach_classical_nineteen_150ths_of_published_bound_stmt : Prop :=
  Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) →
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

end Goldbach.Challenge
