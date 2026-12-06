import Mathlib

/-!
# Goldbach: shared definitions and interface statements

A discrete circle-method route to exceptional-set bounds for sums and differences of two
primes.  Everything here is Mathlib-only.  The Riemann hypothesis for Dirichlet L-functions
enters only as the explicit hypothesis `DirichletLZerosOnLine`, which is consumed in
`Goldbach.MajorArcGRH`, `Goldbach.MajorArcSqrt*` and `Goldbach.MovingWindow*`.

The interface statements are `Prop`-valued definitions.  Each module proves one or more of
them; the assembly module combines them. Every downstream module depends on this file.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- `e x = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

/-- Exponential sum `∑_{1 ≤ m ≤ N} f m · e(m α)`. -/
noncomputable def expSum (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, f m * e (m * α)

/-- The von Mangoldt function as a complex sequence. -/
noncomputable def vM (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)

/-- `μ(q)/φ(q)` as a complex number. -/
noncomputable def muOverPhi (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)

/-- Model weights `w_d = d · ∑_{q ≤ Q0, d ∣ q} μ(q) μ(q/d) / φ(q)`. -/
noncomputable def modelWeight (Q0 d : ℕ) : ℝ :=
  (d : ℝ) * ∑ q ∈ (Icc 1 Q0).filter (fun q => d ∣ q),
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
      (Nat.totient q : ℝ)

/-- The truncated Ramanujan (Selberg-type) model of `Λ`:
`Λ*(m) = ∑_{d ∣ m, d ≤ Q0} w_d = ∑_{q ≤ Q0} μ(q) c_q(m) / φ(q)`. -/
noncomputable def modelR (Q0 m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m), modelWeight Q0 d

/-- The model as a complex sequence. -/
noncomputable def model (Q0 : ℕ) (m : ℕ) : ℂ := ((modelR Q0 m : ℝ) : ℂ)

/-- `∑_{m₁ + m₂ = n, 1 ≤ m₁, m₂ ≤ N} f m₁ · g m₂`. -/
noncomputable def addCount (f g : ℕ → ℂ) (N n : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N), f m * g (n - m)

/-- `∑_{1 ≤ m, m + h ≤ N} f m · conj (g (m + h))`. -/
noncomputable def subCount (f g : ℕ → ℂ) (N h : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 (N - h), f m * (starRingEnd ℂ) (g (m + h))

/-- `G(Q0) = ∑_{q ≤ Q0} μ(q)² / φ(q)`. -/
noncomputable def selbergG (Q0 : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q0, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)

/-! ## Interface statements -/

/-- I1a (module `Fourier`). -/
def FourierSumBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ n ∈ Icc 1 (2 * N), ‖addCount f f N n - addCount g g N n‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

/-- I1b (module `Fourier`). -/
def FourierDiffBound : Prop :=
  ∀ (f g : ℕ → ℂ) (N : ℕ) (B : ℝ), (∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B) →
    ∑ h ∈ Icc 1 N, ‖subCount f f N h - subCount g g N h‖ ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)

/-- I2a (module `ModelMajor`): the model on a major arc. -/
def ModelMajorArcBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
    (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
    ‖expSum (model Q0) N ((a : ℝ) / q + β) -
        (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
      C * Wm * ((1 + (N : ℝ) * |β|) * ((Q0 : ℝ) / q) + ((Q0 : ℝ) + q) * (1 + Real.log q))

/-- I2b (module `ModelMajor`): crude size of the weights. -/
def ModelWeightBound : Prop :=
  ∀ (Q0 d : ℕ), 1 ≤ Q0 → |modelWeight Q0 d| ≤ 8 * (Q0 : ℝ) ^ (1 / 4 : ℝ)

/-- I2c (module `ModelMajor`): crude lower bound for Euler's totient. -/
def TotientLowerBound : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (Nat.totient q : ℝ)

/-- I3a (module `ModelCount`): the model's Goldbach count is at least `n - O(1)` for even `n`. -/
def ModelSumLower : Prop :=
  ∀ (Q0 N n : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ n → n ≤ N → Even n →
    (n : ℝ) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (addCount (model Q0) (model Q0) N n).re

/-- I3b (module `ModelCount`): the model's pair count at an even shift `h`. -/
def ModelDiffLower : Prop :=
  ∀ (Q0 N h : ℕ) (Wm : ℝ), 2 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) → 1 ≤ h → h ≤ N → Even h →
    ((N : ℝ) - h) - 2 * ((Q0 : ℝ) * Wm) ^ 2 ≤ (subCount (model Q0) (model Q0) N h).re

/-- I3c (module `ModelCount`): mean square of the model. -/
def ModelL2Bound : Prop :=
  ∀ (Q0 N : ℕ) (Wm : ℝ), 1 ≤ Q0 → (∀ d, |modelWeight Q0 d| ≤ Wm) →
    ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 ≤ (N : ℝ) * selbergG Q0 + 2 * ((Q0 : ℝ) * Wm) ^ 2

/-- I3d (module `ModelCount`): `G(Q0) ≪ 1 + log Q0`. -/
def SelbergGLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ C * (1 + Real.log Q0)

/-- I4 (module `MajorArcGRH`, proved from `DirichletLZerosOnLine`): `Λ` on a major arc. -/
def MajorArcBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
    ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      K * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ 2

/-! ## Exceptional sets -/

/-- Even `n ∈ [X, 2X]` that are not a sum of two primes. -/
noncomputable def sumFailures (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

/-- Even `h ∈ [1, X]` that are not a difference `q - p` of two primes with `q ≤ Y`. -/
noncomputable def diffFailures (X Y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun h => Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q)

/-- Even `n ∈ [X, 2X]` that are neither a sum of two primes nor a difference of two primes
`≤ Y`. -/
noncomputable def signedFailures (X Y : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + n = q)

end Goldbach
