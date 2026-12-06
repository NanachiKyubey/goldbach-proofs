import Goldbach.GeneralDefs

/-!
# Finite-grid interfaces for the signed rough-number minorant

Each declaration
whose name starts with `sr_` is a proof obligation. Every restricted grid sum
has the same ambient denominator `P X`.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

structure SRParams where
  t : ℝ
  a : ℝ
  quarter_lt : 1 / 4 < t
  t_lt_a : t < a
  a_le_third : a ≤ 1 / 3

def srNu (p : SRParams) : ℝ := p.t / 8
def srR (p : SRParams) : ℝ := (p.a - p.t) / 4
def srLambda (p : SRParams) : ℝ := srR p / 10
def srEps (p : SRParams) : ℝ := srLambda p / 100
def srD (X : ℕ) (p : SRParams) : ℝ := x X ^ srR p
def srZ (X : ℕ) (p : SRParams) : ℕ := ⌈x X ^ p.t⌉₊
def srR₀ (X : ℕ) (p : SRParams) : ℕ := ⌊x X ^ srNu p⌋₊
def srBmin (X : ℕ) (p : SRParams) : ℝ := x X ^ (srNu p / 2)
def srEta (X : ℕ) : ℝ := 1 / L X ^ 5
def srV (X : ℕ) (p : SRParams) : ℝ := x X ^ (-srLambda p)
def srDiv (X : ℕ) (p : SRParams) : ℝ := x X ^ srLambda p
def srGamma (X : ℕ) (p : SRParams) : ℝ := 2 * srDiv X p / srV X p

def srI (X : ℕ) : Finset ℕ := Ioc (X / 4) (X / 2)
def srPrimeSlice (X k : ℕ) : Finset ℕ := (Ioc (X / 4 / k) (X / 2 / k)).filter Nat.Prime
def srPrimeBand (X : ℕ) (b : ℝ) : Finset ℕ :=
  (Icc ⌈x X ^ (1 / 4 : ℝ)⌉₊ ⌊x X ^ b⌋₊).filter Nat.Prime
def srHarm (X : ℕ) (b : ℝ) : ℝ := ∑ q ∈ srPrimeBand X b, (q : ℝ)⁻¹

/-- The rough indicator includes 1. The zero input has weight zero. -/
def srPhi (z' n : ℕ) : ℝ :=
  if 0 < n ∧ ∀ q ∈ n.primeFactors, z' ≤ q then 1 else 0

def srMarks (X : ℕ) (p : SRParams) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => srZ X p ≤ q ∧ q ≤ (X / 2).sqrt

def srW (X : ℕ) (p : SRParams) (n : ℕ) : ℝ :=
  if n ∈ srI X then Real.log (x X) *
    (srPhi (srZ X p) n - ∑ q ∈ srMarks X p n, srPhi (srZ X p) (n / q)) else 0

def srWC (X : ℕ) (p : SRParams) (n : ℕ) : ℂ := srW X p n
def srMass (X : ℕ) (p : SRParams) : ℝ := ∑ n ∈ srI X, srW X p n
def srLoss (X : ℕ) (p : SRParams) (j : ℕ) : ℝ :=
  ∑ n ∈ (srI X).filter (fun n => ¬ n.Prime ∧ n.primeFactorsList.length = j), -srW X p n
def srWhat (X : ℕ) (p : SRParams) : ℝ → ℂ := expSum (srWC X p) (Y X)
def srf₀ (X : ℕ) (p : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then vM n - model (srR₀ X p) n else 0
def srF₀ (X : ℕ) (p : SRParams) : ℝ → ℂ := expSum (srf₀ X p) (Y X)

def srTargets (X : ℕ) (p : SRParams) (A : Finset ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ p.a⌉₊
def srAhat (A : Finset ℕ) (α : ℝ) : ℂ := ∑ n ∈ A, e ((n : ℝ) * α)
def srSpec (X : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (grid (P X)).filter fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
def srLevel (X : ℕ) (A : Finset ℕ) (i j : ℕ) : Finset ℕ :=
  (srSpec X A).filter fun k =>
    (chosenArc X k).val.q ∈ J_N (2 ^ i) ∧
    (2 : ℝ) ^ j ≤ B_k X k ∧ B_k X k < (2 : ℝ) ^ (j + 1)
def srUpper (X : ℕ) (A : Finset ℕ) (b : ℝ) : Finset ℕ :=
  (srSpec X A).filter fun k => b ≤ B_k X k
def srMaxDiv (X : ℕ) : ℕ := (Icc 1 X).sup fun n => n.divisors.card
def srOrder (X : ℕ) (B' : ℝ) : ℕ := ⌈8 * x X / B'⌉₊
def srAvg (X : ℕ) (E : Finset ℕ) (f' : ℕ → ℝ) : ℝ := (∑ k ∈ E, f' k) / (P X : ℝ)
def srEnvelope (X : ℕ) (p : SRParams) (k : ℕ) : ℝ := x X ^ srEps p * (x X / B_k X k)
def srUsable (X : ℕ) (p : SRParams) (A : Finset ℕ) : Finset ℕ :=
  (srUpper X A (srBmin X p)).filter fun k => 2 * srEnvelope X p k < ‖srF₀ X p (α_k X k)‖
def srMixed (X : ℕ) (p : SRParams) (k : ℕ) : ℝ := ‖srF₀ X p (α_k X k)‖ * ‖srWhat X p (α_k X k)‖

/-! ## Exact coefficient and rectangle data -/

def srLeast (X n : ℕ) : ℕ := if n = 1 then Y X + 1 else n.minFac
def srSmooth (X : ℕ) (p : SRParams) (d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q < srZ X p
def srMu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def srSmall (X : ℕ) (p : SRParams) (d : ℕ) : ℝ :=
  if srSmooth X p d ∧ (d : ℝ) < srD X p then srMu d else 0
def srStop (X : ℕ) (p : SRParams) (s' : ℕ) : Prop :=
  srSmooth X p s' ∧ srD X p ≤ (s' : ℝ) ∧ ((s' / srLeast X s' : ℕ) : ℝ) < srD X p
def srSmallSum (X : ℕ) (p : SRParams) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, srSmall X p d
def srStoppedSum (X : ℕ) (p : SRParams) (n : ℕ) : ℝ :=
  ∑ s' ∈ n.divisors.filter (srStop X p), srMu s' * srPhi (srLeast X s') (n / s')

def srTypeICoeff (X : ℕ) (p : SRParams) (k : ℕ) : ℝ :=
  Real.log (x X) * (srSmall X p k - ∑ q ∈ srMarks X p k, srSmall X p (k / q))
def srTypeI (X : ℕ) (p : SRParams) (α : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 (Y X), (srTypeICoeff X p k : ℂ) *
    ∑ u' ∈ Ioc (X / 4 / k) (X / 2 / k), e ((k : ℝ) * u' * α)

def srSides (X : ℕ) : Finset ℕ := (range (dyadicLevels (Y X))).image fun i => 2 ^ i
/-- A rectangle is indexed by its actual lower endpoints (long, short). -/
def srRects (X : ℕ) (p : SRParams) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b' =>
    ∃ k ∈ J_N b'.1, ∃ s' ∈ J_N b'.2, srStop X p s' ∧ k * s' ∈ srI X
def srRectCoeff (X : ℕ) (p : SRParams) (k s' : ℕ) : ℝ :=
  if srStop X p s' ∧ k * s' ∈ srI X then Real.log (x X) * srMu s' *
    (srPhi (srLeast X s') k - ∑ q ∈ srMarks X p k, srPhi (srLeast X s') (k / q)) else 0
def srRect (X : ℕ) (p : SRParams) (b' : ℕ × ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ J_N b'.1, ∑ s' ∈ J_N b'.2, (srRectCoeff X p k s' : ℂ) * e ((k : ℝ) * s' * α)
def srLengths (X : ℕ) (p : SRParams) (b' : ℕ × ℕ) : Prop :=
  2 ≤ b'.1 ∧ 1 ≤ b'.2 ∧ b'.1 * b'.2 ≤ Y X ∧
  srD X p / 2 < (b'.2 : ℝ) ∧ (b'.2 : ℝ) < x X ^ (p.t + srR p)

def srCmpMod (X : ℕ) : ℕ := 4 * Y X + 5
def srPhase (X h n : ℕ) : ℂ := e ((h : ℝ) * n / srCmpMod X)
def srCmpCoeff (X h : ℕ) : ℂ :=
  (∑ j ∈ range (Y X + 2), e (-(h : ℝ) * j / srCmpMod X)) / (srCmpMod X : ℂ)
def srCutOK (X N : ℕ) (cut : ℕ → ℕ → ℂ) : Prop :=
  (∀ k j : ℕ, 1 ≤ k → j < U_N N → ‖cut k j‖ ≤ 2 * modeWeight N j) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ s' ∈ J_N N,
    (if k * s' ∈ srI X then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), cut k j * e ((j : ℝ) * s' / U_N N)

/-- One outer comparison frequency. The stored `Piece` sums the inner product-interval modes.
Divide by its built-in positive weight exactly once. Mask unused coefficient indices. -/
def srPiece (X : ℕ) (p : SRParams) (b' : ℕ × ℕ) (h : ℕ) (cut : ℕ → ℕ → ℂ) : Piece where
  M := b'.1
  N := b'.2
  a j k := if k ∈ J_N b'.1 ∧ j < U_N b'.2 then
    (srPhase X h (srLeast X k) - ∑ q ∈ srMarks X p k, srPhase X h (srLeast X (k / q))) *
      cut k j / (modeWeight b'.2 j : ℂ) else 0
  b j s' := if s' ∈ J_N b'.2 ∧ srStop X p s' then
    ((Real.log (x X) * srMu s' : ℝ) : ℂ) * (starRingEnd ℂ) (srPhase X h (srLeast X s')) *
      e ((j : ℝ) * s' / U_N b'.2) else 0

def srRow (X : ℕ) (A : Finset ℕ) (b' : ℕ × ℕ) (k : ℕ) : ℝ :=
  weightedRow (Aℤ A) b'.1 b'.2 (α_k X k)
def srHeight (X : ℕ) (p : SRParams) (A : Finset ℕ) (N : ℕ) : ℝ := srV X p * N * m A ^ 2
def srGood (X : ℕ) (p : SRParams) (A : Finset ℕ) (b' : ℕ × ℕ) : Finset ℕ :=
  (srUsable X p A).filter fun k => srHeight X p A b'.2 ≤ srRow X A b' k
def srWidth (X : ℕ) (p : SRParams) (N : ℕ) : ℝ := srGamma X p / N
def srWitness (X : ℕ) (G : Finset ℕ) (d : ℕ) (w' : ℝ) : Finset ℕ :=
  G.filter fun k => torusDist ((d : ℝ) * α_k X k) ≤ w'

/-! ## A · Sieve mean -/

/-- A1, SieveRangeMean. Signs, size, support and the two possible composite lengths. -/
def sr_signs : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ n : ℕ,
    |srW X p n| ≤ 2 * Real.log (x X) ∧
    (n ∈ srI X → n.Prime → srW X p n = Real.log (x X)) ∧
    (¬ n.Prime → srW X p n ≤ 0) ∧
    (srW X p n ≠ 0 → srPhi (srZ X p) n = 1) ∧
    (n ∈ srI X → ¬ n.Prime → srPhi (srZ X p) n = 1 →
      n.primeFactorsList.length = 2 ∨ n.primeFactorsList.length = 3)

/-- A2, SieveRangeMean. Prime mass, two-mark bound, uniform last-prime slice and harmonic bands. -/
def sr_prime_inputs : Prop :=
  DirichletLZerosOnLine → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    (31 / 32 : ℝ) * (x X / 4) ≤ Real.log (x X) * (srPrimeSlice X 1).card ∧
    Real.log (x X) * (((X / 2).sqrt.primeCounting : ℝ) ^ 2) ≤ (x X / 4) / 32 ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x X ^ (2 / 3 : ℝ) →
      Real.log (x X) * (srPrimeSlice X k).card ≤ (7 / 2 : ℝ) * (x X / (4 * k))) ∧
    srHarm X (1 / 3) ≤ 3 / 10 ∧ srHarm X (3 / 8) ≤ 5 / 12

/-- A3, SieveRangeMean. Weighted negative mass at each composite length, including repetitions. -/
def sr_composite_cost : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    srLoss X p 2 ≤ (x X / 4) / 32 ∧ srLoss X p 3 ≤ (7 / 8 : ℝ) * (x X / 4)

/-- A4, SieveRangeMean. Positive mean in the fixed physical interval. -/
def sr_mean : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    x X / 64 ≤ srMass X p

/-! ## B · Classes and mixed coefficient -/

/-- B1, SieveRangeGap. Unweighted nonprincipal prime prefixes, with their own endpoint scale. -/
def sr_prime_character : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ∀ (d : ℕ) [NeZero d], d ≤ X → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
    ∀ y : ℕ, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3

/-- B2, SieveRangeGap. Uniform class estimate (B4), including nonunits. -/
def sr_classes : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ d b' : ℕ, 1 ≤ d → d ≤ srR₀ X p →
    ‖classSum (srWC X p) (X / 4) (X / 2) d b' - (srMass X p : ℂ) * dens d b'‖ ≤
      x X ^ (1 - p.t / 2 + srEps p)

/-- B3, SieveRangeGap. Exact divisor-weight identity for the local factor of the mixed model. -/
def sr_model_density : Prop :=
  ∀ R n : ℕ, 1 ≤ R → 1 ≤ n →
    (∑ d ∈ (Icc 1 R).filter (fun d => n.Coprime d), modelWeight R d / (d.totient : ℝ)) =
      singularTrunc R n

/-- B4, SieveRangeGap. Approximation (B5) on the entire dyadic interval. -/
def sr_model_coefficient : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n ∈ Icc X (Y X),
      |(addCount (srWC X p) (model (srR₀ X p)) (Y X) n).re -
        srMass X p * singularTrunc (srR₀ X p) n| ≤ x X ^ (1 - p.t / 2 + srNu p + 2 * srEps p)

/-- B5, SieveRangeGap. Negative mixed coefficient (B6) at every sum failure. -/
def sr_failure_gap : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n ∈ sumFailures X, (addCount (srWC X p) (srf₀ X p) (Y X) n).re ≤ -(x X / 128)

/-! ## C · Grid levels -/

/-- C1, SieveRangeLevels. Arbitrarily small fixed divisor loss, uniform through 4X. -/
def sr_divisor_budget : Prop :=
  ∀ δ' : ℝ, 0 < δ' → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X → (n.divisors.card : ℝ) ≤ x X ^ δ'

/-- C2, SieveRangeLevels. All-residue second moment at one common offset (LS). -/
def sr_offset_l2 : Prop :=
  ∀ (X Q' : ℕ) (A : Finset ℕ) (β : ℝ), 1 ≤ Q' → A ⊆ Icc X (Y X) →
    (∑ q ∈ J_N Q', ∑ b' ∈ range q, ‖srAhat A ((b' : ℝ) / q + β)‖ ^ 2) ≤
      2 * (Q' : ℝ) ^ 2 * m A + 2 * Q' * m A ^ 2 * (srMaxDiv X : ℝ)

/-- C3, SieveRangeLevels. Full-spectrum cardinality by exact Parseval. -/
def sr_spectrum_size : Prop :=
  ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A.Nonempty → A ⊆ Icc X (Y X) →
    ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A)

/-- C4, SieveRangeLevels. Normalized grid count (A3) for each pair of dyadic levels. -/
def sr_level_count : Prop :=
  ∀ δ' : ℝ, 0 < δ' → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) → ∀ i j : ℕ,
    ((srLevel X A i j).card : ℝ) / P X ≤
      x X ^ δ' / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * (1 + (2 : ℝ) ^ i / m A)

/-- C5, SieveRangeLevels. Grid energy (A4) above any real lower cutoff. -/
def sr_level_energy : Prop :=
  ∀ δ' : ℝ, 0 < δ' → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) → ∀ b' : ℝ, 1 ≤ b' →
    srAvg X (srUpper X A b') (fun k => (x X / B_k X k) ^ 2) ≤
      x X ^ (1 + δ') / srEta X ^ 2 * (1 / b' + 1 / m A)

/-- C6, SieveRangeLevels. Second rational approximation at the actual level, up to 2√X. -/
def sr_second_arc : Prop :=
  ∀ (X : ℕ) (α : ℝ) (d : ArcData), 16 ≤ X → Arc (Q X) α d →
    1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) ∧
    ∃ d' : ArcData, Arc (srOrder X (B X d)) α d' ∧ B X d / 4 ≤ (d'.q : ℝ) ∧
      (d'.q : ℝ) ≤ 9 * x X / B X d ∧ |d'.β| ≤ 1 / (d'.q : ℝ) ^ 2

/-! ## D · Usable shell -/

/-- D1, SieveRangeShell. Full-grid square norms of the two different convolution factors. -/
def sr_global_norms : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (srF₀ X p) ≤ 4 * x X * L X ^ 2 ∧
    gridMean (P X) (grid (P X)) (srWhat X p) ≤ 4 * x X * L X ^ 2

/-- D2, SieveRangeShell. Two-input finite Fourier inversion with the positive-frequency convention. -/
def sr_mixed_inversion : Prop :=
  ∀ (f' g' : ℕ → ℂ) (N M n : ℕ), 2 * N < M → n < M →
    (∑ k ∈ grid M, expSum f' N (gridPoint M k) * expSum g' N (gridPoint M k) *
      e (-(n : ℝ) * gridPoint M k)) = (M : ℂ) * addCount f' g' N n

/-- D3, SieveRangeShell. Centered prime bound where the rational main term is present in the model. -/
def sr_low_arc : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ srR₀ X p →
    ‖srF₀ X p α‖ ≤ x X ^ srEps p * Real.sqrt (x X * B X d)

/-- D4, SieveRangeShell. A single level-dependent error bound works for every admissible step. -/
def sr_step_envelope : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k ∈ grid (P X), srBmin X p ≤ B_k X k → ∀ d : ℕ, 1 ≤ d → d ≤ X →
    ‖srF₀ X p (α_k X k) - stepError X d (α_k X k)‖ ≤ srEnvelope X p k

/-- D5, SieveRangeShell. Weighted spectral test (B11) for the mixed coefficient. -/
def sr_mixed_test : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A → x X * m A / 128 ≤
      srAvg X (grid (P X)) (fun k => srMixed X p k * ‖gridFourier (Aℤ A) (P X) k‖)

/-- D6, SieveRangeShell. Mixed mass and simultaneous step comparison on the usable set (B12). -/
def sr_usable_shell : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A →
    x X / 256 ≤ srAvg X (srUsable X p A) (srMixed X p) ∧
    ∀ k ∈ srUsable X p A, ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖srF₀ X p (α_k X k)‖ ≤ 2 * ‖stepError X d (α_k X k)‖

/-! ## E · Exact stopped sieve and Type I -/

/-- E1, SieveRangePieces. Squarefree-divisor first-crossing identity (B8), including nonsquarefree inputs. -/
def sr_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : SRParams), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (srZ X p) n = srSmallSum X p n + srStoppedSum X p n

/-- E2, SieveRangePieces. Grouped Type I support and coefficient bound. -/
def sr_typeI_coeff : Prop :=
  ∀ (X : ℕ) (p : SRParams), 3 ≤ X → ∀ k : ℕ, 1 ≤ k →
    |srTypeICoeff X p k| ≤ Real.log (x X) * (1 + (k.divisors.card : ℝ)) ∧
    (srTypeICoeff X p k ≠ 0 → (k : ℝ) ≤ x X ^ (1 / 2 + srR p))

/-- E3, SieveRangePieces. Exact signed identity for the two small-divisor and two stopped terms. -/
def sr_decomposition : Prop :=
  ∀ (X : ℕ) (p : SRParams), 3 ≤ X → ∀ α : ℝ,
    srWhat X p α = srTypeI X p α + ∑ b' ∈ srRects X p, srRect X p b' α

/-- E4, SieveRangePieces. Rectangle count and actual half-open dyadic lengths (B10). -/
def sr_rect_sizes : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    (srRects X p).card ≤ dyadicLevels (Y X) ^ 2 ∧ ∀ b' ∈ srRects X p, srLengths X p b'

/-- E5, SieveRangePieces. Exact cyclic least-prime comparison with its mode-weight sum. -/
def sr_compare_modes : Prop :=
  ∀ X : ℕ, 3 ≤ X →
    (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ 6 * (1 + Real.log (srCmpMod X)) ∧
    ∀ u' v' : ℕ, u' ≤ Y X + 1 → v' ≤ Y X + 1 →
      (if v' ≤ u' then (1 : ℂ) else 0) =
        ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * srPhase X h u' * (starRingEnd ℂ) (srPhase X h v')

/-- E6, SieveRangePieces. Product-interval modes for both integer endpoints. -/
def sr_product_modes : Prop := ∀ X N : ℕ, 1 ≤ N → ∃ cut : ℕ → ℕ → ℂ, srCutOK X N cut

/-- E7, SieveRangePieces. Exact (B10) double expansion, uniform coefficient and both mode-sum bounds. -/
def sr_rect_modes : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ b' ∈ srRects X p,
    ∀ cut : ℕ → ℕ → ℂ, srCutOK X b'.2 cut →
    (∀ α : ℝ, srRect X p b' α =
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (srPiece X p b' h cut).val α) ∧
    (∀ h ∈ range (srCmpMod X), ∀ j k : ℕ,
      ‖(srPiece X p b' h cut).a j k‖ ≤ x X ^ srEps p ∧
      ‖(srPiece X p b' h cut).b j k‖ ≤ x X ^ srEps p) ∧
    (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ x X ^ srEps p ∧
    (∑ j ∈ range (U_N b'.2), modeWeight b'.2 j) ≤ x X ^ srEps p

/-- E8, SieveRangePieces. Type I estimate (B9) at the actual chosen level. -/
def sr_typeI_level : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k ∈ grid (P X), srBmin X p ≤ B_k X k →
      ‖srTypeI X p (α_k X k)‖ ≤ x X ^ srEps p * (x X ^ (1 / 2 + srR p) + x X / B_k X k)

/-- E9, SieveRangePieces. Type I square mass (B13) on the upper spectrum. -/
def sr_typeI_mass : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p)) (srTypeI X p) ≤
      x X ^ (1 + 4 * srEps p) * (x X ^ (2 * srR p) / m A + 1 / srBmin X p + 1 / m A)

/-! ## F · Rows, weighted witnesses and closing -/

/-- F1, SieveRangeClosing. Square mass of a full rectangle below its row threshold. -/
def sr_bad_rectangle : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A → ∀ b' ∈ srRects X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
    (∀ k ∈ E, srRow X A b' k ≤ srHeight X p A b'.2) →
    gridMean (P X) E (srRect X p b') ≤ x X ^ (1 + 9 * srEps p) * srV X p

/-- F2, SieveRangeClosing. One rectangle has usable good rows with prime-side mass (B14). -/
def sr_good_mass : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A → ∃ b' ∈ srRects X p,
    x X / L X ^ 5 ≤ gridMean (P X) (srGood X p A b') (srF₀ X p)

/-- F3, SieveRangeClosing. Total triples, actual quotient support and fine triples on each good row. -/
def sr_fine_rows : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A → ∀ b' ∈ srRects X p,
    ((tripleSet (Aℤ A) b'.2).card : ℝ) ≤ srDiv X p * m A ^ 2 ∧
    (∀ τ ∈ tripleSet (Aℤ A) b'.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs * b'.2 ≤ X) ∧
    ∀ k ∈ srGood X p A b', srV X p * m A ^ 2 / 2 ≤
      ((fineTriples (Aℤ A) b'.2 (α_k X k) (srWidth X p b'.2)).card : ℝ)

/-- F4, SieveRangeClosing. One actual signed triple witnesses a fraction of the prime-side mass. -/
def sr_witness_mass : Prop :=
  ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, srTargets X p A → ∀ b' ∈ srRects X p, ∀ G : Finset ℕ,
    G ⊆ srGood X p A b' → 0 < gridMean (P X) G (srF₀ X p) →
    ∃ τ ∈ tripleSet (Aℤ A) b'.2,
      let d := (tripleQuot τ).natAbs
      1 ≤ d ∧ d * b'.2 ≤ X ∧
      srV X p / (2 * srDiv X p) * gridMean (P X) G (srF₀ X p) ≤
        gridMean (P X) (srWitness X G d (srWidth X p b'.2)) (srF₀ X p)

/-- F5, SieveRangeClosing. Step-window mass upper bound with the finite-length endpoint term. -/
def sr_window_mass : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X d : ℕ, 3 ≤ X → 1 ≤ d → d ≤ X →
    ∀ (w' : ℝ) (G : Finset ℕ) (Z : ℝ → ℂ), 0 ≤ w' → w' ≤ 1 / 2 → G ⊆ grid (P X) →
    (∀ k ∈ G, ‖Z (α_k X k)‖ ≤ 2 * ‖stepError X d (α_k X k)‖) →
    gridMean (P X) (srWitness X G d w') Z ≤ C * x X * L X ^ 4 * max w' ((d : ℝ) / x X)

/-- F6, SieveRangeClosing. Incompatibility of the two mass bounds at a fixed pair of exponents. -/
def sr_no_subset : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, ¬ srTargets X p A

/-- F7, SieveRangeClosing. The first target for every real exponent strictly above one quarter. -/
def sr_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, 1 / 4 < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

end
end Goldbach

/-!
## Dependency map (arrows point from inputs to consumers)

* A1 and A2 → A3 → A4 (also A1 and A2). A uses the principal GRH prefix.
* B1 and A1 → B2. B2 and B3 → B4. A1, A4 and B4 → B5.
* C1 and C2 → C4. C4 and the primary arc range in C6 → C5.
  C3 and C6 use the underlying Fourier and Dirichlet tools.
* A1 → D1. B5 and D2 → D5. C1 and C6 → D4. C3, C5 and D1, D3–D5 → D6.
* E1 → E3. E4–E6 and C1 → E7. C1, C6 and E2 → E8. C3, C5 and E8 → E9.
* E4–E7 and WeightedRow → F1. D1, D6, E3, E4, E9 and F1 → F2.
  C1, E4 and WeightedRow → F3 → F4. The existing step-window theorem → F5.
  D6, E4, F2, F4 and F5 → F6. F6 and the existing open third range → F7.
-/
