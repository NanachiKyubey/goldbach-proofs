import Goldbach.LinnikDefs

/-!
# Five powers of two under Dirichlet GRH alone

Frozen statements for six independent proof modules. The K = 4 objects of `Goldbach.LinnikDefs`
are reused verbatim: the cutoff `ell`, the exponent tuples, the circle, the region `region lam`,
the bad set, `F`, `f`, `g`, the pair energy `pairEnergy`, the singular series, `sigma`, `C₂`,
`orbitProb`, `meanSeries` and the counts `mangoldtCount`, `primeCount`, `pieceCount`.

What changes for K = 5:

* the weight: `T = R₅ - (43/400) ℓ² R₃`, symbol `z⁵ - c z³ = z² · cubic z`;
* its maximum on `region lam`, frozen as the rational upper bound `height5 = 7/50`
  (the exact maximum `x₊³ - c x₊ = 0.1361758285…` is irrational);
* the sieve input: `JTPairBound` (C₁ = 6.7814, assumed) is replaced by `PairBound selbergC₁`
  with `selbergC₁ = 8`, *derived* from `DirichletLZerosOnLine` by a Selberg Λ² sieve on the
  shifted prime `k + h` with one prime in progressions (modules 5S and 5M);
* the pair constant `pairConstant5` with `C_s = selbergC₁ / 2 = 4`;
* the signed singular series for k = 5 and k = 3 with a new mod-105 certificate;
* the margin `margin5 > 1/2` and the final target with five powers.

The only hypothesis of the final target `lk5_target` is `DirichletLZerosOnLine`.
-/
namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

open Linnik

/-- The Johnston–Trudgian shape with an arbitrary constant `C` in place of `C₁`.
`JTPairBound` is `PairBound C₁` by definition (checked below by `rfl`). One threshold per `ε`
for every positive even `h < N`; `jtPairs N h` counts the smaller prime `p ≤ N - h` of a pair
`p, p + h`. -/
def PairBound (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℕ, 0 < h → h < N → Even h →
    (jtPairs N h : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor h

/-- Definitional sanity check of the shape: the K = 4 hypothesis is the case `C = C₁`. -/
example : JTPairBound = PairBound C₁ := rfl

namespace Linnik5

/-! ### Sieve objects (modules 5S and 5M) -/

/-- Selberg's constant for prime pairs at level of distribution 1/2, JT normalization. -/
def selbergC₁ : ℝ := 8
/-- The uniform pair constant `C_s = C₁ / 2` of the project's normalization (here 4). -/
def selbergCs : ℝ := selbergC₁ / 2

/-- Sifting moduli for the shift `h`: odd squarefree `d ≤ z` coprime to `h`. -/
def sieveSupport (h z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun d => eligible d ∧ Nat.Coprime d h)
/-- `H_h(z) = Σ_{d ≤ z, (d,2h)=1} μ²(d) ∏_{p∣d} 1/(p-2)`, Selberg's `G` for `{p + h}`. -/
def sieveMass (h z : ℕ) : ℝ := ∑ d ∈ sieveSupport h z, hWeight d
/-- The main quadratic form `Σ_{d₁,d₂} ξ_{d₁} ξ_{d₂} / φ([d₁,d₂])` of Λ² weights on the support.
For the classes `-h mod [d₁,d₂]` the density of primes is `1/φ([d₁,d₂])`. -/
def selbergForm (h z : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z,
    ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)
/-- `Σ_{1 ≤ k ≤ N-h, k+h prime, k+h > z} Λ(k)`: the von Mangoldt weight sits on the smaller
element; the larger one is sifted by the primes up to `z`. -/
def siftedPairs (N h z : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (N - h)).filter (fun k => (k + h).Prime ∧ z < k + h),
    ArithmeticFunction.vonMangoldt k

/-! ### The five-power weight (modules 5Q, 5T and 5H) -/

/-- The coefficient `c` of the subtracted count `ℓ² R₃`. -/
def coeff3 : ℝ := 43 / 400
/-- The weight symbol divided by `z²`: `ψ(z) = z⁵ - c z³ = z² · cubic z`. -/
def cubic (z : ℂ) : ℂ := z^3 - (coeff3 : ℂ) * z
/-- Rational upper bound for `max_{region lam} ‖cubic z‖ = x₊(x₊² - c) = 0.13617582854…`. -/
def height5 : ℝ := 7 / 50
/-- `T = v 5 - c ℓ² v 3`, applied to the ordered counts `v k`. -/
def signed5 (l : ℕ) (v : ℕ → ℝ) : ℝ := v 5 - coeff3 * (l : ℝ)^2 * v 3
def scale5 (N : ℕ) : ℝ := N * (ell N : ℝ)^5

/-- The pair constant with `C_s = 4`, cutoff exponent `β = 1/3`. -/
def pairConstant5 : ℝ := (1-1/3 : ℝ)*Real.log 2 + (selbergCs-1)*2*C₂*sigma

def signedMean5 (N : ℕ) : ℝ := meanSeries N 5 - coeff3 * meanSeries N 3
/-- The retained signed local mass on the eight divisors of 105. -/
def joint5 (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors 105, hWeight d * (orbitProb 5 d n - coeff3 * orbitProb 3 d n)
/-- Exact minimum of `joint5` over all residues, attained at 21, 42, 63, 84. -/
def jointMin5 : ℝ := 19953401 / 15552000
/-- The positive k = 5 tail is dropped; the subtracted k = 3 tail costs `c (σ - 16/9)`. -/
def mainFloor5 : ℝ := jointMin5 - coeff3 * (sigma - 16/9)
def margin5 : ℝ := 2*C₂*mainFloor5 - height5*pairConstant5

/-- `∫ F² z² cubic(z) e(-Nα)`; `ℓ⁵` times it is the signed centered convolution. -/
def centeredIntegral5 (X : ℕ) : ℂ :=
  ∫ α, F X α ^ 2 * zMean (ell (Y X)) α ^ 2 * cubic (zMean (ell (Y X)) α) *
    e (-((Y X : ℕ) : ℝ)*α) ∂haar
def centered5 (X : ℕ) : ℝ := (centeredIntegral5 X).re

end Linnik5

open Linnik5

/-! 5M · dimension-one sieve mass: the Mertens-type lower bound and the coprime split -/

/-- `Σ_{d ≤ t} h(d) = log t / (2C₂) + O(1)`; only the lower half with relative loss is frozen. -/
def lk5_mass_lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    (1 - ε) * Real.log t ≤ 2 * C₂ * ∑ d ∈ Icc 1 t, hWeight d
/-- Splitting off the odd primes of `h`: `H_*(z) ≤ ∏_{p∣h, p>2} (p-1)/(p-2) · H_h(z)`. -/
def lk5_mass_split : Prop :=
  ∀ h z : ℕ, 0 < h → Even h →
    (∑ d ∈ Icc 1 z, hWeight d) ≤ shiftFactor h * sieveMass h z

/-! 5S · the GRH Selberg sieve for prime pairs -/

/-- Selberg's Λ² weights (no GRH): normalized, supported on the sifting moduli, bounded by one,
with quadratic form at most `1 / H_h(z)` (Selberg's optimal weights give equality). -/
def lk5_selberg_weights : Prop :=
  ∀ h z : ℕ, 0 < h → 1 ≤ z → ∃ ξ : ℕ → ℝ, ξ 1 = 1 ∧
    (∀ d, ξ d ≠ 0 → d ∈ sieveSupport h z) ∧ (∀ d, |ξ d| ≤ 1) ∧
    selbergForm h z ξ ≤ 1 / sieveMass h z
/-- The Λ² upper bound with one prime in progressions under GRH: every class `-h mod [d₁,d₂]`
is reduced, and each of the at most `z²` pairs costs `O(√N log² N)`. -/
def lk5_sieve_upper : Prop :=
  DirichletLZerosOnLine → ∃ K : ℝ, 0 < K ∧ ∀ (N h z : ℕ) (ξ : ℕ → ℝ),
    0 < h → h < N → 1 ≤ z → z^2 ≤ N → ξ 1 = 1 →
    (∀ d, ξ d ≠ 0 → d ∈ sieveSupport h z) → (∀ d, |ξ d| ≤ 1) →
    siftedPairs N h z ≤ ((N - h : ℕ) : ℝ) * selbergForm h z ξ +
      K * (z : ℝ)^2 * Real.sqrt N * Real.log N ^ 2
/-- The uniform prime-pair bound with `C₁ = 8`, in exactly the shape of `JTPairBound`. -/
def lk5_selberg_pair_bound : Prop := DirichletLZerosOnLine → PairBound selbergC₁

/-! 5Q · the weight on the kernel region -/

def lk5_height : Prop := ∀ z ∈ region lam, ‖cubic z‖ ≤ height5

/-! 5P · prime-pair correlations at `C_s = 4` -/

def lk5_weighted_overlap : Prop :=
  PairBound selbergC₁ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h < N → Even h →
      (subCount vM vM N h).re ≤ (selbergCs+ε)*N*series h + 4*Real.sqrt N*Real.log N^2
def lk5_pair_energy : Prop :=
  DirichletLZerosOnLine → PairBound selbergC₁ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    pairEnergy X ≤ (pairConstant5+ε)*Y X

/-! 5T · signed singular series for k = 5 and k = 3 -/

def lk5_mod105 : Prop := (∀ n : ℕ, jointMin5 ≤ joint5 n) ∧ joint5 21 = jointMin5
def lk5_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → mainFloor5-ε ≤ signedMean5 N

/-! 5H · signed expansion, removal of prime powers, and the two public targets -/

def lk5_expansion : Prop :=
  ∀ X : ℕ, 0 < ell (Y X) →
    let N := Y X
    let l := ell N
    let T := signed5 l (mangoldtCount N)
    T ≤ mangoldtCount N 5 ∧ T = signed5 l (pieceCount (g X) (g X) N) +
      2*signed5 l (pieceCount (f X) (g X) N) + (l : ℝ)^5*centered5 X ∧
      (signed5 l (pieceCount (f X) (f X) N) : ℂ) = (l : ℂ)^5*centeredIntegral5 X
def lk5_model_main : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed5 (ell N) (pieceCount (g X) (g X) N) - scale5 N * (2*C₂*signedMean5 N)| ≤
      ε*scale5 N
def lk5_mixed : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signed5 (ell N) (pieceCount (f X) (g X) N)| ≤ ε*scale5 N
def lk5_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |centered5 X| ≤ height5 * pairEnergy X + ε*Y X
def lk5_prime_powers : Prop :=
  ∀ N : ℕ, 1 ≤ N → 0 ≤ mangoldtCount N 5 - primeCount N 5 ∧
    mangoldtCount N 5 - primeCount N 5 ≤ (ell N : ℝ)^5 * 4 * Real.sqrt N * Real.log N ^ 2
def lk5_margin : Prop := 1/2 < margin5
/-- Eventual coefficient with an arbitrary loss, and the explicit lower bound `N ℓ⁵ / 2`. -/
def lk5_quantitative : Prop :=
  DirichletLZerosOnLine →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin5-ε)*scale5 N ≤ primeCount N 5) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (1/2 : ℝ)*scale5 N ≤ primeCount N 5
/-- Statement reserved for the future theorem `Goldbach.linnik_five_powers`. -/
def lk5_target : Prop :=
  DirichletLZerosOnLine → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ, p.Prime ∧ q.Prime ∧
      1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ + 2^ν₅ = N

/-!
## Allowed hypotheses per module (acyclic)

Each module proves its `lk5_*` statements as theorems `lk5_*_of`, taking the listed statements
as explicit arguments. A K = 4 statement listed below may instead be discharged inside the module
from its proved theorem (`lk_cutoff_of`, `lk_twin_of`, `lk_order_sum_of`, `lk_arithmetic_of`,
`lk_outside_mass_of …`, …) by importing the proved K = 4 file. No module may assume
`JTPairBound`, and no module may take an `lk5_*` statement of a module later in this order:

    5M, 5Q, 5T  (leaves)   5S ← 5M   5P (uses `PairBound selbergC₁` only as a premise)
    5H ← 5S, 5P, 5Q, 5T

* 5M `Linnik5SieveMass`: `lk_twin`, `lk_arithmetic`.
  `lk5_mass_lower`, `lk5_mass_split`.
* 5S `Linnik5Selberg`: `lk5_mass_lower`, `lk5_mass_split`, `lk_twin`, `lk_arithmetic`;
  inside the module `lk5_selberg_pair_bound` may use `lk5_selberg_weights` and
  `lk5_sieve_upper`. The GRH input is `GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound`.
* 5Q `Linnik5Height`: none (Mathlib; A's `Linnik.RegionA.region_lam_curve`, `region_norm_le`).
  `lk5_height`.
* 5P `Linnik5Pairs`: `lk_cutoff`, `lk_order_sum`, `lk_arithmetic` (the proved
  `lk_centering_of`, `lk_diagonal_of`, `lk_order_average_of`, `lk_pair_identity_of` are reused
  unchanged). Inside the module `lk5_pair_energy` may use `lk5_weighted_overlap`.
* 5T `Linnik5Series`: `lk_cutoff`, `lk_arithmetic`, `lk_order_sum` (the proved `lk_orbit_of`,
  `lk_series_tail_of` and the order mass `16/9` of `lk_mod105_of` are reused unchanged).
  Inside the module `lk5_signed_series` may use `lk5_mod105`.
* 5H `Linnik5Assembly`: `lk5_height`, `lk5_pair_energy`, `lk5_selberg_pair_bound`,
  `lk5_signed_series`, `lk_cutoff`, `lk_outside_mass`, `lk_twin`, `lk_order_sum`,
  `lk_arithmetic`. Inside the module `lk5_quantitative` may use `lk5_expansion`,
  `lk5_model_main`, `lk5_mixed`, `lk5_centered_cost`, `lk5_prime_powers`, `lk5_margin`, and
  `lk5_target` may use `lk5_quantitative`.

## Reused unchanged from the proved K = 4 modules

A `lk_region`, `lk_quadratic_max` (not needed); B `lk_cutoff`, `lk_entropy`,
`lk_block_deviation`, `lk_bad_measure`; C `lk_product_window`, `lk_window_lift`,
`lk_row_majorant`; D `lk_shell`, `lk_boxes`, `lk_step_variance`, `lk_schur`,
`lk_integrated_row`, `lk_outside_mass`; E `lk_centering`, `lk_diagonal`, `lk_order_average`,
`lk_pair_identity` (not `lk_jt_overlap`, `lk_weighted_overlap`, `lk_pair_energy`, which carry
`JTPairBound` or `C₁`); F all five; G `lk_orbit`, `lk_series_tail`, `lk_mod105` (its order mass).

The future theorems `linnik_five_powers_weighted` and `linnik_five_powers` have types
`lk5_quantitative` and `lk5_target` respectively.
-/
end
end Goldbach
