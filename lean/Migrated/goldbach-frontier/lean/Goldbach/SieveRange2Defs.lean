import Goldbach.SieveRange

/-!
# The one-step Buchstab range on the Goldbach grid

The definitions `sr2_*` are the stage-2 proof obligations. The six modules and their
inputs are listed at the end. All grid means, including restricted ones, use `P X`.
Defines the rational certificate and exponent estimates for the Buchstab range.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

noncomputable section

/-- The upper end of the rational sign bracket for (B3). -/
def sr2T₀ : ℝ := 1841084030870174 / 10000000000000000

structure SRParams2 where
  t : ℝ
  a : ℝ
  threshold_lt : sr2T₀ < t
  t_lt_a : t < a
  a_le_third : a ≤ 1 / 3

/-- Parameters for the existing centered prime sum and its grid estimates.
The physical sieve always uses the actual exponent `p.t`. -/
def SRParams2.primeSide (p : SRParams2) : SRParams where
  t := 4 / 15
  a := 4 / 15 + min (p.a - p.t) (1 / 15)
  quarter_lt := by norm_num
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.t_lt_a) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - p.t) (1 / 15 : ℝ)]

def sr2Range (t : ℝ) : Prop := sr2T₀ < t ∧ t ≤ 1 / 3
def sr2Eventually (F : ℕ → Prop) : Prop := ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → F X
def sr2Z (X : ℕ) (t : ℝ) : ℕ := ⌈x X ^ t⌉₊
def sr2Band (X : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc (sr2Z X t) (X / 2).sqrt).filter Nat.Prime
def sr2Marks (X : ℕ) (t : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => sr2Z X t ≤ q ∧ q ≤ (X / 2).sqrt
def sr2W (X : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if n ∈ srI X then Real.log (x X) *
    (srPhi (sr2Z X t) n - ∑ q ∈ sr2Marks X t n, srPhi (sr2Z X t) (n / q)) else 0
def sr2WC (X : ℕ) (t : ℝ) (n : ℕ) : ℂ := sr2W X t n
def sr2Mass (X : ℕ) (t : ℝ) : ℝ := ∑ n ∈ srI X, sr2W X t n
def sr2What (X : ℕ) (t : ℝ) : ℝ → ℂ := expSum (sr2WC X t) (Y X)
def sr2Targets (X : ℕ) (p : SRParams2) (A : Finset ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ p.a⌉₊
def sr2Mixed (X : ℕ) (p : SRParams2) (k : ℕ) : ℝ :=
  ‖srF₀ X p.primeSide (α_k X k)‖ * ‖sr2What X p.t (α_k X k)‖

/-! ## R · Rough product counts -/

/-- Dimensionless simplex density of the products of exactly `j` primes.
The factorial and the simplex Jacobian give this one-dimensional recursion. -/
def sr2Layer : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, u => if 1 ≤ u then 1 / u else 0
  | j + 2, u => if (j : ℝ) + 2 ≤ u then
      (∫ v in ((j : ℝ) + 1)..(u - 1), sr2Layer (j + 1) v) / u else 0

/-- This finite sum represents the Buchstab function on the entire interval [1,6]. -/
def sr2Omega (u : ℝ) : ℝ := ∑ j ∈ Icc 1 5, sr2Layer j u

def sr2Interval (y b c : ℝ) : Finset ℕ := Ioc ⌊b * y⌋₊ ⌊c * y⌋₊
def sr2RoughCount (X : ℕ) (t y b c : ℝ) : ℝ :=
  ∑ n ∈ sr2Interval y b c, srPhi (sr2Z X t) n
def sr2LengthCount (X : ℕ) (t y b c : ℝ) (j : ℕ) : ℝ :=
  ∑ n ∈ (sr2Interval y b c).filter (fun n => n.primeFactorsList.length = j),
    srPhi (sr2Z X t) n

/-- Uniform in the exponent of the interval scale, including the tuple junctions. -/
def sr2_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ t : ℝ, sr2Range t → ∀ b c s₀ : ℝ,
    0 < b → b < c → c ≤ 1 → t < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 5,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X t y b c j / ((c - b) * y) -
        sr2Layer j (s / t) / t| ≤ C / L X

/-- (B2) with a common error for all the slices, including every marked cofactor. -/
def sr2_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ t : ℝ, sr2Range t → ∀ b c s₀ : ℝ,
    0 < b → b < c → c ≤ 1 → t < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X t y b c / ((c - b) * y) -
        sr2Omega (s / t) / t| ≤ C / L X

/-! ## B · Buchstab equation and rational bounds -/

def sr2MarkIntegral (u : ℝ) : ℝ := ∫ w in (u / 2)..(u - 1), sr2Omega w / (u - w)
def sr2B (t : ℝ) : ℝ :=
  (sr2Omega (1 / t) - ∫ v in t..(1 / 2 : ℝ), sr2Omega ((1 - v) / t) / v) / t

/-- Initial values and both forms of the delay equation on the required domain. -/
def sr2_delay : Prop :=
  ContinuousOn sr2Omega (Set.Icc 1 6) ∧
  (∀ u ∈ Set.Icc (1 : ℝ) 2, sr2Omega u = 1 / u) ∧
  (∀ u ∈ Set.Icc (2 : ℝ) 6, u * sr2Omega u = 1 + ∫ w in (1 : ℝ)..(u - 1), sr2Omega w) ∧
  ∀ u ∈ Set.Ioo (2 : ℝ) 6, HasDerivAt (fun w => w * sr2Omega w) (sr2Omega (u - 1)) u

/-- Unit-interval bounds and outward rational enclosures at the critical endpoint. -/
def sr2_buchstab_bounds : Prop :=
  let u := 1 / sr2T₀
  (∀ w ∈ Set.Icc (2 : ℝ) 6, 1 / 2 ≤ sr2Omega w ∧ sr2Omega w ≤ 3 / 5) ∧
  56145873041977769 / (10 : ℝ)^17 ≤ sr2Omega u ∧
  sr2Omega u ≤ 56145873041977770 / (10 : ℝ)^17 ∧
  56145873041977742 / (10 : ℝ)^17 ≤ sr2MarkIntegral u ∧
  sr2MarkIntegral u ≤ 56145873041977743 / (10 : ℝ)^17

/-- A sign margin for the numerator of (B3), also valid at the rational endpoint. -/
def sr2_positive : Prop :=
  ∀ t ∈ Set.Icc sr2T₀ (1 / 3 : ℝ), 1 / (10 : ℝ)^16 ≤ t * sr2B t

/-! ## M · Marked mean -/

def sr2_signs : Prop :=
  ∀ t : ℝ, sr2Range t → sr2Eventually fun X => ∀ n : ℕ,
    |sr2W X t n| ≤ (1 / t + 1) * Real.log (x X) ∧
    (n ∈ srI X → n.Prime → sr2W X t n = Real.log (x X)) ∧
    (¬ n.Prime → sr2W X t n ≤ 0) ∧
    (sr2W X t n ≠ 0 → srPhi (sr2Z X t) n = 1) ∧
    (n ∈ srI X → ¬ n.Prime → srPhi (sr2Z X t) n = 1 →
      2 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ ⌊1 / t⌋₊)

/-- Weighted prime harmonic measure with both physical endpoints of the mark band. -/
def sr2_prime_harmonic : Prop :=
  ∀ t : ℝ, sr2Range t → ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc t (1 / 2)) →
    Tendsto (fun X : ℕ => ∑ q ∈ sr2Band X t, g (Real.log q / Real.log (x X)) / q)
      atTop (𝓝 (∫ v in t..(1 / 2 : ℝ), g v / v))

def sr2_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ t : ℝ, sr2Range t →
    Tendsto (fun X : ℕ => sr2Mass X t / (x X / 4)) atTop (𝓝 (sr2B t))

def sr2_mean : Prop :=
  DirichletLZerosOnLine → ∀ t : ℝ, sr2Range t →
    sr2Eventually fun X => sr2B t * x X / 8 ≤ sr2Mass X t

/-! ## G · Residue classes, mixed gap and shell -/

def sr2_classes : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X => ∀ d b : ℕ,
    1 ≤ d → d ≤ srR₀ X p.primeSide →
    ‖classSum (sr2WC X p.t) (X / 4) (X / 2) d b - (sr2Mass X p.t : ℂ) * dens d b‖ ≤
      x X ^ (1 - p.t / 2 + srEps p.primeSide)

def sr2_model_coefficient : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
    let R := srR₀ X p.primeSide
    |(addCount (sr2WC X p.t) (model R) (Y X) n).re - sr2Mass X p.t * singularTrunc R n| ≤
      x X ^ (1 - p.t / 2 + srNu p.primeSide + 2 * srEps p.primeSide)

def sr2_failure_gap : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X => ∀ n ∈ sumFailures X,
    (addCount (sr2WC X p.t) (srf₀ X p.primeSide) (Y X) n).re ≤ -(sr2B p.t * x X / 16)

/-- The centered prime norm is already the first conclusion of stage-1 D1. -/
def sr2_weight_norm : Prop :=
  ∀ t : ℝ, sr2Range t → sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (sr2What X t) ≤ 16 * x X * L X ^ 2

def sr2_mixed_test : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X =>
    ∀ A : Finset ℕ, sr2Targets X p A → sr2B p.t * x X * m A / 16 ≤
      srAvg X (grid (P X)) (fun k => sr2Mixed X p k * ‖gridFourier (Aℤ A) (P X) k‖)

/-- On this existing usable set the stage-1 step envelope already compares every step. -/
def sr2_usable_mass : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X =>
    ∀ A : Finset ℕ, sr2Targets X p A →
      sr2B p.t * x X / 32 ≤ srAvg X (srUsable X p.primeSide A) (sr2Mixed X p)

/-! ## E · Stopped divisor pieces with the physical roughness cutoff -/

def sr2Smooth (X : ℕ) (t : ℝ) (d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q < sr2Z X t
def sr2Small (X : ℕ) (p : SRParams2) (d : ℕ) : ℝ :=
  if sr2Smooth X p.t d ∧ (d : ℝ) < srD X p.primeSide then srMu d else 0
def sr2Stop (X : ℕ) (p : SRParams2) (s : ℕ) : Prop :=
  sr2Smooth X p.t s ∧ srD X p.primeSide ≤ (s : ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def sr2TypeICoeff (X : ℕ) (p : SRParams2) (k : ℕ) : ℝ :=
  Real.log (x X) * (sr2Small X p k - ∑ q ∈ sr2Marks X p.t k, sr2Small X p (k / q))
def sr2TypeI (X : ℕ) (p : SRParams2) (α : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 (Y X), (sr2TypeICoeff X p k : ℂ) *
    ∑ v ∈ Ioc (X / 4 / k) (X / 2 / k), e ((k : ℝ) * v * α)
def sr2Rects (X : ℕ) (p : SRParams2) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ k ∈ J_N b.1, ∃ s ∈ J_N b.2, sr2Stop X p s ∧ k * s ∈ srI X
def sr2Rect (X : ℕ) (p : SRParams2) (b : ℕ × ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2, if sr2Stop X p s ∧ k * s ∈ srI X then
    ((Real.log (x X) * srMu s * (srPhi (srLeast X s) k -
      ∑ q ∈ sr2Marks X p.t k, srPhi (srLeast X s) (k / q)) : ℝ) : ℂ) *
      e ((k : ℝ) * s * α) else 0

def sr2_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : SRParams2), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X p.t) n = (∑ d ∈ n.divisors, sr2Small X p d) +
      ∑ s ∈ n.divisors.filter (sr2Stop X p), srMu s * srPhi (srLeast X s) (n / s)

def sr2_typeI_coeff : Prop :=
  ∀ (X : ℕ) (p : SRParams2), 3 ≤ X → ∀ k : ℕ, 1 ≤ k →
    |sr2TypeICoeff X p k| ≤ Real.log (x X) * (1 + (k.divisors.card : ℝ)) ∧
    (sr2TypeICoeff X p k ≠ 0 → (k : ℝ) ≤ x X ^ (1 / 2 + srR p.primeSide))

def sr2_decomposition : Prop :=
  ∀ (X : ℕ) (p : SRParams2), 3 ≤ X → ∀ α : ℝ,
    sr2What X p.t α = sr2TypeI X p α + ∑ b ∈ sr2Rects X p, sr2Rect X p b α

def sr2_rect_sizes : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X =>
    (sr2Rects X p).card ≤ dyadicLevels (Y X) ^ 2 ∧ ∀ b ∈ sr2Rects X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1 * b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2 : ℝ) ∧ (b.2 : ℝ) < x X ^ (p.t + srR p.primeSide)

/-- The same physical sides for every outer mode. The existing `Piece.val` sums the inner modes. -/
def sr2_rect_modes : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ b ∈ sr2Rects X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, sr2Rect X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E

def sr2_typeI_level : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖sr2TypeI X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (1 / 2 + srR p.primeSide) + x X / B_k X k)

def sr2_typeI_mass : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (sr2TypeI X p) ≤
      x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (2 * srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)

/-! ## F · Rows, common step and target -/

def sr2_bad_rectangle : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ A : Finset ℕ, sr2Targets X p A →
    ∀ b ∈ sr2Rects X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
    (∀ k ∈ E, srRow X A b k ≤ srHeight X p.primeSide A b.2) →
    gridMean (P X) E (sr2Rect X p b) ≤ x X ^ (1 + 9 * srEps p.primeSide) * srV X p.primeSide

def sr2_good_mass : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X =>
    ∀ A : Finset ℕ, sr2Targets X p A → ∃ b ∈ sr2Rects X p,
    x X / L X ^ 5 ≤ gridMean (P X) (srGood X p.primeSide A b) (srF₀ X p.primeSide)

def sr2_fine_rows : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ A : Finset ℕ, sr2Targets X p A →
    ∀ b ∈ sr2Rects X p,
    ((tripleSet (Aℤ A) b.2).card : ℝ) ≤ srDiv X p.primeSide * m A ^ 2 ∧
    (∀ τ ∈ tripleSet (Aℤ A) b.2, 1 ≤ (tripleQuot τ).natAbs ∧ (tripleQuot τ).natAbs * b.2 ≤ X) ∧
    ∀ k ∈ srGood X p.primeSide A b, srV X p.primeSide * m A ^ 2 / 2 ≤
      ((fineTriples (Aℤ A) b.2 (α_k X k) (srWidth X p.primeSide b.2)).card : ℝ)

def sr2_witness_mass : Prop :=
  ∀ p : SRParams2, sr2Eventually fun X => ∀ A : Finset ℕ, sr2Targets X p A →
    ∀ b ∈ sr2Rects X p, ∀ G : Finset ℕ, G ⊆ srGood X p.primeSide A b →
    0 < gridMean (P X) G (srF₀ X p.primeSide) →
    ∃ τ ∈ tripleSet (Aℤ A) b.2,
      let d := (tripleQuot τ).natAbs
      1 ≤ d ∧ d * b.2 ≤ X ∧
      srV X p.primeSide / (2 * srDiv X p.primeSide) * gridMean (P X) G (srF₀ X p.primeSide) ≤
        gridMean (P X) (srWitness X G d (srWidth X p.primeSide b.2)) (srF₀ X p.primeSide)

def sr2_no_subset : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams2, sr2Eventually fun X => ∀ A : Finset ℕ, ¬ sr2Targets X p A

/-- The future theorem `Goldbach.goldbach_exceptional_buchstab` has this type. -/
def sr2_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, sr2T₀ < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

end
end Goldbach

/-!
## Dependency map

Each module can take its incoming stage-2 propositions as arguments to its future proofs.
R, B and E have no incoming stage-2 edges. All previously proved inputs come from the import.

* R: principal GRH prefix → rough_layers → rough_count, using the defining sum of layers.
* B: finite layer recursion → delay → buchstab_bounds; both → positive.
* M: signs is elementary. The fixed prime reciprocal window → prime_harmonic.
  R.rough_count, B.delay and prime_harmonic → marked_mean; B.positive and marked_mean → mean.
* G: M.signs and sr_prime_character_of → classes; classes and sr_model_density_of →
  model_coefficient; M.signs, M.mean and model_coefficient → failure_gap. M.signs → weight_norm.
  failure_gap and sr_mixed_inversion_of → mixed_test. mixed_test, B.positive, weight_norm,
  the stage-1 centered norm, low arcs and level estimates → usable_mass.
* E: prefix_identity → decomposition. rect_sizes, sr_compare_modes_of, sr_product_modes_of and
  sr_divisor_budget_of → rect_modes. typeI_coeff, the divisor budget and sr_second_arc_of →
  typeI_level; sr_spectrum_size_of, sr_level_energy_of and typeI_level → typeI_mass.
* F: E.rect_sizes, E.rect_modes and weighted_schur → bad_rectangle. G.usable_mass, B.positive,
  G.weight_norm, the centered norm, E.decomposition, E.rect_sizes, E.typeI_mass and bad_rectangle
  → good_mass. E.rect_sizes, the divisor budget and weightedRow_bound → fine_rows → witness_mass.
  good_mass, witness_mass, E.rect_sizes, the old step envelope and sr_window_mass_of → no_subset.
  no_subset and goldbach_exceptional_quarter → sr2_target → goldbach_exceptional_buchstab.

In G and F use the first bound of `sr_global_norms_of sr_signs_of` at `p.primeSide`,
`sr_low_arc_of H p.primeSide` and `sr_step_envelope_of sr_divisor_budget_of sr_second_arc_of`
at that same parameter. The target cardinality and the physical sieve still use `p.a` and `p.t`.
-/
