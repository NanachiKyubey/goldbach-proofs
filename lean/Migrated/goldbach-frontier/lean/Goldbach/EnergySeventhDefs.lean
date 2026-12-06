import Goldbach.EnergyKTriples
import Goldbach.SieveRange4ClosingAuxJoin

/-!
# Definitions for the hereditary `k`-fold energy bound at exponent 1/7

The stage-4 closing (`SieveRange4Closing*`, `SieveRange4Gap*`, `SieveRange4Pieces`) excludes sets
`A` of Goldbach failures with `|A| = ⌈x^a⌉`, `a > 1/7`. Here the cardinality condition is replaced
by `x^a E_k(A) ≤ |A|^(2k)` (`ETargets`), where `E_k` is the `k`-fold additive energy
(`Goldbach.energy`). Every use of `m = |A|` as a lower bound in the stage-4 argument becomes a use
of the effective size `M_k = m^(2k) / E_k` (`effSize`), and every `η²` becomes `η^(2k)`.

The spectral threshold `srEta X = L^(-5)` and the sets `srSpec`, `srUpper`, `srUsable` are those
of stage 4: for fixed `k` the loss `η^(-2k) = L^(10k)` is still a power of the logarithm. Only the
rows change: `row7` is the `2k`-th moment row `EnergyK.weightedRowMap` of the tuple sums.

-/

namespace Goldbach

open Finset
open scoped Classical

namespace EnergySeventh

open EnergyK

noncomputable section

/-- The replacement of `sr4Targets`: nonempty sets of Goldbach failures with
`x^a E_k ≤ m^(2k)`. -/
def ETargets (X : ℕ) (p : SRParams4) (k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.Nonempty ∧ x X ^ p.a * (energy k A : ℝ) ≤ m A ^ (2 * k)

/-- The effective size `M_k(A) = |A|^(2k) / E_k(A)`. -/
def effSize (k : ℕ) (A : Finset ℕ) : ℝ := m A ^ (2 * k) / (energy k A : ℝ)

/-- The `2k`-th moment row of the rectangle `b` at the grid point `j`. -/
def row7 (X : ℕ) (A : Finset ℕ) (k : ℕ) (b : ℕ × ℕ) (j : ℕ) : ℝ :=
  weightedRowMap (tuples A k) tupleSum b.1 b.2 (α_k X j)

/-- The height of a good row. -/
def height7 (X : ℕ) (p : SRParams) (A : Finset ℕ) (k N : ℕ) : ℝ :=
  srV X p * N * m A ^ (2 * k)

/-- The usable grid points on which the row of `b` is at least its height. -/
def good7 (X : ℕ) (p : SRParams) (A : Finset ℕ) (k : ℕ) (b : ℕ × ℕ) : Finset ℕ :=
  (srUsable X p A).filter fun j => height7 X p A k b.2 ≤ row7 X A k b j

/-- Mixed mass on the usable spectrum, for energy targets (`sr4Usable`). -/
def Usable7 (W : SR4Weight) (c : ℝ) (k : ℕ) : Prop :=
  DirichletLZerosOnLine → ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ,
    ETargets X p k A → c * x X / 32 ≤ srAvg X (srUsable X p.primeSide A) (sr4Mixed W X p)

/-- Type I square mass on the upper spectrum with the effective size (`sr4TypeMass`). -/
def TypeMass7 (T : SR4Type) (k : ℕ) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (sr4Theta + 2 * srR p.primeSide) / effSize k A + 1 / srBmin X p.primeSide +
          1 / effSize k A)

/-- Square mass of a rectangle below its `2k`-th moment row height (`sr4Bad`). -/
def Bad7 (R : SR4Rectangle) (k : ℕ) : Prop :=
  ∀ p : SRParams4, sr2Eventually fun X => ∀ A : Finset ℕ, ETargets X p k A →
    ∀ b ∈ sr4Rects X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
    (∀ j ∈ E, row7 X A k b j ≤ height7 X p.primeSide A k b.2) →
    gridMean (P X) E (R X p b) ≤ x X ^ (1 + 9 * srEps p.primeSide) * srV X p.primeSide

/-! ## Basic facts -/

lemma energy_pos {k : ℕ} {A : Finset ℕ} (hA : A.Nonempty) : 0 < energy k A := by
  obtain ⟨n, hn⟩ := hA
  unfold energy
  refine card_pos.mpr ⟨(fun _ => n, fun _ => n), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
  · exact Fintype.mem_piFinset.mpr fun _ => hn
  · exact Fintype.mem_piFinset.mpr fun _ => hn

lemma m_pos {A : Finset ℕ} (hA : A.Nonempty) : 0 < m A := by
  unfold m
  exact_mod_cast card_pos.mpr hA

lemma energy_cast_pos {k : ℕ} {A : Finset ℕ} (hA : A.Nonempty) : (0 : ℝ) < (energy k A : ℝ) :=
  Nat.cast_pos.mpr (energy_pos hA)

lemma effSize_pos {k : ℕ} {A : Finset ℕ} (hA : A.Nonempty) : 0 < effSize k A :=
  div_pos (pow_pos (m_pos hA) _) (energy_cast_pos hA)

/-- Energy targets have effective size at least `x^a`. -/
lemma targets_effSize {X : ℕ} {p : SRParams4} {k : ℕ} {A : Finset ℕ} (hA : ETargets X p k A) :
    x X ^ p.a ≤ effSize k A := by
  unfold effSize
  rw [le_div_iff₀ (energy_cast_pos hA.2.1)]
  exact hA.2.2

lemma targets_subset {X : ℕ} {p : SRParams4} {k : ℕ} {A : Finset ℕ} (hA : ETargets X p k A) :
    A ⊆ Icc X (Y X) :=
  hA.1.trans (filter_subset _ _)

lemma support_of_subset {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X)) :
    ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X := by
  intro n hn
  have h := mem_Icc.mp (hA hn)
  unfold Y at h
  exact h

/-- The loss of the `2k`-th moment at the threshold `srEta X = L^(-5)`. -/
lemma eta_pow_inv (X k : ℕ) : 1 / srEta X ^ (2 * k) = L X ^ (10 * k) := by
  rw [srEta, div_pow, one_pow, ← pow_mul, one_div_one_div]
  congr 1
  ring

lemma div_eta_pow (X k : ℕ) (t : ℝ) : t / srEta X ^ (2 * k) = t * L X ^ (10 * k) := by
  rw [← eta_pow_inv, mul_one_div]

/-- At every real frequency the transform of the `k`-fold sums is the `k`-th power of the
transform of the set. -/
lemma ahat_pow (A : Finset ℕ) (k : ℕ) (θ : ℝ) :
    ∑ t ∈ tuples A k, e ((tupleSum t : ℝ) * θ) = srAhat A θ ^ k := by
  unfold srAhat tuples
  calc
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i, e ((t i : ℝ) * θ) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← e_sum]
      congr 1
      simp only [tupleSum]
      push_cast
      rw [Finset.sum_mul]
    _ = ∏ _i : Fin k, ∑ n ∈ A, e ((n : ℝ) * θ) :=
      Finset.sum_prod_piFinset A (fun _ n => e ((n : ℝ) * θ))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The `2k`-th power of the transform is the square of the transform of the tuple sums. -/
lemma norm_ahat_pow (A : Finset ℕ) (k : ℕ) (θ : ℝ) :
    ‖srAhat A θ‖ ^ (2 * k) = ‖∑ t ∈ tuples A k, e ((tupleSum t : ℝ) * θ)‖ ^ 2 := by
  rw [ahat_pow, norm_pow, ← pow_mul, mul_comm k 2]

/-- Divisor bound through `4kX` with an arbitrarily small fixed power, and `k ≤ X`. -/
theorem divisor_budget7 (δ' : ℝ) (hδ : 0 < δ') (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → k ≤ X ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 4 * (k * X) → (n.divisors.card : ℝ) ≤ x X ^ δ' := by
  obtain ⟨X₁, hX₁, hdiv⟩ := sr_divisor_budget_of (δ' / 2) (by positivity)
  refine ⟨max X₁ k, hX₁.trans (le_max_left _ _), fun X hX => ?_⟩
  have hX₁' : X₁ ≤ X := (le_max_left _ _).trans hX
  have hkX : k ≤ X := (le_max_right _ _).trans hX
  refine ⟨hkX, fun n hn hnk => ?_⟩
  have hkX' : X₁ ≤ k * X := hX₁'.trans (Nat.le_mul_of_pos_left X hk)
  refine (hdiv (k * X) hkX' n hn hnk).trans ?_
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 ≤ x X := zero_le_one.trans hx
  have hkx : x (k * X) ≤ x X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    unfold x
    have hle : k * X ≤ X ^ 2 := by nlinarith
    exact_mod_cast hle
  calc
    x (k * X) ^ (δ' / 2) ≤ (x X ^ (2 : ℝ)) ^ (δ' / 2) :=
      Real.rpow_le_rpow (by unfold x; positivity) hkx (by positivity)
    _ = x X ^ δ' := by
      rw [← Real.rpow_mul hx0]
      congr 1
      ring

end
end EnergySeventh
end Goldbach
