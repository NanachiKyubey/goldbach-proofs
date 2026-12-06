import Goldbach.EnergySeventhLevels
import Goldbach.DoubleSieveClosingAuxUsable
import Goldbach.DoubleSieve4Defs

/-!
# Definitions for the energy bound at exponent 83/641 (double sieve 4)

The double-sieve closing (`DoubleSieve4Closing*`) excludes sets `A ⊆ dsTargetSet X` with
`|A| = ⌈x^a⌉` (`ds4Targets`). Here the cardinality condition is replaced by
`x^a E_k(A) ≤ |A|^(2k)` (`ED4Targets`), exactly as `EnergySeventh` did for stage 4: every use of
`m = |A|` as a lower bound becomes a use of the effective size `M_k = m^(2k)/E_k`
(`EnergySeventh.effSize`), every `η²` becomes `η^(2k)`, and the rows are the `2k`-th moment rows
`EnergySeventh.row7` of the tuple sums.

This is `EnergyDoubleSieveDefs` with `DS4Params`, `ds4Theta` (`83/641`) and the DS4 interface names
(module EN2). The parameter facts
of `DoubleSieveClosing` / `DsA1` that are typed with `DSParams` are re-proved here for `DS4Params`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace EnergyDS4

open EnergyK EnergySeventh

noncomputable section

/-! ## Parameter facts for `DS4Params` (twins of `DoubleSieveClosing.r_eq`, `four_mul_r_le_gap`, ...) -/

lemma r_eq (p : DS4Params) :
    srR p.primeSide = min (p.a - ds4Theta) (1 / 15) / 4 := by
  change (4 / 15 + min (1 / 4 + min (p.a - ds4Theta) (1 / 15) - 1 / 4) (1 / 15) -
    4 / 15) / 4 = _
  rw [add_sub_cancel_left, add_sub_cancel_left, min_eq_left (min_le_right _ _)]

lemma four_mul_r_le_gap (p : DS4Params) : 4 * srR p.primeSide ≤ p.a - ds4Theta := by
  rw [r_eq]
  linarith only [min_le_left (p.a - ds4Theta) (1 / 15 : ℝ)]

lemma r_le_cap (p : DS4Params) : srR p.primeSide ≤ 1 / 60 := by
  rw [r_eq]
  linarith only [min_le_right (p.a - ds4Theta) (1 / 15 : ℝ)]

lemma eps_le (p : DS4Params) : srEps p.primeSide ≤ 1 / 60000 := by
  have h := r_le_cap p
  unfold srEps srLambda
  linarith only [h]

lemma nu_eq (p : DS4Params) : srNu p.primeSide = 1 / 30 := by
  change (4 / 15 : ℝ) / 8 = _
  norm_num

lemma a_gt (p : DS4Params) : (83 / 641 : ℝ) < p.a := p.gap

/-- Energy targets in the lower quarter `(X, X + X/4]`. -/
def ED4Targets (X : ℕ) (p : DS4Params) (k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.Nonempty ∧ x X ^ p.a * (energy k A : ℝ) ≤ m A ^ (2 * k)

/-- Usable grid points on which the `2k`-th moment row of `b` is at least its height. -/
def ed4Good (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) (k : ℕ) (b : ℕ × ℕ) :
    Finset ℕ :=
  (dsUsable F X p₀ e A).filter fun j => height7 X p₀ A k b.2 ≤ row7 X A k b j

/-- Low-arc square mass of a whole factor against energy targets (`ds4WholeLow`). -/
def ed4Low (F : DS4Whole) (k : ℕ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ED4Targets X p k A →
    gridMean (P X) ((srSpec X A).filter fun j => ¬ srBmin X p.primeSide ≤ B_k X j) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

/-- Type I square mass on the upper spectrum with the effective size (`ds4TypeMass`). -/
def ed4TypeMass (T : DS4Type) (k : ℕ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (ds4Theta + 2 * srR p.primeSide) / effSize k A + 1 / srBmin X p.primeSide +
          1 / effSize k A)

/-- A branch is dead against energy targets (`ds4BranchDead`). -/
def ed4BranchDead (F : DS4Whole) (W : DSWeight) (c : ℝ) (k : ℕ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ED4Targets X p k A →
    srAvg X (grid (P X)) (fun j => dsMixed (F X p) W X j * ‖gridFourier (Aℤ A) (P X) j‖) <
      c * x X * m A

/-- The two-branch test against every set of exceptions in the lower quarter (`ds4Test`). -/
def ed4Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    A ⊆ dsTargetSet X → c * x X * m A ≤
      srAvg X (grid (P X)) (fun j => dsMixed (ds4PrimeWhole X p) (ds4W τm false) X j *
        ‖gridFourier (Aℤ A) (P X) j‖) +
      srAvg X (grid (P X)) (fun j => dsMixed (ds4RWhole τm X p) (ds4W τp true) X j *
        ‖gridFourier (Aℤ A) (P X) j‖)

/-! ## Basic facts -/

lemma targets_failures {X : ℕ} {p : DS4Params} {k : ℕ} {A : Finset ℕ} (hA : ED4Targets X p k A) :
    A ⊆ sumFailures X :=
  hA.1.trans (filter_subset _ _)

lemma targets_subset {X : ℕ} {p : DS4Params} {k : ℕ} {A : Finset ℕ} (hA : ED4Targets X p k A) :
    A ⊆ Icc X (Y X) :=
  (targets_failures hA).trans (filter_subset _ _)

lemma targets_support {X : ℕ} {p : DS4Params} {k : ℕ} {A : Finset ℕ} (hA : ED4Targets X p k A) :
    ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X :=
  support_of_failures (targets_failures hA)

/-- Energy targets have effective size at least `x^a`. -/
lemma targets_effSize {X : ℕ} {p : DS4Params} {k : ℕ} {A : Finset ℕ} (hA : ED4Targets X p k A) :
    x X ^ p.a ≤ effSize k A := by
  unfold effSize
  rw [le_div_iff₀ (energy_cast_pos hA.2.1)]
  exact hA.2.2

/-- The energy is monotone in the set. -/
lemma energy_mono (k : ℕ) {A B : Finset ℕ} (h : A ⊆ B) : energy k A ≤ energy k B := by
  unfold energy
  apply card_le_card
  intro q hq
  obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
  obtain ⟨ha, hb⟩ := mem_product.mp hq1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hq2⟩
  · exact Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp ha i)
  · exact Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp hb i)

/-- The energy of a singleton is one. -/
lemma energy_singleton (k n : ℕ) : energy k {n} = 1 := by
  unfold energy
  rw [card_eq_one]
  refine ⟨(fun _ => n, fun _ => n), ?_⟩
  ext q
  simp only [mem_filter, mem_product, Fintype.mem_piFinset, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact Prod.ext (funext h1) (funext h2)
  · rintro rfl
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩

end
end EnergyDS4
end Goldbach
