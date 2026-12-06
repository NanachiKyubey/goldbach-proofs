import Goldbach.DoubleSieve6Defs

/-! The target-set exponent and the roughness cutoff are independent of the
prime-side proxy used for the rows. All row inputs are at one fixed record. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

structure RangeParams where
  t : ℝ
  a : ℝ
  eighth_lt : 1 / 8 < t
  gap : t < a
  a_lt : a < 1 / 6
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ 1 / 60
  stop_slack : 4 * r ≤ a - t

def RangeParams.primeSide (p : RangeParams) : SRParams where
  t := 4 / 15
  a := 4 / 15 + 4 * p.r
  quarter_lt := by norm_num
  t_lt_a := by linarith [p.r_pos]
  a_le_third := by linarith [p.r_le]

theorem RangeParams.r_eq (p : RangeParams) : srR p.primeSide = p.r := by
  change ((4 / 15 + 4 * p.r) - 4 / 15) / 4 = p.r
  ring

theorem RangeParams.lambda_eq (p : RangeParams) : srLambda p.primeSide = p.r / 10 := by
  rw [srLambda, p.r_eq]

theorem RangeParams.eps_eq (p : RangeParams) : srEps p.primeSide = p.r / 1000 := by
  rw [srEps, p.lambda_eq]
  ring

theorem RangeParams.nu_eq (p : RangeParams) : srNu p.primeSide = 1 / 30 := by
  change (4 / 15 : ℝ) / 8 = _
  norm_num

theorem RangeParams.height_eq (p : RangeParams) (X : ℕ) :
    srBmin X p.primeSide = x X ^ (1 / 60 : ℝ) := by
  norm_num [srBmin, p.nu_eq]

theorem targets_grid_input {X : ℕ} {a : ℝ} {A : Finset ℕ} (hA : Targets X a A) :
    A ⊆ Icc X (Y X) ∧ x X ^ a ≤ m A := by
  refine ⟨hA.1.trans ((filter_subset _ _).trans (filter_subset _ _)), ?_⟩
  rw [m, hA.2]
  exact Nat.le_ceil _

abbrev TypeSum := ℕ → ℝ → ℂ
abbrev RectSum := ℕ → (ℕ × ℕ) → ℝ → ℂ
abbrev Boxes := ℕ → Finset (ℕ × ℕ)

def Thin (T : TypeSum) (p : RangeParams) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
    ∀ A : Finset ℕ, Targets X p.a A →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X) ≤ C * x X ^ (1 - δ)

def Decomp (W : DSWeight) (T E : TypeSum) (R : RectSum) (bs : Boxes) : Prop :=
  sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X α + (∑ b ∈ bs X, R X b α) + E X α

def BoxDim (bs : Boxes) (p : RangeParams) : Prop :=
  sr2Eventually fun X =>
    (bs X).card ≤ dyadicLevels (Y X) ^ 2 ∧
    ∀ b ∈ bs X, 2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1 * b.2 ≤ Y X ∧
      x X ^ p.r / 2 < (b.2 : ℝ) ∧ (b.2 : ℝ) ≤ x X ^ (p.a - srLambda p.primeSide) / 4

def Modes (R : RectSum) (bs : Boxes) (p : RangeParams) : Prop :=
  sr2Eventually fun X => ∀ b ∈ bs X,
    let E := x X ^ srEps p.primeSide
    ∃ (N : ℕ) (c : Fin N → ℂ) (T : Fin N → Piece),
      (∀ α : ℝ, R X b α = ∑ j, c j * (T j).val α) ∧
      (∀ j, (T j).M = b.1 ∧ (T j).N = b.2 ∧
        ∀ u v : ℕ, ‖(T j).a u v‖ ≤ E ∧ ‖(T j).b u v‖ ≤ E) ∧
      (∑ j, ‖c j‖) ≤ E ∧ ∑ j ∈ range (U_N b.2), modeWeight b.2 j ≤ E

def Admissible (W : DSWeight) (p : RangeParams) : Prop := dsNorm W ∧
  ∃ (T E : TypeSum) (R : RectSum) (bs : Boxes),
    Decomp W T E R bs ∧ Thin T p ∧ Thin E p ∧ BoxDim bs p ∧ Modes R bs p

def Mixed (F : TypeSum) (W : DSWeight) (X : ℕ) (A : Finset ℕ) : ℝ :=
  srAvg X (grid (P X)) fun k => dsMixed (F X) W X k * ‖gridFourier (Aℤ A) (P X) k‖

structure WholeOK (F : TypeSum) (St : DSStep) (p : RangeParams) : Prop where
  norm : ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X) ≤ C * x X * L X ^ 2
  low : sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p.a A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
      (F X) ≤ x X ^ (1 - (1 / 200 : ℝ))
  envelope : ∃ f : ℝ, srEps p.primeSide ≤ f ∧ f ≤ 2 * srEps p.primeSide ∧
    sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
      ∀ d : ℕ, 1 ≤ d → d ≤ X →
        ‖F X (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ f * (x X / B_k X k)
  window : dsWholeWindow St

end

end Goldbach.DS6
