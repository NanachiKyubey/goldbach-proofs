import Goldbach.PowerSavingDefs

/-! Counts and interfaces for the rank-one argument on arbitrary dyadic targets. -/

namespace Goldbach

open Finset

/-- Weighted Goldbach count. -/
noncomputable def goldbachR (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n - 1), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)

/-- Ramanujan's sum by Hölder's formula `c_q(n) = ∑_{d ∣ gcd(q,n)} d μ(q/d)`. -/
def ramanujanInt (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

/-- Truncated singular series `∑_{q ≤ R} μ(q)² c_q(n) / φ(q)²`. -/
noncomputable def singularTrunc (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (ramanujanInt q n : ℝ) /
      ((Nat.totient q : ℝ)) ^ 2

/-- Ordered representations as a sum of two primes. -/
def primePairs (n : ℕ) : ℕ := ((Icc 1 n).filter fun p => p.Prime ∧ (n - p).Prime).card

def GTargets (X : ℕ) (A : Finset ℕ) (p : PSExponents) : Prop :=
  (∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) ∧ A.card = ⌈x X ^ a p⌉₊

namespace GeneralTargets

noncomputable section

/-- The exponent lost in the coefficient test and in the retained mass. -/
def coefficientSaving (p : PSExponents) : ℝ := ξ p / 4

def gapSize (X : ℕ) (p : PSExponents) : ℝ := x X ^ (1 - coefficientSaving p)

def CoeffGap (X : ℕ) (A : Finset ℕ) (level : ℝ) : Prop :=
  (∀ n ∈ A, level ≤ (addCount (f X) (f X) (Y X) n).re) ∨
  (∀ n ∈ A, (addCount (f X) (f X) (Y X) n).re ≤ -level)

def goodCount (X : ℕ) (p : PSExponents) : ℝ :=
  (P X : ℝ) * x X ^ (-1 / 2 - 3 * ξ p - coefficientSaving p) / 16

def ShellBounds (X : ℕ) (A : Finset ℕ) (p : PSExponents) : Prop :=
  ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) ∧
  ∀ k ∈ ℋ X A p, ‖Sg X (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

def ShellMass : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, GTargets X A p → CoeffGap X A (gapSize X p) →
      ShellBounds X A p ∧ gapSize X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X)

def BoxRectangles : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), x X ^ a p ≤ m A →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

def BoxPackage : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, x X ^ a p ≤ m A → ShellBounds X A p →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X A (T i) p) ∧
        gridMean (P X) (ℋ X A p) (residual X T) ≤ gapSize X p / 256

def GoodPiece : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), GTargets X A p → ShellBounds X A p → E ⊆ ℋ X A p →
      gapSize X p / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X A T p ∧ goodCount X p ≤ ((𝒢_T X A T E p).card : ℝ)

def HighShell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, x X ^ a p ≤ m A → ShellBounds X A p →
      gapSize X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X) →
      gapSize X p / 8 ≤ gridMean (P X) (highShell X A p) (F X) ∧
      ∀ k ∈ highShell X A p, ∀ d : ℕ, 1 ≤ d → d ≤ X → V X p ≤ ‖stepError X d (α_k X k)‖

lemma target_card_lower {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    x X ^ a p ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

lemma gapSize_pos {X : ℕ} (hx : 0 < x X) (p : PSExponents) : 0 < gapSize X p :=
  Real.rpow_pos_of_pos hx _

/-- Absorb a power of `x X` lost in a discarded contribution. -/
lemma mass_budget {X : ℕ} (p : PSExponents) (hx : 0 < x X) {C K loss : ℝ} (hK : 0 < K)
    (h : C * K ≤ x X ^ (loss - coefficientSaving p)) :
    C * x X ^ (1 - loss) ≤ gapSize X p / K := by
  apply (le_div_iff₀ hK).mpr
  calc
    _ = (C * K) * x X ^ (1 - loss) := by ring
    _ ≤ x X ^ (loss - coefficientSaving p) * x X ^ (1 - loss) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, gapSize]; congr 1; ring

lemma dyadic_card (X : ℕ) : (Icc X (2 * X)).card = X + 1 := by
  rw [Nat.card_Icc]
  omega

/-- Extend a dyadic cardinality bound past its finite initial interval. -/
lemma dyadic_bound_of_eventually {B : ℕ → Finset ℕ} {θ C : ℝ} {X₁ : ℕ}
    (hB : ∀ X, B X ⊆ Icc X (2 * X)) (hθ : 0 ≤ θ) (hC : 0 < C)
    (h : ∀ X, 3 ≤ X → X₁ ≤ X → ((B X).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 3 ≤ X → ((B X).card : ℝ) ≤ C' * (X : ℝ) ^ θ := by
  refine ⟨max C ((X₁ : ℝ) + 1), hC.trans_le (le_max_left _ _), ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hpow : 1 ≤ (X : ℝ) ^ θ := Real.one_le_rpow hx hθ
  by_cases hlarge : X₁ ≤ X
  · exact (h X hX hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hpow))
  · calc
      _ ≤ ((Icc X (2 * X)).card : ℝ) := Nat.cast_le.mpr (card_le_card (hB X))
      _ = (X : ℝ) + 1 := by rw [dyadic_card, Nat.cast_add, Nat.cast_one]
      _ ≤ (X₁ : ℝ) + 1 := by
        have hcast : (X : ℝ) ≤ (X₁ : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hcast]
      _ ≤ max C ((X₁ : ℝ) + 1) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end
end GeneralTargets
end Goldbach
