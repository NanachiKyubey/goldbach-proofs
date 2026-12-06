import Goldbach.SemiprimeDefs
import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingElementary

/-! Parameters and finite-grid data for the sum orientation of Theorem S. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

structure SemiprimeParams where
  γ : ℝ
  a : ℝ
  γ_pos : 0 < γ
  γ_lt_a : γ < a
  a_lt_half : a < 1 / 2

def spLambda (p : SemiprimeParams) : ℝ := min p.γ (p.a - p.γ) / 10
def spEps (p : SemiprimeParams) : ℝ := spLambda p / 100
def spNu (p : SemiprimeParams) : ℝ := min p.γ (1 - 2 * p.γ) / 4
def spCutoff (X : ℕ) (p : SemiprimeParams) : ℕ := ⌊x X ^ spNu p⌋₊
def spBmin (X : ℕ) (p : SemiprimeParams) : ℝ := x X ^ (spNu p / 2)
def spV (X : ℕ) (p : SemiprimeParams) : ℝ := x X ^ (-spLambda p)
def spDiv (X : ℕ) (p : SemiprimeParams) : ℝ := x X ^ spLambda p
def spGamma (X : ℕ) (p : SemiprimeParams) : ℝ := 2 * spDiv X p / spV X p

def spShort (X : ℕ) (γ : ℝ) : Finset ℕ :=
  (Ico (semiprimeZ γ X) (2 * semiprimeZ γ X)).filter Nat.Prime

def spSlice (X s : ℕ) : Finset ℕ := (Ioc (X / 4 / s) (X / 2 / s)).filter Nat.Prime

def spWeight (X : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  if k ∈ srI X then
    ∑ s ∈ (spShort X γ).filter (fun s => s ∣ k ∧ (k / s).Prime),
      Real.log s * Real.log (k / s : ℕ)
  else 0

def spWeightC (X : ℕ) (γ : ℝ) (k : ℕ) : ℂ := spWeight X γ k
def spMass (X : ℕ) (γ : ℝ) : ℝ := ∑ k ∈ srI X, spWeight X γ k
def spWhat (X : ℕ) (γ : ℝ) : ℝ → ℂ := expSum (spWeightC X γ) (Y X)

def spf₀ (X : ℕ) (p : SemiprimeParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then vM n - model (spCutoff X p) n else 0
def spF₀ (X : ℕ) (p : SemiprimeParams) : ℝ → ℂ := expSum (spf₀ X p) (Y X)

def spTargets (X : ℕ) (p : SemiprimeParams) (A : Finset ℕ) : Prop :=
  A ⊆ Icc X (Y X) ∧ A.card = ⌈x X ^ p.a⌉₊ ∧
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ n ∈ A,
      x X / 10 ≤ sign * (addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n).re

def spEnvelope (X : ℕ) (p : SemiprimeParams) (k : ℕ) : ℝ := x X ^ spEps p * (x X / B_k X k)
def spUsable (X : ℕ) (p : SemiprimeParams) (A : Finset ℕ) : Finset ℕ :=
  (srUpper X A (spBmin X p)).filter fun k => 2 * spEnvelope X p k < ‖spF₀ X p (α_k X k)‖
def spMixed (X : ℕ) (p : SemiprimeParams) (k : ℕ) : ℝ :=
  ‖spF₀ X p (α_k X k)‖ * ‖spWhat X p.γ (α_k X k)‖

def spRects (X : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ q ∈ J_N b.1, ∃ s ∈ J_N b.2, s ∈ spShort X γ ∧ q ∈ spSlice X s

def spRect (X : ℕ) (γ : ℝ) (b : ℕ × ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ J_N b.1, ∑ s ∈ J_N b.2,
    if s ∈ spShort X γ ∧ q ∈ spSlice X s then
      (Real.log q * Real.log s : ℝ) * e ((q : ℝ) * s * α)
    else 0

def spHeight (X : ℕ) (p : SemiprimeParams) (A : Finset ℕ) (N : ℕ) : ℝ := spV X p * N * m A ^ 2
def spGood (X : ℕ) (p : SemiprimeParams) (A : Finset ℕ) (b : ℕ × ℕ) : Finset ℕ :=
  (spUsable X p A).filter fun k => spHeight X p A b.2 ≤ srRow X A b k
def spWidth (X : ℕ) (p : SemiprimeParams) (N : ℕ) : ℝ := spGamma X p / N

namespace Semiprime

lemma gamma_lt_half (p : SemiprimeParams) : p.γ < 1 / 2 := p.γ_lt_a.trans p.a_lt_half

lemma lambda_pos (p : SemiprimeParams) : 0 < spLambda p :=
  div_pos (lt_min p.γ_pos (sub_pos.mpr p.γ_lt_a)) (by norm_num)

lemma eps_pos (p : SemiprimeParams) : 0 < spEps p := div_pos (lambda_pos p) (by norm_num)

lemma nu_pos (p : SemiprimeParams) : 0 < spNu p :=
  div_pos (lt_min p.γ_pos (by linarith only [gamma_lt_half p])) (by norm_num)

lemma lambda_le_gamma (p : SemiprimeParams) : 10 * spLambda p ≤ p.γ := by
  unfold spLambda
  linarith only [min_le_left p.γ (p.a - p.γ)]

lemma lambda_le_gap (p : SemiprimeParams) : 10 * spLambda p ≤ p.a - p.γ := by
  unfold spLambda
  linarith only [min_le_right p.γ (p.a - p.γ)]

lemma nu_bounds (p : SemiprimeParams) :
    5 * spLambda p / 2 ≤ spNu p ∧ spNu p ≤ p.γ / 4 ∧ spNu p ≤ 1 / 12 := by
  unfold spNu
  constructor
  · apply le_div_iff₀ (by norm_num : (0 : ℝ) < 4) |>.mpr
    exact le_min (by linarith only [lambda_le_gamma p])
      (by linarith only [lambda_le_gap p, p.a_lt_half, lambda_pos p])
  · exact ⟨div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num), by
      linarith only [min_le_left p.γ (1 - 2 * p.γ), min_le_right p.γ (1 - 2 * p.γ)]⟩

lemma cutoff_pos {X : ℕ} (hX : 1 ≤ X) (p : SemiprimeParams) : 1 ≤ spCutoff X p :=
  Nat.floor_pos.mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hX) (nu_pos p).le)

lemma cutoff_le_quarter {X : ℕ} (hX : 1 ≤ X) (p : SemiprimeParams) :
    (spCutoff X p : ℝ) ≤ x X ^ (1 / 4 : ℝ) :=
  (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith only [(nu_bounds p).2.2]))

lemma cutoff_lt_z {X : ℕ} (hX : 1 < X) (p : SemiprimeParams) :
    spCutoff X p < semiprimeZ p.γ X := by
  exact Nat.cast_lt.mp ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.mpr hX)
      (by linarith only [(nu_bounds p).2.1, p.γ_pos] : spNu p < p.γ)).trans_le (Nat.le_ceil _)))

lemma target_card_lower {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hA : spTargets X p A) :
    x X ^ p.a ≤ m A := by
  rw [m, hA.2.1]
  exact Nat.le_ceil _

lemma target_card_pos {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hX : 3 ≤ X)
    (hA : spTargets X p A) : 0 < m A :=
  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).trans_le (target_card_lower hA)

lemma usable_subset_grid (X : ℕ) (p : SemiprimeParams) (A : Finset ℕ) :
    spUsable X p A ⊆ grid (P X) :=
  (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))

end Semiprime

end

end Goldbach
