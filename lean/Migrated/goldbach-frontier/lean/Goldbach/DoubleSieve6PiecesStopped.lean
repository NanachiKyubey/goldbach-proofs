import Goldbach.DoubleSieve6PiecesSums
import Goldbach.DoubleSieve5PiecesPrefix

/-! Regroup the stopped columns on the common dyads. Every interval cost
is summed within its long coefficient before applying the row modes. -/

namespace Goldbach.DS6.Pieces

open Finset
open DS5Pieces (StoppedInterval stoppedRectangle firstCrossing)
open scoped Classical

noncomputable section

def stopShort (p : RangeParams) (X s : ℕ) : ℂ :=
  if s ∈ Icc 1 (Y X) ∧ firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s then
    (srMu s : ℂ) else 0

def leastBound (X s : ℕ) : ℕ := min s.minFac (Y X + 1)

def stoppedRectangles {ι : Type*} (p : RangeParams) (tuples : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → StoppedInterval) : RectSum :=
  fun X b => stoppedRectangle b.1 b.2 (tuples X) (data X) (leastBound X) (stopShort p X)

def stoppedCoeff {ι : Type*} (p : RangeParams) (tuples : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → StoppedInterval) (X k s : ℕ) : ℂ :=
  (∑ i ∈ tuples X k,
    if (data X k i).lo < s ∧ s ≤ (data X k i).hi ∧ leastBound X s ≤ (data X k i).least
      then (data X k i).weight else 0) * stopShort p X s

theorem stoppedRectangles_modes {ι : Type*} (p : RangeParams) (tuples : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → StoppedInterval)
    (hleast : ∀ X k, ∀ i ∈ tuples X k, (data X k i).least ≤ Y X + 1)
    (hbudget : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ k : ℕ,
      ∑ i ∈ tuples X k, ‖(data X k i).weight‖ ≤ x X ^ ε) :
    Modes (stoppedRectangles p tuples data) (stoppedBoxes p) p := by
  let ε := srEps p.primeSide
  have hε : 0 < ε := SieveRangeClosing.eps_pos _
  obtain ⟨X₀, hX₀, hb⟩ := hbudget (ε / 2) (half_pos hε)
  obtain ⟨X₁, _, hq⟩ := ps_log_budget_of 12 ε 1 hε
  obtain ⟨X₂, _, ht⟩ := eventually_scaled_rpow_le 2 (u := 0) (v := ε / 2) (half_pos hε)
  obtain ⟨X₃, _, hdim⟩ := stoppedBoxes_dim p
  refine ⟨max X₀ (max X₁ (max X₂ X₃)), hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX b hbX
  have hX3 := hX₀.trans ((le_max_left _ _).trans hX)
  have hx := SieveRangePieces.one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  have hN : b.2 ≤ Y X := by
    obtain ⟨hM, _, hprod, _, _⟩ := (hdim X (by omega)).2 b hbX
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < b.1)).trans hprod
  obtain ⟨c, pieces, heq, hcoef, houter, hinner⟩ :=
    DS5Pieces.stoppedRectangle_piece_modes hX3 hN (tuples X) (data X) (leastBound X)
      (stopShort p X) (by simpa using hq X (by omega))
      (fun k _ i hi => hleast X k i hi) (fun s _ => min_le_right _ _)
      (fun k _ => calc
        _ ≤ 2 * x X ^ (ε / 2) := mul_le_mul_of_nonneg_left (hb X (by omega) k) (by norm_num)
        _ ≤ x X ^ (ε / 2) * x X ^ (ε / 2) := by
          exact mul_le_mul_of_nonneg_right (by simpa using ht X (by omega)) (by positivity)
        _ = x X ^ ε := by rw [← Real.rpow_add hx0, add_halves])
      (fun s _ => by
        have he : ‖stopShort p X s‖ ≤ 1 := by
          unfold stopShort
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact SieveRangePieces.abs_mu_le_one s
          · simp
        exact he.trans (Real.one_le_rpow hx.le hε.le))
  exact ⟨srCmpMod X, c, pieces, heq, hcoef, houter, hinner⟩

/-- A nonzero stopped coefficient has an original product in the physical
support and a genuine crossing divisor. -/
theorem stoppedCoeff_support {ι : Type*} (p : RangeParams) (tuples : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → StoppedInterval) (X : ℕ)
    (hsupp : ∀ k s i, i ∈ tuples X k → (data X k i).lo < s → s ≤ (data X k i).hi →
      (data X k i).weight ≠ 0 →
        k ∈ Icc 1 (Y X) ∧ x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X)
    {k s : ℕ} (h : stoppedCoeff p tuples data X k s ≠ 0) :
    k ∈ Icc 1 (Y X) ∧ s ∈ Icc 1 (Y X) ∧
      firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s ∧
      x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X := by
  have hshort : s ∈ Icc 1 (Y X) ∧ firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s := by
    by_contra hn
    exact h (by unfold stoppedCoeff stopShort; rw [if_neg hn, mul_zero])
  have hterm : ∃ i ∈ tuples X k,
      (data X k i).lo < s ∧ s ≤ (data X k i).hi ∧ (data X k i).weight ≠ 0 := by
    by_contra! hh
    apply h
    unfold stoppedCoeff
    rw [sum_eq_zero, zero_mul]
    intro i hi
    split_ifs with hI
    · exact hh i hi hI.1 hI.2.1
    · rfl
  obtain ⟨i, hi, hlo, hhi, h⟩ := hterm
  exact ⟨(hsupp k s i hi hlo hhi h).1, hshort.1, hshort.2, (hsupp k s i hi hlo hhi h).2⟩

theorem stopped_fourier {ι : Type*} (p : RangeParams) (tuples : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → StoppedInterval) (F : ℕ → ℕ → ℝ) (X : ℕ)
    (hsupp : ∀ k s i, i ∈ tuples X k → (data X k i).lo < s → s ≤ (data X k i).hi →
      (data X k i).weight ≠ 0 →
        k ∈ Icc 1 (Y X) ∧ x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X)
    (heq : ∀ k ∈ Icc 1 (Y X), ∀ s ∈ Icc 1 (Y X), k * s ≤ Y X →
      (F k s : ℂ) = stoppedCoeff p tuples data X k s)
    (α : ℝ) :
    dsWhat (fun _ n => ∑ k ∈ n.divisors, F k (n / k)) X α =
      ∑ b ∈ stoppedBoxes p X, stoppedRectangles p tuples data X b α := by
  rw [fourier_factor_pairs]
  have hsupp' {k s : ℕ} := stoppedCoeff_support p tuples data X hsupp (k := k) (s := s)
  let G (k s : ℕ) := stoppedCoeff p tuples data X k s * e ((k : ℝ) * s * α)
  have hsupport (k s : ℕ) (h : G k s ≠ 0) := hsupp' (left_ne_zero_of_mul h)
  calc
    _ = ∑ k ∈ Icc 1 (Y X), ∑ s ∈ Icc 1 (Y X), G k s := by
      refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
      by_cases h : k * s ≤ Y X
      · rw [if_pos h, heq k hk s hs h]
      · exact (if_neg h).trans (not_not.mp (fun hg => h (hsupport k s hg).2.2.2.2)).symm
    _ = ∑ b ∈ stoppedBoxes p X, ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2, G k s := by
      apply dyadic_pair_sum X G (stoppedBoxes p X) (filter_subset _ _)
      · intro k s h
        have hh := hsupport k s h
        exact ⟨hh.1, hh.2.1⟩
      · intro b hb hnot k hk s hs
        by_contra h
        have hh := hsupport k s h
        exact hnot (mem_filter.mpr ⟨hb, k, hk, s, hs, hh.2.2⟩)
    _ = _ := rfl

end

end Goldbach.DS6.Pieces
