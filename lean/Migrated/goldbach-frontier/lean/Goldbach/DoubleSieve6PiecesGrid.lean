import Goldbach.DoubleSieve6RangeDefs
import Goldbach.DoubleSieve5PiecesGrid
import Goldbach.DoubleSieve5PiecesTypeI

/-! Select one prefix scale for the full family of marked-prime boxes.
Theorem 1B enters through the frozen DS5 grid proposition. -/

namespace Goldbach.DS6.Pieces

open Finset
open DS5Plan (TwoSmoothBox HasMaskedTwists FixedBox boxSum)
open SieveRangePieces (one_lt_x)
open scoped Classical

noncomputable section

/-- The family is independent of both prefix and mesh choices. Later the
dilation is the product of the two unstopped prefixes. -/
def primeBoxes (X : ℕ) : Set TwoSmoothBox :=
  {b | 1 ≤ b.short ∧ ∃ (d : ℕ) (lo hi : ℝ) (c : ℂ), 1 ≤ d ∧ ‖c‖ ≤ L X ∧
    ∀ n : ℕ, b.c n = if d ∣ n ∧ Nat.Prime (n / d) ∧
      lo < (n / d : ℕ) ∧ ((n / d : ℕ) : ℝ) ≤ hi then c else 0}

def GridSaving (p : RangeParams) (σ δ C : ℝ) : Prop :=
  sr2Eventually fun X =>
    ∀ (A : Finset ℕ) (b : TwoSmoothBox), Targets X p.a A → b ∈ primeBoxes X →
      FixedBox X b 64 → b.short ≤ x X ^ (1 / 8 + p.a / 4 - σ) →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X b) ≤
        C * x X ^ (1 - δ)

theorem choose_record (hgrid : DS5Plan.typeI2Grid) (H : DirichletLZerosOnLine)
    {t a : ℝ} (ht : 1 / 8 < t) (ha : t < a) (ha' : a < 1 / 6) :
    ∃ (p : RangeParams) (δ C : ℝ), p.t = t ∧ p.a = a ∧ 0 < δ ∧ 0 < C ∧
      64 * p.r ≤ a - t ∧ p.r ≤ 1 / 10 ^ 10 ∧ p.r ≤ δ / 64 ∧
      GridSaving p ((a - t) / 8) δ C := by
  have htwist : HasMaskedTwists primeBoxes :=
    ds5_prime_residual_twists H 1 primeBoxes one_pos (fun _ _ _ hb => by simpa [primeBoxes] using hb)
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hbox⟩ :=
    hgrid H a ((a - t) / 8) (1 / 60) 64 primeBoxes (by linarith) (by linarith)
      (by norm_num) (lt_min (by linarith) (by norm_num)) (by norm_num) htwist
  let r := min ((a - t) / 64) (min (1 / 10 ^ 10) (δ / 64))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hgap : r ≤ (a - t) / 64 := min_le_left _ _
  have hcap : r ≤ 1 / 10 ^ 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hsave : r ≤ δ / 64 := (min_le_right _ _).trans (min_le_right _ _)
  let p : RangeParams :=
    ⟨t, a, ht, ha, ha', r, hr, hcap.trans (by norm_num), by linarith⟩
  refine ⟨p, δ, C, rfl, rfl, hδ, hC, by change 64 * r ≤ a - t; linarith,
    hcap, hsave, X₀, hX₀, ?_⟩
  intro X hX A b hA hb hfix hshort
  rw [p.height_eq]
  exact hbox X hX A b (targets_grid_input hA).1 (targets_grid_input hA).2 hb hfix hshort

theorem choose_mesh (p : RangeParams) {δ β : ℝ} (hδ : 0 < δ)
    (hr : p.r ≤ δ / 64) (hβ : β < 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < srEps p.primeSide / 10 ∧ ξ < (1 - β) / 8 ∧
      4 * p.r + 2 * ξ < δ := by
  let d := min (srEps p.primeSide / 10) (min (δ / 64) ((1 - β) / 8))
  have heps := SieveRangeClosing.eps_pos p.primeSide
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hl : d ≤ srEps p.primeSide / 10 := min_le_left _ _
  have hδ' : d ≤ δ / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hb : d ≤ (1 - β) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨d / 2, by positivity, by linarith, by linarith, by linarith⟩

/-- Absorb any fixed scale factor into a strict exponent margin. -/
theorem eventually_scaled_rpow_le (C : ℝ) {u v : ℝ} (h : u < v) :
    sr2Eventually fun X => C * x X ^ u ≤ x X ^ v := by
  obtain ⟨X₀, hX₀, hpow⟩ := ps_log_budget_of C (v - u) 0 (sub_pos.mpr h)
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hx := zero_lt_one.trans (one_lt_x (hX₀.trans hX))
  have hC : C ≤ x X ^ (v - u) := (le_abs_self C).trans (by simpa using hpow X hX)
  calc
    _ ≤ x X ^ (v - u) * x X ^ u := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

theorem dilated_short_bound (p : RangeParams) (hr : 64 * p.r ≤ p.a - p.t) :
    sr2Eventually fun X =>
      (2 * x X) ^ (1 / 8 + p.t / 4) * x X ^ (2 * p.r) ≤
        x X ^ (1 / 8 + p.a / 4 - (p.a - p.t) / 8) := by
  let u := 1 / 8 + p.t / 4
  have h : u + 2 * p.r < 1 / 8 + p.a / 4 - (p.a - p.t) / 8 := by
    dsimp only [u]
    linarith [p.gap]
  obtain ⟨X₀, hX₀, hp⟩ := eventually_scaled_rpow_le ((2 : ℝ) ^ u) h
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hx := zero_lt_one.trans (one_lt_x (hX₀.trans hX))
  change (2 * x X) ^ u * x X ^ (2 * p.r) ≤ _
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, mul_assoc, ← Real.rpow_add hx]
  exact hp X hX

end

end Goldbach.DS6.Pieces
