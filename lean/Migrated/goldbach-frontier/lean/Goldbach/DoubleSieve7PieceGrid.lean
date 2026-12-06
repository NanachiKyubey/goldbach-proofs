import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve6PiecesGrid

/-! One prefix scale for the marked-prime boxes at the strict quarter cutoff. -/

namespace Goldbach.DS7.Pieces

open Finset DS6 DS6.Pieces
open DS5Plan (TwoSmoothBox HasMaskedTwists FixedBox boxSum)

noncomputable section

def GridSaving (p : RangeParams) (σ δ C : ℝ) : Prop :=
  sr2Eventually fun X =>
    ∀ (A : Finset ℕ) (b : TwoSmoothBox), DS6.Targets X p.a A → b ∈ primeBoxes X →
      FixedBox X b 64 → b.short ≤ x X ^ (1 / 4 - σ) →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X b) ≤
        C * x X ^ (1 - δ)

theorem choose_record (hgrid : spectralTypeI2Grid) (hP : PublishedKloostermanBound)
    (H : DirichletLZerosOnLine) {t a Δ : ℝ} (ht : 1 / 8 < t) (ha : t < a)
    (ha' : a < 1 / 6) (hΔ : 0 < Δ) :
    ∃ (p : RangeParams) (δ C : ℝ), p.t = t ∧ p.a = a ∧ 0 < δ ∧ 0 < C ∧
      64 * p.r ≤ a - t ∧ p.r ≤ Δ / 16 ∧ p.r ≤ δ / 64 ∧ GridSaving p (Δ / 2) δ C := by
  have htwist : HasMaskedTwists primeBoxes :=
    ds5_prime_residual_twists H 1 primeBoxes one_pos (fun _ _ _ hb => by simpa [primeBoxes] using hb)
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hbox⟩ :=
    hgrid hP H a (Δ / 2) (1 / 60) 64 primeBoxes (by linarith) (half_pos hΔ)
      (by norm_num) (lt_min (by linarith) (by norm_num)) (by norm_num) htwist
  let r := min ((a - t) / 64) (min (min (1 / 10 ^ 10) (Δ / 16)) (δ / 64))
  have hr : 0 < r := lt_min (by linarith)
    (lt_min (lt_min (by norm_num) (by positivity)) (by positivity))
  have hgap : r ≤ (a - t) / 64 := min_le_left _ _
  have hcap : r ≤ 1 / 10 ^ 10 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have htrim : r ≤ Δ / 16 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsave : r ≤ δ / 64 := (min_le_right _ _).trans (min_le_right _ _)
  let p : RangeParams :=
    ⟨t, a, ht, ha, ha', r, hr, hcap.trans (by norm_num), by linarith⟩
  refine ⟨p, δ, C, rfl, rfl, hδ, hC, by change 64 * r ≤ a - t; linarith,
    htrim, hsave, X₀, hX₀, ?_⟩
  intro X hX A b hA hb hfix hshort
  rw [p.height_eq]
  exact hbox X hX A b (targets_grid_input hA).1 (targets_grid_input hA).2 hb hfix hshort

/-- The two unstopped prefixes and the fixed output dilation fit inside
the slack between the trimmed cut and the spectral box cutoff. -/
theorem dilated_short_bound (p : RangeParams) {Δ : ℝ} (hΔ : 0 < Δ) (hr : p.r ≤ Δ / 16) :
    sr2Eventually fun X =>
      (2 * x X) ^ (1 / 4 - Δ) * x X ^ (2 * p.r) ≤ x X ^ (1 / 4 - Δ / 2) := by
  let u : ℝ := 1 / 4 - Δ
  have h : u + 2 * p.r < 1 / 4 - Δ / 2 := by dsimp [u]; linarith
  obtain ⟨X₀, hX₀, hp⟩ := eventually_scaled_rpow_le ((2 : ℝ) ^ u) h
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x (hX₀.trans hX))
  change (2 * x X) ^ u * x X ^ (2 * p.r) ≤ _
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, mul_assoc, ← Real.rpow_add hx]
  exact hp X hX

end

end Goldbach.DS7.Pieces
