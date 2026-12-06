import Goldbach.DoubleSieve5PiecesWall
import Goldbach.SieveRangeShellAuxFourier
import Goldbach.PowerSavingRowsAuxMean

/-! The global grid error of freezing moving proper-power cuts. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

/-- A changed strict or weak endpoint puts the output in the same closed wall set. -/
theorem wall_of_crossed_cut {X n d : ℕ} {g ξ K lo hi : ℝ} (hX : 3 ≤ X)
    (hg : 0 < g) (hn : n ∈ Icc 1 (Y X)) (hd : d ∈ n.divisors)
    (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X) (hinterval : (n : ℝ) ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ K * x X ^ (1 - ξ))
    (hcross : lo ^ g ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ g) :
    n ∈ wall X g ξ K := by
  have hlo0 : 0 ≤ lo := (show 0 ≤ x X / 16 by unfold x; positivity).trans hlo
  have ht₁ : lo ≤ (d : ℝ) ^ (1 / g) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos hlo0 (Nat.cast_nonneg d) hg]
    exact hcross.1
  have ht₂ : (d : ℝ) ^ (1 / g) ≤ n := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg d) (Nat.cast_nonneg n) hg]
    exact hcross.2
  refine mem_filter.mpr ⟨hn, d, hd, hlo.trans ht₁, ht₂.trans (hinterval.2.trans hhi), ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht₂)]
  exact (sub_le_sub hinterval.2 ht₁).trans hwidth

theorem frozen_cut_iff_off_wall {X n d : ℕ} {g ξ K lo hi : ℝ} (hX : 3 ≤ X)
    (hg : 0 < g) (hn : n ∈ Icc 1 (Y X)) (hd : d ∈ n.divisors)
    (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X) (hinterval : (n : ℝ) ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ K * x X ^ (1 - ξ)) (hoff : n ∉ wall X g ξ K) :
    ((n : ℝ) ^ g ≤ d ↔ lo ^ g ≤ d) ∧ ((d : ℝ) < (n : ℝ) ^ g ↔ (d : ℝ) < lo ^ g) ∧
    ((d : ℝ) ≤ (n : ℝ) ^ g ↔ (d : ℝ) ≤ lo ^ g) ∧ ((n : ℝ) ^ g < d ↔ lo ^ g < d) := by
  have hlo0 : 0 ≤ lo := (show 0 ≤ x X / 16 by unfold x; positivity).trans hlo
  have hle := Real.rpow_le_rpow hlo0 hinterval.1.le hg.le
  by_cases hdl : (d : ℝ) < lo ^ g
  · have hdn := hdl.trans_le hle
    simp only [hdl, hdn, hdl.le, hdn.le, hdl.not_ge, hdn.not_ge, hdl.not_gt, hdn.not_gt,
      iff_self, and_self]
  · have hnd : (n : ℝ) ^ g < d := by
      by_contra! hd'
      exact hoff (wall_of_crossed_cut hX hg hn hd hlo hhi hinterval hwidth
        ⟨le_of_not_gt hdl, hd'⟩)
    have hld := hle.trans_lt hnd
    simp only [hnd, hld, hnd.le, hld.le, hnd.not_ge, hld.not_ge, hnd.not_gt, hld.not_gt,
      iff_self, and_self]

/-- Full-grid Parseval charges each affected output once, using its total coefficient after
summing all its representations. -/
theorem gridMean_of_coefficient_support (X : ℕ) (W : DSWeight) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 (Y X)) {B : ℝ}
    (hsupp : ∀ n ∈ Icc 1 (Y X), n ∉ S → W X n = 0)
    (hbound : ∀ n ∈ S, |W X n| ≤ B) :
    gridMean (P X) (grid (P X)) (dsWhat W X) ≤ (S.card : ℝ) * B ^ 2 := by
  unfold dsWhat
  rw [SieveRangeShell.full_grid_parseval,
    ← sum_subset hS (fun n hn ho => by simp [dsWC, hsupp n hn ho])]
  calc
    _ ≤ ∑ _n ∈ S, B ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dsWC, Real.norm_eq_abs] using hbound n hn) 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The bound is independent of the number of intervals used by the freezing mesh. -/
theorem freezing_error_thin (W : DSWeight) (p : Params) (G : Finset ℝ) {ξ K β : ℝ}
    (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1) (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ n ∈ Icc 1 (Y X), |W X n| ≤ C * x X ^ ε) :
    Thin (fun X _ => dsWhat W X) p := by
  let s := min ξ (1 - β)
  have hs : 0 < s := lt_min hξ (sub_pos.mpr hβ)
  have hsξ : s ≤ ξ := min_le_left _ _
  have hsβ : β ≤ 1 - s := by linarith [min_le_right ξ (1 - β)]
  obtain ⟨C, hC, Xc, _, hc⟩ := hcoef (s / 4) (by positivity)
  obtain ⟨Xs, hXs, hS⟩ := hsupp
  let D : ℝ := G.card * (4 + 128 * K)
  have hD : 0 ≤ D := by
    dsimp [D]
    have hK0 : 0 ≤ K := by linarith
    positivity
  refine ⟨s / 2, D * C ^ 2 + 1, by positivity, by positivity,
    max Xc Xs, by omega, ?_⟩
  intro X hX A _
  have hX3 : 3 ≤ X := by omega
  have hx : 1 < x X := SieveRangePieces.one_lt_x hX3
  have hx0 : 0 < x X := zero_lt_one.trans hx
  let S := G.biUnion (fun g => wall X g ξ K)
  have hSY : S ⊆ Icc 1 (Y X) := by
    intro n hn
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hg).1
  have hwall (g : ℝ) (hg : g ∈ G) :
      ((wall X g ξ K).card : ℝ) ≤ (4 + 128 * K) * x X ^ (1 - s) := by
    obtain ⟨hg0, hgβ⟩ := hG g hg
    have h4 : (4 : ℝ) ^ g ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (hgβ.trans hβ.le)
    have h16 : (16 : ℝ) ^ g ≤ 16 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
        (hgβ.trans hβ.le)
    have hpow := Real.rpow_le_rpow_of_exponent_le hx.le (hgβ.trans hsβ)
    have hwidth := Real.rpow_le_rpow_of_exponent_le hx.le (show 1 - ξ ≤ 1 - s by linarith)
    have hK0 : 0 ≤ K := by linarith
    calc
      _ ≤ (4 : ℝ) ^ g * x X ^ g + (4 : ℝ) ^ g * (2 * K * (16 : ℝ) ^ g) * x X ^ (1 - ξ) :=
        wall_card_le hX3 hg0 hK
      _ ≤ 4 * x X ^ (1 - s) + 4 * (2 * K * 16) * x X ^ (1 - s) := by
        exact add_le_add (mul_le_mul h4 hpow (by positivity) (by norm_num))
          (mul_le_mul (mul_le_mul h4 (mul_le_mul_of_nonneg_left h16 (by positivity))
            (by positivity) (by norm_num)) hwidth (by positivity) (by positivity))
      _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ D * x X ^ (1 - s) := calc
    _ ≤ ∑ g ∈ G, ((wall X g ξ K).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : S.card ≤ ∑ g ∈ G, (wall X g ξ K).card)
    _ ≤ ∑ _g ∈ G, (4 + 128 * K) * x X ^ (1 - s) := sum_le_sum hwall
    _ = _ := by rw [sum_const, nsmul_eq_mul]; simp only [D, mul_assoc]
  have hzero (n : ℕ) (hn : n ∈ Icc 1 (Y X)) (ho : n ∉ S) : W X n = 0 := by
    by_contra hne
    obtain ⟨g, hg, hng⟩ := hS X (by omega) n hn hne
    exact ho (mem_biUnion.mpr ⟨g, hg, hng⟩)
  have hsub : srUpper X A (srBmin X p.primeSide) ⊆ grid (P X) :=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ ≤ gridMean (P X) (grid (P X)) (dsWhat W X) := Rows.gridMean_mono _ hsub _
    _ ≤ (S.card : ℝ) * (C * x X ^ (s / 4)) ^ 2 :=
      gridMean_of_coefficient_support X W S hSY hzero (fun n hn => hc X (by omega) n (hSY hn))
    _ ≤ D * x X ^ (1 - s) * (C * x X ^ (s / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = D * C ^ 2 * x X ^ (1 - s / 2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      rw [mul_mul_mul_comm, ← Real.rpow_add hx0]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

end
end Goldbach.DS5Pieces
