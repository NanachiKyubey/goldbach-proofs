import Goldbach.DoubleSieve6AnalyticEnergyMass
import Goldbach.DoubleSieve6PiecesBare

/-! The freezing and squareful errors have power savings on the full grid. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open SieveRangePieces (one_lt_x)
open scoped Classical

noncomputable section

private theorem energy_thin_of_full_grid (p : RangeParams) (k : ℕ) (T : TypeSum) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 < C) (h : sr2Eventually fun X =>
      gridMean (P X) (grid (P X)) (T X) ≤ C * x X ^ (1 - δ)) : EnergyThin T p k := by
  obtain ⟨X₀, hX₀, h⟩ := h
  exact ⟨δ, C, hδ, hC, X₀, hX₀, fun X hX A _ =>
    (Rows.gridMean_mono _ ((filter_subset _ _).trans (filter_subset _ _)) _).trans (h X hX)⟩

/-- The bound is independent of the number of intervals used by the freezing mesh. -/
private theorem freezing_error_energy_thin (W : DSWeight) (p : RangeParams) (k : ℕ) (G : Finset ℝ) {ξ K β : ℝ}
    (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1) (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ n ∈ Icc 1 (Y X), |W X n| ≤ C * x X ^ ε) :
    EnergyThin (dsWhat W) p k := by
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
  apply energy_thin_of_full_grid p k _ (show 0 < s / 2 by positivity)
    (show 0 < D * C ^ 2 + 1 by positivity)
  refine ⟨max Xc Xs, by omega, ?_⟩
  intro X hX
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
  calc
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

/-- A single discarded polynomial whose coefficients have already been summed
over all prefix and factorization choices. -/
private theorem energy_freezing_error_of_divisor_bound (W : DSWeight) (p : RangeParams) (k : ℕ) (G : Finset ℝ)
    {ξ K β C : ℝ} (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1)
    (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β) (hC : 0 < C) (l : ℕ)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      |W X n| ≤ C * L X * (n.divisors.card : ℝ) ^ l) :
    EnergyThin (dsWhat W) p k := by
  apply freezing_error_energy_thin W p k G hξ hK hβ hG hsupp
  intro ε hε
  obtain ⟨Xb, hXb, hb⟩ := hcoef
  obtain ⟨Xd, _, hd⟩ := divisor_log_subpower hC hε l
  refine ⟨1, by norm_num, max Xb Xd, hXb.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  rw [one_mul]
  exact (hb X (by omega) n hn).trans (hd X (by omega) n hn)

/-- Squarefree deletion after all factorization terms on a rough output
have been summed. -/
theorem energy_thin_of_squareful (p : RangeParams) (k : ℕ) (W : DSWeight) {C : ℝ} (hC : 0 < C) (l : ℕ)
    (hbound : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      |W X n| ≤ C * L X * (n.divisors.card : ℝ) ^ l) :
    EnergyThin (fun X => dsWhat (fun X n => if DS5Plan.squareful X p.t n then W X n else 0) X) p k := by
  let T : DSWeight := fun X n => if DS5Plan.squareful X p.t n then W X n else 0
  have ht : 0 < p.t := by linarith [p.eighth_lt]
  obtain ⟨X₁, hX₁, h⟩ := hbound
  obtain ⟨X₂, _, hp⟩ := divisor_log_subpower hC (show 0 < p.t / 4 by positivity) l
  apply energy_thin_of_full_grid p k _ (show 0 < p.t / 2 by positivity) (C := 4) (by norm_num)
  refine ⟨max X₁ X₂, by omega, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (one_lt_x hX3)
  let S := (Icc 1 (Y X)).filter (DS5Plan.squareful X p.t)
  have hS : S ⊆ Icc 1 (Y X) := filter_subset _ _
  change gridMean (P X) (grid (P X)) (dsWhat T X) ≤ _
  calc
    _ ≤ (S.card : ℝ) * (x X ^ (p.t / 4)) ^ 2 := by
      apply gridMean_of_coefficient_support X T S hS
      · intro n hn ho
        exact if_neg (fun hs => ho (mem_filter.mpr ⟨hn, hs⟩))
      · intro n hn
        simpa only [T, if_pos (mem_filter.mp hn).2] using
          (h X (by omega) n (hS hn)).trans (hp X (by omega) n (hS hn))
    _ ≤ (4 * x X ^ (1 - p.t)) * (x X ^ (p.t / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_right (squareful_card_le hX3 p.t) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, mul_assoc, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring

theorem freezingError_energy_thin (g : Grid) (hH : 0 < g.denominator) (D : Table) (hD : D.Valid)
    (p : RangeParams) (k : ℕ) (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (href : FreezingReference I ref ξ) : EnergyThin (dsWhat (freezingError g D p I ref)) p k := by
  obtain ⟨β, hβ, hwalls⟩ := movingWalls_lt_one g
  apply energy_freezing_error_of_divisor_bound _ p k (movingWalls g) hξ le_rfl hβ hwalls
    (C := 4 * coefficientBudget D) (by positivity [coefficientBudget_pos D]) 4
  · obtain ⟨X₀, hX₀, hr⟩ := href
    refine ⟨X₀, hX₀, fun X hX n hn hw => ?_⟩
    have hout : outputTest (I X) n := by
      by_contra h
      exact hw (by simp [freezingError, pairedUnstopped, pairedUnstoppedAt, h])
    obtain ⟨hi, hlo, hhi, hnI, hwidth, hr1, hnlo⟩ := hr X hX n hn hout
    by_contra! hoff
    apply hw
    unfold freezingError pairedUnstopped pairedUnstoppedAt
    simp only [if_pos hout]
    apply sub_eq_zero.mpr
    congr 1
    refine sum_congr rfl fun q hq => sum_congr rfl fun u hu => ?_
    have hq' := Nat.dvd_of_mem_primeFactors hq
    have hu' := Nat.dvd_of_mem_divisors hu
    have hprod : q * u * (n / q / u) = n := by
      rw [mul_assoc, Nat.mul_div_cancel' hu', Nat.mul_div_cancel' hq']
    rw [pairedColumn_frozen hH D (hX₀.trans hX) hn (Nat.prime_of_mem_primeFactors hq)
      hprod hlo hhi hnI hwidth hr1 hnlo hoff]
  · refine ⟨3, le_rfl, fun X hX n hn => ?_⟩
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    unfold freezingError pairedUnstopped
    calc
      _ ≤ |pairedUnstoppedAt g D p I (fun _ n => n) X n| +
          |pairedUnstoppedAt g D p I ref X n| := abs_sub _ _
      _ ≤ _ := (add_le_add (pairedUnstoppedAt_abs_le g D hD p I _ hX hn0)
        (pairedUnstoppedAt_abs_le g D hD p I ref hX hn0)).trans_eq (by ring)

end

end Goldbach.DS6.Pieces
