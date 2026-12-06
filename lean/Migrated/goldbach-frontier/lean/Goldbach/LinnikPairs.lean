import Goldbach.LinnikPairsAuxDiagonal
import Goldbach.LinnikPairsAuxFourier
import Goldbach.LinnikPairsAuxOrder

/-! The prime-pair contribution to the four-power argument. -/

namespace Goldbach

open Filter Finset Linnik LinnikPairs
open scoped Classical Topology

noncomputable section

private lemma eventually_prime_power_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X) * Real.log (Y X)^2 ≤ ε * Y X := by
  filter_upwards [eventually_power_log_le 8 2 hε, eventually_ge_atTop (1 : ℕ)]
    with X hB hX
  have hs : Real.sqrt (x X) ≤ x X ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (PowerSavingShell.one_le_x hX) (by norm_num)
  have hlog : Real.log (Y X) ≤ L X := by rw [y_cast, L]; linarith
  calc
    _ ≤ 4 * (2 * x X ^ (5 / 6 : ℝ)) * L X ^ 2 := by
      have hY := (PowerSavingGap.sqrt_Y_le X).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num))
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2) (sq_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (zero_le_one.trans (PowerSavingShell.one_le_x hX)) _)))
    _ = _ := by ring
    _ ≤ _ := hB

theorem lk_pair_energy_of (hcut : lk_cutoff) (hsum : lk_order_sum) (harith : lk_arithmetic) :
    lk_pair_energy := by
  intro H Hjt ε hε
  let K := 2 * C₂ * sigma
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) sigma_nonneg
  let δ := min (1 / 2 : ℝ) (ε / (8 * (1 + K)))
  have hden : 0 < 8 * (1 + K) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδK : 2 * δ * K ≤ ε / 4 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 / 2 : ℝ) (ε / (8 * (1 + K))))
    change δ * (8 * (1 + K)) ≤ ε at h
    nlinarith only [h, hδ.le]
  let κ := Cs - 1 + 2 * δ
  have hκ : 0 ≤ κ := by unfold κ Cs C₁; linarith only [hδ]
  filter_upwards [(hcut.1.comp y_atTop).eventually_ge_atTop 1,
    y_atTop.eventually_ge_atTop 1,
    (lk_diagonal_of hcut H).eventually_lt_const (show
      (1 - 1/3 : ℝ) * Real.log 2 < (1 - 1/3 : ℝ)*Real.log 2 + ε / 4 by linarith),
    lk_centering_of hcut harith H (ε / 4) (by positivity),
    y_atTop.eventually (lk_weighted_overlap_of harith Hjt δ hδ),
    eventually_small_shifts hcut hδ, eventually_prime_power_error (show 0 < ε / 4 by positivity)]
    with X hℓ hY hdiag hcent hweighted hshift hpower
  let l := ell (Y X)
  let S := Icc 1 l
  let R := fun h => (subCount (f X) (f X) (Y X) h).re
  let d := (1 - 1 / 3 : ℝ) * Real.log 2
  have hl : 0 < l := hℓ
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hYR : 0 < (Y X : ℝ) := Nat.cast_pos.mpr hY
  have hdiag' : R 0 ≤ (d + ε / 4) * ((Y X : ℝ) * l) :=
    (div_le_iff₀ (mul_pos hYR hlR)).mp hdiag.le
  let A := κ * (Y X : ℝ) * (2 * C₂)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hκ hYR.le) (mul_nonneg (by norm_num) C₂_nonneg)
  have hOff (ν : ℕ) (hν : ν ∈ S) (μ : ℕ) (hμ : μ ∈ S.erase ν) :
      R (Nat.dist (2^ν) (2^μ)) ≤ A * localMass (Nat.dist (2^ν) (2^μ)) +
        (ε / 2) * (Y X : ℝ) := by
    obtain ⟨hν₁, hν₂⟩ := mem_Icc.mp hν
    obtain ⟨hne, hμS⟩ := mem_erase.mp hμ
    obtain ⟨hμ₁, hμ₂⟩ := mem_Icc.mp hμS
    let h := Nat.dist (2^ν) (2^μ)
    have hh : 0 < h := dist_two_pow_pos hne.symm
    have hhl : h ≤ 2^l := dist_two_pow_le hν₂ hμ₂
    have he : Even h := dist_two_pow_even hν₁ hμ₁
    have hs : (h : ℝ) ≤ δ * Y X := hshift h hhl
    have hlt : h < Y X := Nat.cast_lt.mp (hs.trans_lt (mul_lt_of_lt_one_left hYR hδ₁))
    have hw := hweighted h hh hlt he
    have hc := (abs_le.mp (hcent h hh hhl he)).2
    have hsS := mul_le_mul_of_nonneg_right hs (series_nonneg h)
    have hb : R h ≤ κ * (Y X : ℝ) * series h + (ε / 2) * (Y X : ℝ) := by
      dsimp [R, κ]
      nlinarith only [hw, hc, hsS, hpower]
    unfold series at hb
    rw [if_pos ⟨hh, he⟩] at hb
    change R h ≤ A * localMass h + _
    simpa only [A, mul_assoc] using hb
  have hDiagSum : (∑ _ν ∈ S, R 0) ≤ (l : ℝ)^2 * (d + ε / 4) * Y X := calc
    _ = (l : ℝ) * R 0 := by simp [S, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (l : ℝ) * ((d + ε / 4) * ((Y X : ℝ) * l)) :=
      mul_le_mul_of_nonneg_left hdiag' hlR.le
    _ = _ := by ring
  have hOffSum : (∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2^ν) (2^μ))) ≤
      (l : ℝ)^2 * (κ * K + ε / 2) * (Y X : ℝ) := by
    let c := (ε / 2) * (Y X : ℝ)
    have hc : 0 ≤ c := mul_nonneg (by positivity) hYR.le
    have hC : (∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c) ≤ (l : ℝ)^2 * c := calc
      _ ≤ ∑ ν ∈ S, ∑ _μ ∈ S, c :=
        sum_le_sum fun ν _ => sum_le_sum_of_subset_of_nonneg (erase_subset ν S) (fun _ _ _ => hc)
      _ = _ := by simp [S, Nat.card_Icc, nsmul_eq_mul]; ring
    calc
      _ ≤ ∑ ν ∈ S, ∑ μ ∈ S.erase ν, (A * localMass (Nat.dist (2^ν) (2^μ)) + c) :=
        sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hOff ν hν μ hμ
      _ = A * (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2^ν) (2^μ))) +
          ∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c := by
        simp only [sum_add_distrib, mul_sum]
      _ ≤ A * ((l : ℝ)^2 * sigma) + (l : ℝ)^2 * c :=
        add_le_add (mul_le_mul_of_nonneg_left (lk_order_average_of hsum l hl) hA) hC
      _ = _ := by unfold A K c; ring
  have hSplit : (l : ℝ)^2 * pairEnergy X =
      (∑ _ν ∈ S, R 0) + ∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2^ν) (2^μ)) := by
    have hEq := lk_pair_identity_of X
    change (l : ℝ)^2 * pairEnergy X = ∑ ν ∈ S, ∑ μ ∈ S, R (Nat.dist (2^ν) (2^μ)) at hEq
    rw [hEq, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [add_comm, ← sum_erase_add _ _ hν]
    simp
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hlR)).mp
  rw [hSplit]
  calc
    _ ≤ (l : ℝ)^2 * (d + ε / 4) * Y X + (l : ℝ)^2 * (κ * K + ε / 2) * Y X :=
      add_le_add hDiagSum hOffSum
    _ = (l : ℝ)^2 * (((d + ε / 4) + (κ * K + ε / 2)) * (Y X : ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ hYR.le) (sq_nonneg _)
      rw [show pairConstant = d + (Cs - 1) * K by unfold pairConstant d K; ring]
      dsimp [κ]
      nlinarith only [hδK]

end
end Goldbach
