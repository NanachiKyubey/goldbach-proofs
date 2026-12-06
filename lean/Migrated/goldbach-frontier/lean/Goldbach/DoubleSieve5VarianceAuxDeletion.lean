import Goldbach.DoubleSieve5VarianceAuxComb
import Goldbach.DoubleSieve5ProfilesAuxAtoms
import Goldbach.DoubleSieve5PiecesSquareful
import Goldbach.DoubleSieve3Variance

/-! A full-grid squarefree deletion bound, applied after the character estimates. -/

namespace Goldbach.DS5Variance

open Finset DS5Plan DS5Profile
open scoped Classical

noncomputable section

private def deletedAtoms (R : DSWeight) : DSWeight := fun X n => if Squarefree n then 0 else R X n

private theorem deletion_supported {g : Layout} {τ : Table} {neg : Bool} {w : DSWeight} {X n : ℕ}
    (hX : 3 ≤ X) (ht : 0 ≤ g.cutoff)
    (hn : deletedAtoms (positiveUndeleted neg g τ w) X n ≠ 0) : squareful X g.cutoff n := by
  have hns : ¬ Squarefree n := by
    intro h; exact hn (if_pos h)
  have hn₀ : positiveUndeleted neg g τ w X n ≠ 0 := by simpa [deletedAtoms, hns] using hn
  have ⟨_, hpos, hrough⟩ := positiveUndeleted_rough hn₀
  obtain ⟨p, hp, hpd⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
    by_contra! h
    exact hns (Nat.squarefree_iff_prime_squarefree.mpr h)
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpd
  have hZ : x X ^ g.cutoff ≤ (p : ℝ) := by
    have hxY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg X) hxY ht).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hrough p hp hpn)))
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩, hZ, by simpa [pow_two] using hpd⟩

private theorem deletion_energy {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1) {X : ℕ} (hX : 3 ≤ X)
    (ht : 0 ≤ g.cutoff) :
    gridMean (P X) (grid (P X)) (dsWhat (deletedAtoms (positiveUndeleted neg g τ w)) X) ≤
      (4 * (600000 : ℝ) ^ 2) * x X * L X ^ 2 / (x X ^ g.cutoff) := by
  let S := (Icc 1 (Y X)).filter (squareful X g.cutoff)
  have hE := DS5Pieces.gridMean_of_coefficient_support X (deletedAtoms (positiveUndeleted neg g τ w))
    S (filter_subset _ _) (B := 600000 * L X)
    (fun n hn ho => by
      by_contra hz
      exact ho (mem_filter.mpr ⟨hn, deletion_supported hX ht hz⟩))
    (fun n _ => by
      by_cases hs : Squarefree n
      · simpa [deletedAtoms, hs] using (show 0 ≤ (600000 : ℝ) * L X from by
          exact mul_nonneg (by norm_num) (zero_le_one.trans (PowerSavingGap.one_le_L X)))
      · simpa [deletedAtoms, hs] using positiveUndeleted_abs_le hτ neg hw (by omega : 1 ≤ X) n)
  refine hE.trans ((mul_le_mul_of_nonneg_right (DS5Pieces.squareful_card_le hX g.cutoff) (sq_nonneg _)).trans_eq ?_)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_sub hx, Real.rpow_one]
  ring

private theorem gridMean_mul_block_le (X d H : ℕ) (F : ℝ → ℂ) :
    gridMean (P X) (grid (P X)) (fun α => (-F α) * negativeBlock H ((d : ℝ) * α)) ≤
      (H : ℝ) ^ 2 * gridMean (P X) (grid (P X)) F := by
  rw [gridMean, gridMean, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun k _ => ?_
  have hb (y : ℝ) : ‖negativeBlock H y‖ ≤ H := by
    unfold negativeBlock
    exact (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e, nsmul_eq_mul])
  rw [norm_mul, norm_neg, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _) (sq_nonneg _)

/-- Removing rough squareful outputs preserves the DS5 step variance. It changes
only the atomic part and leaves the principal-character centering unchanged. -/
theorem stepVariance_squarefree {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    (ht : 0 ≤ g.cutoff) {w ρ : DSWeight} (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1)
    (hV : StepVariance (step (positiveUndeleted neg g τ w) ρ) g.cutoff) :
    StepVariance (step (positiveWeight neg g τ w) ρ) g.cutoff := by
  obtain ⟨C, K, hC, X₀, hX₀, hV⟩ := hV
  let B := 4 * (600000 : ℝ) ^ 2
  refine ⟨2 * C + 2 * B, K + 2, by positivity, max 3 X₀, by omega, ?_⟩
  intro X hX d H hd hH hspan
  have hX' : 3 ≤ X := (le_max_left ..).trans hX
  let R := positiveUndeleted neg g τ w
  let D := dsWhat (deletedAtoms R) X
  let U := step R ρ X d
  let S := step (positiveWeight neg g τ w) ρ X d
  let A (α : ℝ) := negativeBlock H ((d : ℝ) * α)
  have he (α : ℝ) : S α = U α - D α := by
    unfold S U D step dsWhat expSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [dsWC]
    unfold positiveWeight deletedAtoms R
    split_ifs <;> push_cast <;> ring
  have hdis : (fun α => S α * A α) = fun α => U α * A α + (-D α) * A α := by
    funext α
    rw [he]
    ring
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hZ := Real.rpow_pos_of_pos hx g.cutoff
  have hL := DSBox.one_le_L X (by omega)
  let M := (H : ℝ) + (H : ℝ) ^ 2 / (x X ^ g.cutoff)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hKV : L X ^ K ≤ L X ^ (K + 2) := pow_le_pow_right₀ hL (by omega)
  have hKD : L X ^ 2 ≤ L X ^ (K + 2) := pow_le_pow_right₀ hL (by omega)
  have hU : gridMean (P X) (grid (P X)) (fun α => U α * A α) ≤ C * x X * L X ^ (K + 2) * M := by
    refine (hV X ((le_max_right ..).trans hX) d H hd hH hspan).trans ?_
    gcongr
  have hD : gridMean (P X) (grid (P X)) (fun α => (-D α) * A α) ≤ B * x X * L X ^ (K + 2) * M := by
    have hE := deletion_energy hτ neg hw hX' ht
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hh : (H : ℝ) ^ 2 / (x X ^ g.cutoff) ≤ M := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc _ ≤ (H : ℝ) ^ 2 * gridMean (P X) (grid (P X)) D := gridMean_mul_block_le X d H D
      _ ≤ (H : ℝ) ^ 2 * (B * x X * L X ^ 2 / (x X ^ g.cutoff)) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = B * x X * L X ^ 2 * ((H : ℝ) ^ 2 / (x X ^ g.cutoff)) := by ring
      _ ≤ _ := by gcongr
  change gridMean (P X) (grid (P X)) (fun α => S α * A α) ≤ _
  rw [hdis]
  refine (Ds3V.gridMean_add_le _ _ _ _).trans ?_
  calc _ ≤ 2 * (C * x X * L X ^ (K + 2) * M) + 2 * (B * x X * L X ^ (K + 2) * M) := by gcongr
    _ = _ := by dsimp [M]; ring

end

end Goldbach.DS5Variance
