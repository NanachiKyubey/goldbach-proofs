import Goldbach.DoubleSieve6Variance
import Batteries.Tactic.OpenPrivate

/-! Transfer ordinary character windows to the exact DS6 step transform,
including optional squarefree deletion with the same profile. -/

namespace Goldbach.DS6

open Finset DS5Variance DSBox DsV
open scoped Classical

noncomputable section

open private deletedAtoms gridMean_mul_block_le from Goldbach.DoubleSieve5VarianceAuxDeletion

/-- The character-window input measures the principal discrepancy against
the same continuous profile used for the step transform. -/
def CharacterWindows (R ρ : DSWeight) (t : ℝ) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ sr2Eventually fun X =>
    ∀ (d h : ℕ) [NeZero d], d ≤ X → 1 ≤ h → h ≤ X → ∀ χ : DirichletCharacter ℂ d,
      ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
        ((R X n : ℂ) * χ (n : ZMod d) - (if χ = 1 then (ρ X n : ℂ) else 0))‖ ^ 2 ≤
        C * L X ^ (K + 2) * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / x X ^ t else 0))

theorem stepVariance_of_common_windows {R ρ : DSWeight} {B t : ℝ} (hB : 0 < B) (ht : t ≤ 1)
    (hWindows : CharacterWindows R ρ t) (hProfile : DS5Plan.ProfileRegular ρ)
    (hAtomic : sr2Eventually fun X =>
      (∀ n, |R X n| ≤ B * L X) ∧
      (∀ n, R X n ≠ 0 → 0 < n ∧ n ≤ Y X ∧
        ∀ p : ℕ, p.Prime → p ∣ n → x X ^ t ≤ (p : ℝ)) ∧
      (∀ n, n ∉ Icc 1 (Y X) → ρ X n = 0)) :
    StepVariance (DS5Plan.step R ρ) t := by
  obtain ⟨C, K, hC, Xw, _, hw⟩ := hWindows
  obtain ⟨Cρ, hCρ, Xρ, _, hρ⟩ := hProfile
  obtain ⟨Xa, _, ha⟩ := hAtomic
  refine ⟨Ds3V.CT C Cρ (2 * B), K + 3, by unfold Ds3V.CT; positivity,
    max 16 (max Xw (max Xa Xρ)), by omega, ?_⟩
  intro X hX d H hd hH hdH
  simp only [max_le_iff] at hX
  obtain ⟨h16, hwX, haX, hρX⟩ := hX
  let _ : NeZero d := ⟨by omega⟩
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hZ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) t
  have hZX : x X ^ t ≤ x X := (Real.rpow_le_rpow_of_exponent_le hx ht).trans_eq (Real.rpow_one _)
  obtain ⟨hAtom, hSupp, hρz⟩ := ha X haX
  obtain ⟨hρb, hρv⟩ := hρ X hρX
  refine step_variance_of_character_windows h16 hd hH hdH hC hZ hZX hAtom hSupp ?_ hρv ?_
  · intro n
    by_cases hn : n ∈ Icc 1 (Y X)
    · obtain ⟨h0, h1⟩ := hρb n hn
      rwa [abs_of_nonneg h0]
    · simp [hρz n hn, hCρ.le]
  · exact hw X hwX d (d * H) ((Nat.le_mul_of_pos_right _ hH).trans hdH) (Nat.mul_pos hd hH) hdH

/-- The squarefree gate changes only the atomic sequence. Its global energy
is charged to the (H^2/X^t) remainder of the step variance. -/
theorem squarefree_stepVariance {R ρ : DSWeight} {B t : ℝ} (hB : 0 < B)
    (hAtomic : sr2Eventually fun X =>
      (∀ n ∈ Icc 1 (Y X), |R X n| ≤ B * L X) ∧
      (∀ n ∈ Icc 1 (Y X), R X n ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ n → x X ^ t ≤ (p : ℝ)))
    (hV : StepVariance (DS5Plan.step R ρ) t) :
    StepVariance (DS5Plan.step (fun X n => if Squarefree n then R X n else 0) ρ) t := by
  obtain ⟨C, K, hC, X₀, hX₀, hV⟩ := hV
  obtain ⟨Xa, hXa, hA⟩ := hAtomic
  let Cdel := 4 * B ^ 2
  refine ⟨2 * C + 2 * Cdel, K + 2, by positivity, max Xa X₀, by omega, ?_⟩
  intro X hX d H hd hH hspan
  have hX' : 3 ≤ X := hXa.trans ((le_max_left ..).trans hX)
  obtain ⟨hSize, hRough⟩ := hA X ((le_max_left ..).trans hX)
  let D := dsWhat (deletedAtoms R) X
  let U := DS5Plan.step R ρ X d
  let S := DS5Plan.step (fun X n => if Squarefree n then R X n else 0) ρ X d
  let A (α : ℝ) := negativeBlock H ((d : ℝ) * α)
  have he (α : ℝ) : S α = U α - D α := by
    unfold S U D DS5Plan.step dsWhat expSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [dsWC, deletedAtoms]
    split_ifs <;> push_cast <;> ring
  have hdis : (fun α => S α * A α) = fun α => U α * A α + (-D α) * A α := by
    funext α
    rw [he]
    ring
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hZ := Real.rpow_pos_of_pos hx t
  have hL := DSBox.one_le_L X (by omega)
  let M := (H : ℝ) + (H : ℝ) ^ 2 / (x X ^ t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hKV : L X ^ K ≤ L X ^ (K + 2) := pow_le_pow_right₀ hL (by omega)
  have hKD : L X ^ 2 ≤ L X ^ (K + 2) := pow_le_pow_right₀ hL (by omega)
  have hU : gridMean (P X) (grid (P X)) (fun α => U α * A α) ≤ C * x X * L X ^ (K + 2) * M := by
    refine (hV X ((le_max_right ..).trans hX) d H hd hH hspan).trans ?_
    gcongr
  have hE : gridMean (P X) (grid (P X)) D ≤ Cdel * x X * L X ^ 2 / (x X ^ t) := by
    let T := (Icc 1 (Y X)).filter (DS5Plan.squareful X t)
    refine (DS5Pieces.gridMean_of_coefficient_support X (deletedAtoms R) T (filter_subset _ _)
      (B := B * L X) ?_ ?_).trans ?_
    · intro n hn hT
      by_contra hz
      have hnSF : ¬Squarefree n := by intro h; exact hz (if_pos h)
      have hR : R X n ≠ 0 := by simpa [deletedAtoms, hnSF] using hz
      obtain ⟨p, hp, hpd⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
        by_contra! h
        exact hnSF (Nat.squarefree_iff_prime_squarefree.mpr h)
      have hpn := dvd_trans (dvd_mul_right p p) hpd
      exact hT (mem_filter.mpr ⟨hn, p,
        Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := (mem_Icc.mp hn).1; omega⟩,
        hRough n hn hR p hp hpn, by simpa [pow_two] using hpd⟩)
    · intro n hn
      by_cases hs : Squarefree n
      · simpa [deletedAtoms, hs] using mul_nonneg hB.le (zero_le_one.trans hL)
      · simpa [deletedAtoms, hs] using hSize n ((filter_subset _ _) hn)
    · refine (mul_le_mul_of_nonneg_right (DS5Pieces.squareful_card_le hX' t) (sq_nonneg _)).trans_eq ?_
      dsimp [Cdel]
      rw [Real.rpow_sub hx, Real.rpow_one]
      ring
  have hD : gridMean (P X) (grid (P X)) (fun α => (-D α) * A α) ≤ Cdel * x X * L X ^ (K + 2) * M := by
    have hCdel : 0 ≤ Cdel := by dsimp [Cdel]; positivity
    have hh : (H : ℝ) ^ 2 / (x X ^ t) ≤ M := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ (H : ℝ) ^ 2 * gridMean (P X) (grid (P X)) D := gridMean_mul_block_le X d H D
      _ ≤ (H : ℝ) ^ 2 * (Cdel * x X * L X ^ 2 / (x X ^ t)) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = Cdel * x X * L X ^ 2 * ((H : ℝ) ^ 2 / (x X ^ t)) := by ring
      _ ≤ _ := by gcongr
  change gridMean (P X) (grid (P X)) (fun α => S α * A α) ≤ _
  rw [hdis]
  refine (Ds3V.gridMean_add_le _ _ _ _).trans ?_
  calc
    _ ≤ 2 * (C * x X * L X ^ (K + 2) * M) + 2 * (Cdel * x X * L X ^ (K + 2) * M) := by gcongr
    _ = _ := by dsimp [M]; ring

end

end Goldbach.DS6
