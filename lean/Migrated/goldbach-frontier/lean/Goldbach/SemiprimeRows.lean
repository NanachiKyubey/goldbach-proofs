import Goldbach.SemiprimeRectangles
import Goldbach.SemiprimeModes
import Goldbach.PowerSavingRowsAuxMean
import Goldbach.PowerSavingShellAuxArc

/-! Schur on a rectangle whose rows are below the threshold. -/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section

lemma targets_support {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hA : spTargets X p A) :
    Aℤ A ⊆ Icc (X : ℤ) (D X) := by
  intro j hj
  obtain ⟨n, hn, rfl⟩ := mem_map.mp hj
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hA.1 hn)
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · change (X : ℤ) ≤ (n : ℤ)
    exact_mod_cast hlo
  · change (n : ℤ) ≤ ((Y X : ℕ) : ℤ)
    exact_mod_cast hhi

lemma targets_support_nonneg {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hA : spTargets X p A) :
    Aℤ A ⊆ Icc 0 (D X) :=
  (targets_support hA).trans (Icc_subset_Icc_left (Int.natCast_nonneg _))

private lemma grid_no_wrap {X M N : ℕ} (hX : 3 ≤ X) (hprod : M * N ≤ X) :
    D X + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ (X : ℤ) := by exact_mod_cast hprod
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold D Y P
  push_cast
  nlinarith only [hMN, hX₁, mul_nonneg (Int.natCast_nonneg X) (sub_nonneg.mpr hX₁)]

theorem bad_rectangle {X : ℕ} {p : SemiprimeParams} {A E : Finset ℕ} {b : ℕ × ℕ}
    (hX : 3 ≤ X) (hZ : 16 * (semiprimeZ p.γ X : ℝ) ^ 2 ≤ x X)
    (hA : spTargets X p A) (hb : b ∈ spRects X p.γ) (hE : E ⊆ srSpec X A)
    (hrow : ∀ k ∈ E, srRow X A b k ≤ spHeight X p A b.2) :
    gridMean (P X) E (spRect X p.γ b) ≤ 576 * x X * spV X p * L X ^ 6 / srEta X ^ 2 := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hL : 0 < L X := zero_lt_one.trans_le (SieveRangePieces.one_le_L hX)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hv : 0 < spV X p := Real.rpow_pos_of_pos hx _
  have hm := target_card_pos hX hA
  have hAne : (Aℤ A).Nonempty := by
    apply card_pos.mp
    simpa only [Aℤ, card_map] using (Nat.cast_pos.mp hm)
  have hgrid : E ⊆ range (P X) := hE.trans (filter_subset _ _)
  have hspec : ∀ k ∈ E, srEta X * ((Aℤ A).card : ℝ) ≤ ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k hk
    simpa only [Aℤ, card_map, m] using (mem_filter.mp (hE hk)).2
  obtain ⟨hM, hN, hprod, _, _⟩ := rectangle_lengths hZ hb
  have hprod₁ := hprod.trans (Nat.div_le_self X 2)
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hprod₁
  obtain ⟨cut, hexpand, hcoeff, hsum⟩ := rectangle_modes hX (by omega : 1 ≤ b.1) hN
  let T := rectanglePiece X p.γ b cut
  let U (j : ℕ) := bilinSum (T.a j) (T.b j) b.1 b.2
  let bound : ℝ := 16 * x X * spV X p * L X ^ 4 / srEta X ^ 2
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hmode (j : ℕ) : gridMean (P X) E (U j) ≤ bound := by
    have hs := weighted_schur (Aℤ A) (D X) (P X) b.1 b.2
      (targets_support_nonneg hA) (grid_no_wrap hX hprod₁) hM hN E hgrid
      (srEta X) (spHeight X p A b.2) hη (by unfold spHeight; positivity) hAne hspec hrow
      (T.a j) (T.b j) (2 * L X) (L X) (fun k => (hcoeff j k).1) (fun k => (hcoeff j k).2)
    calc
      _ ≤ (4 * (b.1 : ℝ) * (2 * L X) ^ 2 * L X ^ 2 * (P X : ℝ) * spHeight X p A b.2 /
          (srEta X * m A) ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Aℤ, card_map, m, U, gridPoint] using hs
      _ = 16 * ((b.1 : ℝ) * (b.2 : ℝ)) * spV X p * L X ^ 4 / srEta X ^ 2 := by
        rw [spHeight]
        field_simp [hP.ne', hη.ne', hm.ne']
        <;> ring
      _ ≤ _ := by dsimp only [bound]; gcongr
  have hweight (j : ℕ) (hj : j ∈ range (U_N b.2)) : 0 ≤ modeWeight b.2 j :=
    (mode_pos _ _ (mem_range.mp hj)).le
  have hNprod : b.2 ≤ b.1 * b.2 := by
    simpa only [one_mul] using (Nat.mul_le_mul_right b.2 (show 1 ≤ b.1 by omega))
  have hNX := hNprod.trans hprod
  have hlog : 1 + Real.log (U_N b.2) ≤ L X := by
    refine PowerSavingShell.one_add_log_le_L (by unfold U_N; omega) ?_
    unfold x
    exact_mod_cast (show U_N b.2 ≤ 2 * X by unfold U_N; omega)
  have hrect : spRect X p.γ b = T.val := funext hexpand
  rw [hrect]
  calc
    _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound :=
      Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ U bound hweight (fun j _ => hmode j)
    _ ≤ (6 * L X) ^ 2 * bound := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg hweight) (hsum.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) 2) hbound
    _ = _ := by dsimp only [bound]; ring

end

end Goldbach.Semiprime
