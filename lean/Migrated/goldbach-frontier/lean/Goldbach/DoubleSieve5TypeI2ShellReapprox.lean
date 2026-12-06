import Goldbach.DoubleSieve5TypeI2ShellIntegrals
import Goldbach.SieveRangeLevelsAuxArc
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open DS5Plan
open private liftedNumerator liftedNumerator_div den_dvd_of_cross_eq mul_error_le
  from Goldbach.SieveRangeLevelsAuxArc

noncomputable section

/-- A second Dirichlet approximant at the height of a wide arc. -/
theorem wide_second_arc {X : ℕ} {α : ℝ} {d : ArcData} (hX : 16 ≤ X) (hd : ArcWide X α d) :
    ∃ (d' : ArcData) (M : ℕ), Arc M α d' ∧ B X d / 8 ≤ (d'.q : ℝ) ∧
      (d'.q : ℝ) ≤ 17 * x X / B X d ∧ |d'.β| ≤ 1 / (d'.q : ℝ) ^ 2 := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith only [hx]
  obtain ⟨hBmin, hBmax⟩ := arc_height_bounds hx0 hd
  have hB : 0 < B X d := zero_lt_one.trans_le hBmin
  let H := ⌈16 * x X / B X d⌉₊
  have hH : 16 * x X / B X d ≤ (H : ℝ) := Nat.le_ceil _
  have hHpos : 0 < H := Nat.cast_pos.mp ((div_pos (by positivity) hB).trans_le hH)
  have hHB : 16 * x X ≤ (H : ℝ) * B X d := (div_le_iff₀ hB).mp hH
  have hHB' : 16 * x X ≤ ((H : ℝ) + 1) * B X d := by nlinarith only [hHB, hB.le]
  have hxH : x X / ((H : ℝ) + 1) ≤ B X d / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hHB']
  obtain ⟨s, num, γ, i, hs, hsH, hc', hγ, hα'⟩ := Exc.exists_approx α hHpos
  let d' : ArcData := ⟨s, num, γ, i⟩
  obtain ⟨hq, hqQ, _, hc, hβ, hα⟩ := hd
  have hqR : 0 < (d.q : ℝ) := Nat.cast_pos.mpr hq
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hqS : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqB : (d.q : ℝ) * B X d ≤ 3 * x X := calc
    _ ≤ Real.sqrt (x X) * (3 * Real.sqrt (x X)) :=
      mul_le_mul hqS hBmax hB.le (Real.sqrt_nonneg _)
    _ = _ := by nlinarith only [Real.sq_sqrt hx0.le]
  have hqH : (d.q : ℝ) / ((H : ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hB
    nlinarith only [hqB, hHB', hx0]
  have hsUpper : (s : ℝ) ≤ 17 * x X / B X d := by
    have hsqrt : 3 ≤ Real.sqrt (x X) := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
    have hBx : B X d ≤ x X := hBmax.trans <|
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
    have hone : 1 ≤ x X / B X d := (one_le_div hB).mpr hBx
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 16 * x X / B X d by positivity)
    change (H : ℝ) < 16 * x X / B X d + 1 at hceil
    have hsH' : (s : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hsH
    rw [mul_div_assoc] at hceil ⊢
    linarith only [hceil, hsH', hone]
  have hsError : |γ| ≤ 1 / (s : ℝ) ^ 2 := by
    refine hγ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsH).trans (by linarith)) hsR.le
  refine ⟨d', H, ⟨hs, hsH, hc', hγ, hα'⟩, ?_, hsUpper, hsError⟩
  let det : ℤ := liftedNumerator d * (s : ℤ) - liftedNumerator d' * (d.q : ℤ)
  have hdiff : (liftedNumerator d : ℝ) / d.q - (liftedNumerator d' : ℝ) / s = γ - d.β := by
    rw [liftedNumerator_div d hqR, liftedNumerator_div d' hsR]
    change (d.num : ℝ) / d.q + d.shift - ((num : ℝ) / s + i) = γ - d.β
    linarith only [hα, hα']
  have hdet : (det : ℝ) = (d.q : ℝ) * s * (γ - d.β) := by
    rw [← hdiff]
    unfold det
    push_cast
    change (liftedNumerator d : ℝ) * s - (liftedNumerator d' : ℝ) * d.q =
      (d.q : ℝ) * s * ((liftedNumerator d : ℝ) / d.q - (liftedNumerator d' : ℝ) / s)
    field_simp
  by_cases hzero : det = 0
  · have heq := sub_eq_zero.mp hzero
    have hden : d.q = s :=
      Nat.dvd_antisymm (den_dvd_of_cross_eq d d' hc heq) (den_dvd_of_cross_eq d' d hc' heq.symm)
    have herr : d.β = γ := by
      rw [hzero, Int.cast_zero, eq_comm, mul_eq_zero] at hdet
      exact (sub_eq_zero.mp (hdet.resolve_left (mul_ne_zero hqR.ne' hsR.ne'))).symm
    have hsmall : (s : ℝ) * (x X * |γ|) ≤ B X d / 16 := calc
      _ = x X * ((s : ℝ) * |γ|) := by ring
      _ ≤ x X * (1 / ((H : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_error_le hsR hγ) hx0.le
      _ = x X / ((H : ℝ) + 1) := mul_one_div _ _
      _ ≤ _ := hxH
    have hheight : B X d = (s : ℝ) + (s : ℝ) * (x X * |γ|) := by
      rw [B, hden, herr, mul_add, mul_one]
    change B X d / 8 ≤ (s : ℝ)
    linarith only [hheight, hsmall, hBmin]
  · have hsep : (1 : ℝ) ≤ |(det : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
    have hp : 0 < Real.sqrt (x X) := Real.sqrt_pos.mpr hx0
    have hw : (d.q : ℝ) * |d.β| ≤ 2 / Real.sqrt (x X) :=
      (mul_le_mul_of_nonneg_left hβ hqR.le).trans_eq (by field_simp)
    have hsum : (1 : ℝ) ≤ 2 * (s : ℝ) / Real.sqrt (x X) + (d.q : ℝ) / ((H : ℝ) + 1) := calc
      _ ≤ |(det : ℝ)| := hsep
      _ = (d.q : ℝ) * s * |γ - d.β| := by rw [hdet, abs_mul, abs_of_pos (mul_pos hqR hsR)]
      _ ≤ (d.q : ℝ) * s * (|γ| + |d.β|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hqR hsR).le
      _ = (s : ℝ) * ((d.q : ℝ) * |d.β|) + (d.q : ℝ) * ((s : ℝ) * |γ|) := by ring
      _ ≤ (s : ℝ) * (2 / Real.sqrt (x X)) + (d.q : ℝ) * (1 / ((H : ℝ) + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hw hsR.le)
          (mul_le_mul_of_nonneg_left (mul_error_le hsR hγ) hqR.le)
      _ = _ := by ring
    have hsQ : (3 : ℝ) / 4 ≤ (2 * (s : ℝ)) / Real.sqrt (x X) := by linarith only [hsum, hqH]
    rw [le_div_iff₀ (by positivity)] at hsQ
    change B X d / 8 ≤ (s : ℝ)
    linarith only [hsQ, hBmax]

end

end Goldbach.DoubleSieve5TypeI2Shell
