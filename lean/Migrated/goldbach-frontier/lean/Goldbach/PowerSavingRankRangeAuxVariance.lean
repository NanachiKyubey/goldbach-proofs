import Goldbach.PowerSavingRankRangeAuxCharacter
import Goldbach.ProgressionAuxVariance
import Goldbach.ProgressionAuxWeights
import Goldbach.ModelCountAux1

/-! Pass from character variance to the variance centered at the actual unit-density mass. -/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

private lemma class_error_real {d : ℕ} (hi h s : ℕ) (z : ZMod d) :
    let W := clippedWindow hi h s
    let T := W.filter (fun n : ℕ => (n : ZMod d) = z)
    clippedClassError hi h s z =
      ((Progression.residueMass d W z - if IsUnit z then Progression.rowScale d * (T.card : ℝ)
        else 0 : ℝ) : ℂ) := by
  dsimp only
  let T := (clippedWindow hi h s).filter (fun n : ℕ => (n : ZMod d) = z)
  unfold clippedClassError
  rw [sum_sub_distrib, Complex.ofReal_sub]
  congr 1
  · simp only [Progression.residueMass, Complex.ofReal_sum, vM]
  · have hterm : ∀ n ∈ T, unitDensity d n = if IsUnit z then (d : ℂ) / d.totient else 0 := by
      intro n hn
      have hcop : n.Coprime d ↔ IsUnit z := by
        rw [← ZMod.isUnit_iff_coprime, (mem_filter.mp hn).2]
      simp only [unitDensity, hcop]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    split_ifs <;> simp [T, Progression.rowScale, mul_comm]

private lemma unit_class_sq_le {X d h s : ℕ} [NeZero d] (hdX : d ≤ X) {z : ZMod d}
    (hz : IsUnit z) :
    ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (Progression.residueError d (clippedWindow (Y X) h s) (clippedWindow (Y X) h s).card z) ^ 2 +
        18 * L X ^ 2 := by
  let lo := min (Y X) (s - h)
  let hi := min (Y X) s
  let W := clippedWindow (Y X) h s
  let T := W.filter (fun n : ℕ => (n : ZMod d) = z)
  let err := Progression.residueError d W W.card z
  let correction := (W.card : ℝ) / d.totient - Progression.rowScale d * (T.card : ℝ)
  have hlo : lo ≤ hi := min_le_min le_rfl (Nat.sub_le _ _)
  have hT : T = (Ioc lo hi).filter (fun n => n ≡ z.val [MOD d]) := by
    ext n
    change n ∈ (Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = z) ↔ _
    simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hcount : |(T.card : ℝ) - ((hi : ℝ) - lo) / d| ≤ 1 := by
    rw [hT]
    exact ModelCount.card_modEq_Ioc_sub_abs_le lo hi d z.val (NeZero.pos d) hlo
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    refine (Progression.rowScale_le d (NeZero.pos d)).trans ?_
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d : ℝ))
      (show (d : ℝ) ≤ 2 * x X by unfold x; exact_mod_cast (show d ≤ 2 * X by omega))
    unfold L
    linarith only [hlog]
  have hlength : (W.card : ℝ) = (hi : ℝ) - lo := by
    change ((Ioc lo hi).card : ℝ) = _
    rw [Nat.card_Ioc, Nat.cast_sub hlo]
  have hcorrection : |correction| ≤ 3 * L X := by
    have hrewrite : correction = -Progression.rowScale d * ((T.card : ℝ) - ((hi : ℝ) - lo) / d) := by
      have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hφ : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      dsimp only [correction]
      rw [hlength, Progression.rowScale]
      field_simp
      ring
    rw [hrewrite, abs_mul, abs_neg, abs_of_nonneg (Progression.rowScale_nonneg d)]
    exact (mul_le_of_le_one_right (Progression.rowScale_nonneg d) hcount).trans hscale
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcorrection 2
  rw [sq_abs] at hsq
  calc
    _ = (err + correction) ^ 2 := by
      rw [class_error_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [err, correction, Progression.residueError]
      simp only [if_pos hz]
      ring
    _ ≤ 2 * (err ^ 2 + correction ^ 2) := by nlinarith only [sq_nonneg (err - correction)]
    _ ≤ 2 * err ^ 2 + 18 * L X ^ 2 := by nlinarith only [hsq]

private lemma nonunit_sq_le {X d h s : ℕ} [NeZero d] (hX : 3 ≤ X) (hdX : d ≤ X) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
      ‖clippedClassError (Y X) h s z‖ ^ 2 ≤ 4 * L X ^ 4 := by
  let W := clippedWindow (Y X) h s
  let N := (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z)
  have hsum : (∑ z ∈ N, Progression.residueMass d W z) =
      ∑ n ∈ W.filter (fun n => ¬ n.Coprime d), ArithmeticFunction.vonMangoldt n := by
    unfold Progression.residueMass
    rw [sum_fiberwise_eq_sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp [N, ZMod.isUnit_iff_coprime]
  have hmass : ∑ z ∈ N, Progression.residueMass d W z ≤ 2 * L X ^ 2 := by
    have hsub : W.filter (fun n => ¬ n.Coprime d) ⊆ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) := by
      intro n hn
      obtain ⟨hnW, hnc⟩ := mem_filter.mp hn
      have hmem : min (Y X) (s - h) < n ∧ n ≤ min (Y X) s := mem_Ioc.mp hnW
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmem.2.trans (min_le_left _ _)⟩, hnc⟩
    have hlogd : Real.log (d : ℝ) ≤ L X := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d : ℝ))
        (show (d : ℝ) ≤ 2 * x X by unfold x; exact_mod_cast (show d ≤ 2 * X by omega))
      unfold L
      linarith only [hlog]
    have hY : 0 < Y X := by unfold Y; omega
    have hlogY : (Nat.log 2 (Y X) : ℝ) ≤ 2 * L X := by
      have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hnat := natLog_two_mul_log_two_le (Y X) hY
      rw [PowerSavingGap.cast_Y] at hnat
      have hhalf := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 (Y X)))
      unfold L
      linarith only [hnat, hhalf]
    rw [hsum]
    calc
      _ ≤ ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (Nat.log 2 (Y X) : ℝ) * Real.log (d : ℝ) := vonMangoldt_noncoprime_le d (Y X) (NeZero.pos d)
      _ ≤ (2 * L X) * L X := mul_le_mul hlogY hlogd (Real.log_natCast_nonneg _)
        (by linarith only [PowerSavingGap.one_le_L X])
      _ = _ := by ring
  have hnonneg (z : ZMod d) : 0 ≤ Progression.residueMass d W z :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  change ∑ z ∈ N, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤ _
  calc
    _ = ∑ z ∈ N, (Progression.residueMass d W z) ^ 2 := by
      refine sum_congr rfl fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [class_error_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, if_neg hz', sub_zero]
    _ ≤ (∑ z ∈ N, Progression.residueMass d W z) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun z _ => hnonneg z
    _ ≤ (2 * L X ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun z _ => hnonneg z) hmass 2
    _ = _ := by ring

private lemma classes_le_unit {X d h s : ℕ} [NeZero d] (hX : 3 ≤ X) (hdX : d ≤ X) :
    ∑ z : ZMod d, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (Progression.residueError d (clippedWindow (Y X) h s) (clippedWindow (Y X) h s).card z) ^ 2) +
        22 * (d : ℝ) * L X ^ 4 := by
  let U := (univ : Finset (ZMod d)).filter IsUnit
  let W := clippedWindow (Y X) h s
  let E (z : ZMod d) := (Progression.residueError d W W.card z) ^ 2
  have hcard : (U.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr
    ((card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card]))
  have hunit : ∑ z ∈ U, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
      2 * (∑ z ∈ U, E z) + 18 * (d : ℝ) * L X ^ 2 := by
    calc
      _ ≤ ∑ z ∈ U, (2 * E z + 18 * L X ^ 2) := sum_le_sum fun _ hz =>
        unit_class_sq_le hdX (mem_filter.mp hz).2
      _ = 2 * (∑ z ∈ U, E z) + (U.card : ℝ) * (18 * L X ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 18 * L X ^ 2)
        linarith only [h]
  have hL : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ (PowerSavingGap.one_le_L X) (by norm_num)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (NeZero.pos d)
  have hcost₁ := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 18 * (d : ℝ))
  have hcost₂ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4 * L X ^ 4)
  rw [← sum_filter_add_sum_filter_not (univ : Finset (ZMod d)) IsUnit]
  exact (add_le_add hunit (nonunit_sq_le hX hdX)).trans (by linarith only [hcost₁, hcost₂])

/-- The sum over clipped starts and all residue classes, including the nonunit mass. -/
lemma clipped_variance_bound (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d], 3 ≤ X → d ≤ h → 1 ≤ h → h ≤ X →
      ∑ s ∈ range (h + Y X), ∑ z : ZMod d, ‖clippedClassError (Y X) h s z‖ ^ 2 ≤
        C * x X * h * L X ^ 4 := by
  obtain ⟨C, hC, hchar⟩ := clipped_character_bound H
  refine ⟨2 * C + 66, by positivity, ?_⟩
  intro X d h _ hX hd hh₁ hhX
  let U := (univ : Finset (ZMod d)).filter IsUnit
  let W (s : ℕ) := clippedWindow (Y X) h s
  let E (s : ℕ) := ∑ z ∈ U, (Progression.residueError d (W s) (W s).card z) ^ 2
  have hunit : (∑ s ∈ range (h + Y X), E s) ≤ C * x X * h * L X ^ 4 := by
    have htot : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    have hcharacterCard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    apply le_of_mul_le_mul_left _ htot
    rw [mul_sum]
    simp_rw [E, U, Progression.residue_error_parseval]
    rw [sum_comm]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ d, C * x X * h * L X ^ 4 :=
        sum_le_sum fun χ _ => hchar X d h χ hX hd hh₁ hhX
      _ = _ := by rw [sum_const, card_univ, hcharacterCard, nsmul_eq_mul]
  have hstarts : ((h + Y X : ℕ) : ℝ) ≤ 3 * x X := by
    have hy : Y X = 2 * X := rfl
    unfold x
    exact_mod_cast (show h + Y X ≤ 3 * X by omega)
  have hcost : ((h + Y X : ℕ) : ℝ) * (22 * (d : ℝ) * L X ^ 4) ≤ 66 * x X * h * L X ^ 4 := by
    have hdr : (d : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hd
    calc
      _ ≤ (3 * x X) * (22 * (h : ℝ) * L X ^ 4) := by
        gcongr
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg X)
      _ = _ := by ring
  calc
    _ ≤ ∑ s ∈ range (h + Y X), (2 * E s + 22 * (d : ℝ) * L X ^ 4) :=
      sum_le_sum fun _ _ => classes_le_unit hX (hd.trans hhX)
    _ = 2 * (∑ s ∈ range (h + Y X), E s) + ((h + Y X : ℕ) : ℝ) * (22 * (d : ℝ) * L X ^ 4) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have hunit' := mul_le_mul_of_nonneg_left hunit (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hunit', hcost]

end
end Goldbach.PowerSavingRankRange
