import Goldbach.DoubleSieve5ProfilesAuxStrips
import Goldbach.DoubleSieve5ChambersAuxAffine

/-! Relative-coordinate coarea and cutoff stability for arbitrary bounded signed scores. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Plan DS5Profile
open scoped Classical

noncomputable section

def cutSlice {k : ℕ} (s z : ℝ) : Set (Fin k → ℝ) := {x | ∀ i, z ≤ closeAt s x i}

theorem measurableSet_cutSlice {k : ℕ} (s z : ℝ) : MeasurableSet (cutSlice (k := k) s z) := by
  rw [show cutSlice (k := k) s z = ⋂ i : Fin (k + 1), {x | z ≤ closeAt s x i} by ext x; simp [cutSlice]]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (closeAt_measurable s i)

/-- A signed score's simplex density at total exponent one, with absolute cutoff `z`. -/
def relativeSlice {k : ℕ} (z : ℝ) (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x in cutSlice 1 z, F (closeAt 1 x) / ∏ i, closeAt 1 x i

private theorem closeAt_smul {k : ℕ} (s : ℝ) (x : Fin k → ℝ) (i : Fin (k + 1)) :
    closeAt s (fun j => s * x j) i = s * closeAt 1 x i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [closeAt, Fin.lastCases_last, ← mul_sum]
    ring
  · simp only [closeAt, Fin.lastCases_castSucc]

/-- When `s = log v / log X`, division by the total exponent changes the density by
`1/s` and moves only the rough cutoff. The score keeps all its relative tests. -/
theorem absoluteSlice_eq_relativeSlice {k : ℕ} {s : ℝ} (hs : 0 < s) (z : ℝ)
    (F : (Fin (k + 1) → ℝ) → ℝ) :
    (∫ x : Fin k → ℝ in cutSlice s z,
      F (fun i => closeAt s x i / s) / ∏ i, closeAt s x i) = (1 / s) * relativeSlice (z / s) F := by
  let A : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ := s • LinearMap.id
  let T : Set (Fin k → ℝ) := cutSlice 1 (z / s)
  let G (x : Fin k → ℝ) := F (fun i => closeAt s x i / s) / ∏ i, closeAt s x i
  have hdet : LinearMap.det A = s ^ k := by simp [A, LinearMap.det_smul]
  have hA : LinearMap.det A ≠ 0 := hdet ▸ (pow_pos hs _).ne'
  have h₁ (x : Fin k → ℝ) (i : Fin k) : (A x + 0) i = s * x i := by
    simp [A, Pi.smul_apply, smul_eq_mul]
  have h₂ (x : Fin k → ℝ) (i : Fin (k + 1)) : closeAt s (A x + 0) i = s * closeAt 1 x i := by
    simpa only [show (A x + 0) = fun j => s * x j from funext (h₁ x)] using closeAt_smul s x i
  have ht : (fun x => A x + 0) '' T = cutSlice s z := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      rw [h₂, mul_comm s]
      exact (div_le_iff₀ hs).mp (hy i)
    · intro hx
      let y (i : Fin k) := x i / s
      have he : A y + 0 = x := by
        funext i
        rw [h₁, mul_comm s]
        exact div_mul_cancel₀ _ hs.ne'
      refine ⟨y, (fun i => ?_), he⟩
      apply (div_le_iff₀ hs).mpr
      rw [mul_comm, ← h₂, he]
      exact hx i
  have hj (x : Fin k → ℝ) : G (A x + 0) = (1 / s ^ (k + 1)) *
      (F (closeAt 1 x) / ∏ i, closeAt 1 x i) := by
    have hfun : (fun i => closeAt s (A x + 0) i / s) = closeAt 1 x := by
      funext i
      rw [h₂, mul_comm, mul_div_cancel_right₀ _ hs.ne']
    unfold G
    rw [hfun]
    simp_rw [h₂, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  change (∫ x in cutSlice s z, G x) = _
  rw [← ht, DS5Chambers.integral_affine_image A 0 hA (measurableSet_cutSlice 1 (z / s)) G,
    hdet, abs_of_pos (pow_pos hs _)]
  simp_rw [hj, integral_const_mul]
  change s ^ k * ((1 / s ^ (k + 1)) * relativeSlice (z / s) F) = _
  rw [← mul_assoc, pow_succ]
  field_simp [hs.ne']

private theorem singleton_proper {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1)) :
    ({i} : Finset (Fin (k + 1))) ∈ properGroups := by
  simp only [properGroups, mem_filter, mem_powerset, subset_univ, true_and, singleton_nonempty]
  intro h
  have hcard := congrArg Finset.card h
  simp only [card_singleton, card_univ, Fintype.card_fin] at hcard
  omega

private theorem volume_cutSlice_diff_le {k : ℕ} (hk : 1 ≤ k) {g : Layout} (ht : 0 ≤ g.cutoff)
    {u : ℝ} (hu : g.cutoff ≤ u) :
    volume (simplexDomain g k \ cutSlice 1 u) ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2 * (u - g.cutoff))) := by
  let S (i : Fin (k + 1)) := simplexStrip g {i} g.cutoff (u - g.cutoff)
  have hsub : simplexDomain g k \ cutSlice 1 u ⊆ ⋃ i, S i := by
    intro y hy
    have hnot : ∃ i : Fin (k + 1), closeAt 1 y i < u := by
      have h := hy.2
      change ¬ ∀ i, u ≤ closeAt 1 y i at h
      push Not at h
      exact h
    obtain ⟨i, hi⟩ := hnot
    apply Set.mem_iUnion.mpr
    refine ⟨i, hy.1, ?_⟩
    rw [sum_singleton, abs_of_nonneg (sub_nonneg.mpr (hy.1 i))]
    exact sub_le_sub_right hi.le _
  have hn : 0 ≤ 2 * (u - g.cutoff) := by positivity
  calc _ ≤ volume (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑ i, volume (S i) := measure_iUnion_fintype_le volume S
    _ ≤ ∑ _ : Fin (k + 1), ENNReal.ofReal (2 * (u - g.cutoff)) := sum_le_sum fun i _ =>
      volume_simplexStrip_le ht (singleton_proper hk i) _ _
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- Absolute stability of the signed composite slice as the rough cutoff moves upward.
The proof charges singleton strips in the same simplex measure as the certificate. -/
theorem relativeSlice_cutoff_error {k : ℕ} (hk : 1 ≤ k) {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    {u B : ℝ} (hu : g.cutoff ≤ u) (hB : 0 ≤ B) {F : (Fin (k + 1) → ℝ) → ℝ}
    (hFm : Measurable F) (hF : ∀ y, |F y| ≤ B) :
    |relativeSlice u F - relativeSlice g.cutoff F| ≤
      B * 9 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (2 * (u - g.cutoff))) := by
  let D := simplexDomain g k
  let E := cutSlice (k := k) 1 u
  let K (y : Fin k → ℝ) := F (closeAt 1 y) / ∏ i, closeAt 1 y i
  have hE : E ⊆ D := fun y hy i => hu.trans (hy i)
  have hK : Measurable K := (hFm.comp (measurable_pi_iff.mpr (closeAt_measurable 1))).div
    (Finset.measurable_prod _ fun i _ => closeAt_measurable 1 i)
  have hnorm (y : Fin k → ℝ) (hy : y ∈ D) : ‖K y‖ ≤ B * 9 ^ (k + 1) := by
    have h₀ (i : Fin (k + 1)) : (0 : ℝ) < closeAt 1 y i := (by norm_num : (0 : ℝ) < 1 / 9).trans_le (ht.trans (hy i))
    have hpos : 0 < ∏ i, closeAt 1 y i := prod_pos fun i _ => h₀ i
    have hprod : (1 / 9 : ℝ) ^ (k + 1) ≤ ∏ i, closeAt 1 y i := by
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod (s := (univ : Finset (Fin (k + 1)))) (fun _ _ => by norm_num :
          (∀ _i ∈ (univ : Finset (Fin (k + 1))), (0 : ℝ) ≤ 1 / 9)) (fun i _ => ht.trans (hy i)))
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    calc _ ≤ B / (1 / 9 : ℝ) ^ (k + 1) :=
          div_le_div₀ hB (hF _) (by positivity) hprod
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; norm_num
  have hDfinite : volume D < ⊤ := (measure_mono (simplexDomain_subset_cube (by linarith) k)).trans_lt (by
    rw [volume_unitCube]; exact ENNReal.one_lt_top)
  have hInt : IntegrableOn K D := Measure.integrableOn_of_bounded hDfinite.ne hK.aestronglyMeasurable
    ((ae_restrict_iff' (simplexDomain_measurable g k)).mpr (Filter.Eventually.of_forall hnorm))
  have hdisj : Disjoint E (D \ E) := Set.disjoint_left.mpr (fun _ he hd => hd.2 he)
  have hUnion : E ∪ (D \ E) = D := Set.union_sdiff_cancel hE
  have hsplit := setIntegral_union hdisj ((simplexDomain_measurable g k).diff (measurableSet_cutSlice 1 u))
    (hInt.mono_set hE) (hInt.mono_set Set.sdiff_subset)
  rw [hUnion] at hsplit
  change |(∫ y in E, K y) - (∫ y in D, K y)| ≤ _
  rw [hsplit, show (∫ y in E, K y) - ((∫ y in E, K y) + ∫ y in D \ E, K y) =
    -(∫ y in D \ E, K y) by ring, abs_neg]
  have hv := volume_cutSlice_diff_le hk (by linarith) hu
  have hr : (volume (D \ E)).toReal ≤ ((k + 1 : ℕ) : ℝ) * (2 * (u - g.cutoff)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hfinite : volume (D \ E) < ⊤ := lt_of_le_of_lt hv ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const hfinite (fun y hy => hnorm y hy.1)
  simpa only [Real.norm_eq_abs, measureReal_def] using h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end

end Goldbach.DS5Mean
