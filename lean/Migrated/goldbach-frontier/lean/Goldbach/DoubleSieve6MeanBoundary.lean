import Goldbach.DoubleSieve6Mean
import Goldbach.DoubleSieve6ProfilesCells
import Goldbach.DoubleSieve5ProfilesAuxHalo
import Batteries.Tactic.OpenPrivate

/-! The two marked-box masses and the signed label price on the frozen type measure. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Profile
open scoped Classical

noncomputable section

open private reciprocal reciprocal_measurable reciprocal_bounds integrable_on_cube
  stripDensity stripDensity_nonneg stripDensity_integrable stripDensity_integral_le
  from Goldbach.DoubleSieve5ProfilesAuxHalo

private theorem sortedSlice_subset {g : Grid} {t : ℚ} (hg : g.Valid t) (k : ℕ) :
    sortedSlice t k ⊆ simplexDomain g.roughLayout k := by
  intro y hy
  change ∀ i, g.roughLayout.cutoff ≤ DS5Plan.closeSlice y i
  rw [Grid.roughLayout_cutoff, hg.exponent_eq]
  exact hy.2

private theorem sortedSlice_measurable (t : ℚ) (k : ℕ) : MeasurableSet (sortedSlice t k) := by
  have hM : Measurable (DS5Plan.closeSlice (k := k)) :=
    measurable_pi_iff.mpr (closeAt_measurable 1)
  exact ((monotone_measurableSet (k + 1)).preimage hM).inter (DS5Mean.measurableSet_cutSlice 1 (t : ℝ))

private def scoreDensity {k : ℕ} (t : ℚ) (F : RoughType → ℝ) : (Fin k → ℝ) → ℝ :=
  (sortedSlice t k).indicator fun y => F (.composite (k + 1) (DS5Plan.closeSlice y)) * reciprocal y

private theorem scoreDensity_integrable {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : 1 / 9 ≤ g.roughLayout.cutoff) {k : ℕ} {F : RoughType → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hF : Measurable (fun u : Fin (k + 1) → ℝ => F (.composite (k + 1) u)))
    (hCap : ∀ u : Fin (k + 1) → ℝ, |F (.composite (k + 1) u)| ≤ B) :
    Integrable (scoreDensity (k := k) t F) := by
  have hM : Measurable (DS5Plan.closeSlice (k := k)) :=
    measurable_pi_iff.mpr (closeAt_measurable 1)
  apply integrable_on_cube (C := B * 9 ^ (k + 1))
    (((hF.comp hM).mul (reciprocal_measurable k)).indicator (sortedSlice_measurable t k))
  · intro y hy
    have h := fun h => hy (simplexDomain_subset_cube (by linarith : 0 ≤ g.roughLayout.cutoff) k
      (sortedSlice_subset hg k h))
    exact Set.indicator_of_notMem h _
  · intro y
    change |(sortedSlice t k).indicator (fun y => F (.composite (k + 1) (DS5Plan.closeSlice y)) * reciprocal y) y| ≤ _
    by_cases hy : y ∈ sortedSlice t k
    · rw [Set.indicator_of_mem hy, abs_mul]
      obtain ⟨h₀, h₁⟩ := reciprocal_bounds ht (sortedSlice_subset hg k hy)
      rw [abs_of_nonneg h₀]
      exact mul_le_mul (hCap _) h₁ h₀ hB
    · rw [Set.indicator_of_notMem hy, abs_zero]
      positivity

private theorem integral_scoreDensity {k : ℕ} (t : ℚ) (F : RoughType → ℝ) :
    (∫ y : Fin k → ℝ, scoreDensity t F y) =
      ∫ y in sortedSlice t k, F (.composite (k + 1) (DS5Plan.closeSlice y)) / ∏ i, DS5Plan.closeSlice y i := by
  rw [scoreDensity, integral_indicator (sortedSlice_measurable t k)]
  simp only [reciprocal, mul_one_div]
  rfl

private theorem typeMean_scoreDensity {t : ℚ} (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7)
    (F : RoughType → ℝ) :
    typeMean t F = F .prime + ∑ j ∈ Icc 1 6, ∫ y : Fin j → ℝ, scoreDensity t F y := by
  have ht₀ : 0 < t := by linarith
  have h7 : (7 : ℚ) < 1 / t := (lt_div_iff₀ ht₀).mpr (by linarith)
  have h8 : (1 / t : ℚ) ≤ 8 := (div_le_iff₀ ht₀).mpr (by linarith)
  have hn7 : 7 < ⌈(1 / t : ℚ)⌉₊ := Nat.cast_lt.mp (h7.trans_le (Nat.le_ceil _))
  have hn8 : ⌈(1 / t : ℚ)⌉₊ ≤ 8 := Nat.ceil_le.mpr h8
  have hCeil : ⌈(1 / t : ℚ)⌉₊ - 2 = 6 := by omega
  simp only [typeMean, hCeil, integral_scoreDensity]

def boundaryBudget (g : Grid) : ℝ :=
  ∑ k ∈ Icc 1 6, (Fintype.card (g.Wall (k + 1)) : ℝ) * (9 ^ (k + 1) * (10 * ((k + 1 : ℕ) : ℝ)))

/-- Each marked cell is charged to a proper-wall strip. The total price
can be made arbitrarily small by fixing a sufficiently fine mesh. -/
theorem boundaryMean_le {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J : ℕ} (hJ : 0 < J) :
    typeMean t (boundaryScore g J) ≤ boundaryBudget g / (J : ℝ) := by
  have htR : (1 / 8 : ℝ) < (t : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (t : ℝ) := Rat.cast_lt.mpr ht
    norm_num at h ⊢
    exact h
  have htG : 1 / 9 ≤ g.roughLayout.cutoff := by
    rw [Grid.roughLayout_cutoff, hg.exponent_eq]
    linarith
  have htG₀ : 0 ≤ (g.exponent : ℝ) := by rw [hg.exponent_eq]; linarith
  rw [typeMean_scoreDensity ht ht', boundaryScore, zero_add, boundaryBudget, sum_div]
  refine sum_le_sum fun k hk => ?_
  have hk₁ : 2 ≤ k + 1 := by have := (mem_Icc.mp hk).1; omega
  let width := 5 * ((k + 1 : ℕ) : ℝ) / J
  have hw : 0 ≤ width := by dsimp [width]; positivity
  let F (p : g.Wall (k + 1)) : (Fin k → ℝ) → ℝ :=
    stripDensity g.roughLayout p.val.1 ((p.val.2 : ℝ) / g.denominator) width
  have hInt : Integrable (scoreDensity (k := k) t (boundaryScore g J)) :=
    scoreDensity_integrable hg htG (B := 1) zero_le_one (boundaryScore_measurable g J (k + 1))
      (fun u => by change |(if cellMarked g (fineCellOf J u) then (1 : ℝ) else 0)| ≤ 1
                   split_ifs <;> norm_num)
  have hF (p : g.Wall (k + 1)) : Integrable (F p) :=
    stripDensity_integrable htG p.val.1 _ _
  have hF₀ (p : g.Wall (k + 1)) (y : Fin k → ℝ) : 0 ≤ F p y :=
    stripDensity_nonneg htG p.val.1 _ _ y
  have hpt (y : Fin k → ℝ) : scoreDensity t (boundaryScore g J) y ≤ ∑ p, F p y := by
    by_cases hy : y ∈ sortedSlice t k
    · rw [scoreDensity, Set.indicator_of_mem hy]
      let u := DS5Plan.closeSlice y
      let j := fineCellOf J u
      by_cases hM : cellMarked g j
      · have hu : u ∈ closedTypes g (k + 1) := by
          refine ⟨hy.1, ?_, ?_⟩
          · exact closeAt_sum 1 y
          · rw [hg.exponent_eq]; exact hy.2
        have hCell : u ∈ enlargedCell g j := mem_enlargedCell_of_close hJ hu
          (fun i => ⟨htG₀.trans (hu.2.2 i),
            (single_le_sum (fun j _ => htG₀.trans (hu.2.2 j)) (mem_univ i)).trans_eq hu.2.1⟩)
          (fun i => by simp [sub_self, show (0 : ℝ) ≤ 2 / J by positivity])
        obtain ⟨p, hp⟩ := markedCell_strip hJ hg.denominator_pos hM hCell
        have hS : y ∈ simplexStrip g.roughLayout p.val.1 (↑p.val.2 / g.denominator) width :=
          ⟨sortedSlice_subset hg k hy, hp⟩
        have hEq : F p y = reciprocal y := Set.indicator_of_mem hS _
        simpa only [boundaryScore, show fineCellOf J (DS5Plan.closeSlice y) = j from rfl, if_pos hM,
          one_mul, ← hEq] using (single_le_sum (fun p _ => hF₀ p y) (mem_univ p))
      · simp [boundaryScore, show fineCellOf J (DS5Plan.closeSlice y) = j from rfl, hM,
          sum_nonneg (fun p _ => hF₀ p y)]
    · rw [scoreDensity, Set.indicator_of_notMem hy]
      exact sum_nonneg fun p _ => hF₀ p y
  calc
    _ ≤ ∫ y, ∑ p, F p y := integral_mono hInt (integrable_finsetSum _ (fun p _ => hF p)) hpt
    _ = ∑ p, ∫ y, F p y := integral_finsetSum _ fun p _ => hF p
    _ ≤ ∑ _p : g.Wall (k + 1), 9 ^ (k + 1) * (2 * width) := sum_le_sum fun p _ =>
      stripDensity_integral_le htG (g.wallTests_proper hk₁ p) _ _ hw
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; dsimp [width]; ring

private theorem layout_ninth {g : Grid} {t : ℚ} (hg : g.Valid t) (ht : (1 / 8 : ℚ) < t) :
    (1 / 9 : ℝ) ≤ g.roughLayout.cutoff := by
  have h : ((1 / 8 : ℚ) : ℝ) < (t : ℝ) := Rat.cast_lt.mpr ht
  rw [Grid.roughLayout_cutoff, hg.exponent_eq]
  norm_num at h
  linarith

def TypeBoundedMeasurable (F : RoughType → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 7,
    Measurable (fun u : Fin k → ℝ => F (.composite k u)) ∧
      ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B

theorem ChamberScore.typeBoundedMeasurable {g : Grid} {F : RoughType → ℝ} (hF : ChamberScore g F) :
    TypeBoundedMeasurable F := by
  obtain ⟨B, hB, _, h⟩ := hF.bounded
  exact ⟨B, hB, fun k hk => ⟨hF.measurable k, h k hk⟩⟩

theorem typeMean_smul (t : ℚ) (c : ℝ) (F : RoughType → ℝ) :
    typeMean t (fun u => c * F u) = c * typeMean t F := by
  unfold typeMean
  rw [mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_div_assoc, integral_const_mul]

private theorem TypeBoundedMeasurable.smul {F : RoughType → ℝ} (hF : TypeBoundedMeasurable F) (c : ℝ) :
    TypeBoundedMeasurable (fun u => c * F u) := by
  obtain ⟨B, hB, h⟩ := hF
  refine ⟨|c| * B, by positivity, fun k hk => ⟨measurable_const.mul (h k hk).1, fun u => ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((h k hk).2 u) (abs_nonneg _)

theorem typeMean_nonneg (t : ℚ) {F : RoughType → ℝ} (hF : ∀ u, 0 ≤ F u)
    (ht : 0 < (t : ℝ)) : 0 ≤ typeMean t F := by
  unfold typeMean
  refine add_nonneg (hF _) (sum_nonneg fun k _ => ?_)
  apply setIntegral_nonneg (sortedSlice_measurable _ _)
  intro u hu
  exact div_nonneg (hF _) (prod_nonneg fun i _ => ht.le.trans (hu.2 i))

/-- Signed changes of mean are bounded by the mean of a nonnegative
pointwise error on the chart and at the prime atom. -/
theorem typeMean_abs_sub_le {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7)
    {F G E : RoughType → ℝ}
    (hF : TypeBoundedMeasurable F) (hG : TypeBoundedMeasurable G) (hE : TypeBoundedMeasurable E)
    (hP : |F .prime - G .prime| ≤ E .prime)
    (h : ∀ k ∈ Icc 1 6, ∀ u ∈ sortedSlice t k,
      |F (.composite (k + 1) (DS5Plan.closeSlice u)) - G (.composite (k + 1) (DS5Plan.closeSlice u))| ≤
        E (.composite (k + 1) (DS5Plan.closeSlice u))) :
    |typeMean t F - typeMean t G| ≤ typeMean t E := by
  obtain ⟨Bf, hBf, hf⟩ := hF
  obtain ⟨Bg, hBg, hg'⟩ := hG
  obtain ⟨Be, hBe, he⟩ := hE
  let A (k : ℕ) (f : RoughType → ℝ) := ∫ u : Fin k → ℝ, scoreDensity t f u
  have hInt (k : ℕ) (hk : k ∈ Icc 1 6) :
      Integrable (scoreDensity (k := k) t F) ∧ Integrable (scoreDensity (k := k) t G) ∧
      Integrable (scoreDensity (k := k) t E) := by
    have hk₇ : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
    have h9 := layout_ninth hg ht
    exact ⟨scoreDensity_integrable hg h9 hBf (hf _ hk₇).1 (hf _ hk₇).2,
      scoreDensity_integrable hg h9 hBg (hg' _ hk₇).1 (hg' _ hk₇).2,
      scoreDensity_integrable hg h9 hBe (he _ hk₇).1 (he _ hk₇).2⟩
  have hbound (k : ℕ) (hk : k ∈ Icc 1 6) : |A k F - A k G| ≤ A k E := by
    obtain ⟨hFi, hGi, hEi⟩ := hInt k hk
    dsimp only [A]
    rw [← integral_sub hFi hGi]
    refine (show |(∫ u : Fin k → ℝ, (scoreDensity t F u - scoreDensity t G u))| ≤
        ∫ u, |scoreDensity t F u - scoreDensity t G u| from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u : Fin k → ℝ => scoreDensity t F u - scoreDensity t G u)).trans ?_
    refine integral_mono (hFi.sub hGi).abs hEi (fun u => ?_)
    by_cases hu : u ∈ sortedSlice t k
    · simp only [scoreDensity, Set.indicator_of_mem hu, ← sub_mul, abs_mul]
      obtain ⟨h₀, _⟩ := reciprocal_bounds (layout_ninth hg ht) (sortedSlice_subset hg k hu)
      rw [abs_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_right (h k hk u hu) h₀
    · simp [scoreDensity, hu]
  simp only [typeMean_scoreDensity ht ht']
  change |(F .prime + ∑ k ∈ Icc 1 6, A k F) - (G .prime + ∑ k ∈ Icc 1 6, A k G)| ≤
    E .prime + ∑ k ∈ Icc 1 6, A k E
  rw [add_sub_add_comm, ← sum_sub_distrib]
  exact (abs_add_le _ _).trans (add_le_add hP ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hbound)))

theorem typeMean_abs_le_rough {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {F : RoughType → ℝ}
    (hF : TypeBoundedMeasurable F) {B : ℝ} (hB : 0 ≤ B)
    (hPrime : |F .prime| ≤ B) (hCap : ∀ k ≤ 7, ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B) :
    |typeMean t F| ≤ B * typeMean t (fun _ => 1) := by
  have h0 : TypeBoundedMeasurable (fun _ => 0) :=
    ⟨0, le_rfl, fun _ _ => ⟨measurable_const, fun _ => by simp⟩⟩
  have hU : TypeBoundedMeasurable (fun _ => B) :=
    ⟨B, hB, fun _ _ => ⟨measurable_const, fun _ => by simp [abs_of_nonneg hB]⟩⟩
  have hZ : typeMean t (fun _ => 0) = 0 := by simp [typeMean]
  have h := typeMean_abs_sub_le hg ht ht' hF h0 hU (by simpa using hPrime)
    (fun k hk u _ => by
      simpa using hCap (k + 1) (by have := (mem_Icc.mp hk).2; omega) (DS5Plan.closeSlice u))
  rw [hZ, sub_zero] at h
  have hEq : typeMean t (fun _ => B) = B * typeMean t (fun _ => 1) := by
    simpa only [mul_one] using typeMean_smul t B (fun _ => 1)
  rwa [hEq] at h

/-- The type mean of a boxed label differs by at most twice its
absolute bound times the boundary mass of its own slot. -/
theorem boxedMean_error {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J : ℕ} (hJ : 0 < J)
    {F : RoughType → ℝ} (hF : ChamberScore g F) {B : ℝ} (hB : 0 ≤ B)
    (hCap : ∀ k ≤ 7, ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B) :
    |typeMean t (boxedScore g J F) - typeMean t F| ≤ 2 * B * typeMean t (boundaryScore g J) := by
  have hBox : TypeBoundedMeasurable (boxedScore g J F) := by
    refine ⟨B, hB, fun k hk => ⟨boxedScore_measurable g J k F, fun u => ?_⟩⟩
    simp only [boxedScore, cellScore]
    split_ifs
    · exact hCap k hk _
    · simpa using hB
  have hBoundary : TypeBoundedMeasurable (boundaryScore g J) :=
    ⟨1, zero_le_one, fun k _ => ⟨boundaryScore_measurable g J k, fun u => by
      change |(if cellMarked g (fineCellOf J u) then (1 : ℝ) else 0)| ≤ 1
      split_ifs <;> norm_num⟩⟩
  have ht₀ : 0 ≤ (g.exponent : ℝ) := by
    have hh := layout_ninth hg ht
    rw [Grid.roughLayout_cutoff] at hh
    linarith
  have h := typeMean_abs_sub_le hg ht ht' hBox hF.typeBoundedMeasurable
    (hBoundary.smul (2 * B)) (by simp [boxedScore, boundaryScore]) (fun k hk u hu => by
      have hClosed : DS5Plan.closeSlice u ∈ closedTypes g (k + 1) := by
        refine ⟨hu.1, closeAt_sum 1 u, ?_⟩
        rw [hg.exponent_eq]
        exact hu.2
      exact boxedScore_error hJ ht₀ hF (hCap _ (by have := (mem_Icc.mp hk).2; omega)) hClosed)
  simpa only [typeMean_smul] using h

end

end Goldbach.DS6
