import Goldbach.DoubleSieve6MeanContinuous
import Goldbach.DoubleSieve6MeanClasses
import Goldbach.DoubleSieve5Mean
import Batteries.Tactic.OpenPrivate

/-! Uniform signed means for the physical DS6 rows, with the prime atom
and the sorted composite density of the frozen certificate. -/

namespace Goldbach.DS6

open Finset Filter MeasureTheory DS5Mean DS5Profile DS5Pieces
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

open private subintervalMean_add from Goldbach.DoubleSieve5Mean

theorem typeMean_degrees {t : ℚ} (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7)
    (F : RoughType → ℝ) :
    typeMean t F = F .prime + ∑ j ∈ Icc 1 6, relativeSlice (t : ℝ) (sortedScore F (k := j + 1)) := by
  have ht₀ : 0 < t := by linarith
  have h7 : (7 : ℚ) < 1 / t := (lt_div_iff₀ ht₀).mpr (by linarith)
  have h8 : (1 / t : ℚ) ≤ 8 := (div_le_iff₀ ht₀).mpr (by linarith)
  have hn7 : 7 < ⌈(1 / t : ℚ)⌉₊ := Nat.cast_lt.mp (h7.trans_le (Nat.le_ceil _))
  have hn8 : ⌈(1 / t : ℚ)⌉₊ ≤ 8 := Nat.ceil_le.mpr h8
  have hCeil : ⌈(1 / t : ℚ)⌉₊ - 2 = 6 := by omega
  rw [typeMean, hCeil]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  let M : Set (Fin j → ℝ) := {u | Monotone (DS5Plan.closeSlice u)}
  have hcl : Measurable (DS5Plan.closeSlice (k := j)) :=
    measurable_pi_iff.mpr (closeAt_measurable 1)
  have hM : MeasurableSet M := (monotone_measurableSet (j + 1)).preimage hcl
  have hSet : sortedSlice t j = cutSlice 1 (t : ℝ) ∩ M := by
    ext u
    change (Monotone (DS5Plan.closeSlice u) ∧ (∀ i, (t : ℝ) ≤ DS5Plan.closeSlice u i)) ↔ _
    simp only [M, cutSlice, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact and_comm
  have hfun (u : Fin j → ℝ) :
      sortedScore F (DS5Plan.closeSlice u) / ∏ i, DS5Plan.closeSlice u i =
        M.indicator (fun x => F (.composite (j + 1) (DS5Plan.closeSlice x)) /
          ∏ i, DS5Plan.closeSlice x i) u := by
    by_cases hu : u ∈ M
    · have h : Monotone (DS5Plan.closeSlice u) := hu
      simp only [sortedScore, if_pos h, Set.indicator_of_mem hu]
    · have h : ¬Monotone (DS5Plan.closeSlice u) := hu
      simp only [sortedScore, if_neg h, zero_div, Set.indicator_of_notMem hu]
  unfold relativeSlice
  change _ = ∫ u in cutSlice 1 (t : ℝ), sortedScore F (DS5Plan.closeSlice u) / ∏ i, DS5Plan.closeSlice u i
  simp_rw [hfun]
  rw [setIntegral_indicator hM, hSet, Set.inter_comm]

private def compositeCore (g : Grid) (F : RoughType → ℝ) : DSWeight := fun X n =>
  if 1 < n ∧ ¬n.Prime ∧ Squarefree n ∧ srPhi (sr2Z (Y X) (g.exponent : ℝ)) n = 1 then
    Real.log (x X) * F (Pieces.arithmeticType n) else 0

private theorem compositeCore_eq_degrees (g : Grid) (F : RoughType → ℝ)
    (ht : 1 / 8 < (g.exponent : ℝ)) {X n : ℕ} (hX : 3 ≤ X) (hn : 1 < n) (hnY : n ≤ Y X) :
    compositeCore g F X n =
      ∑ j ∈ Icc (1 : ℕ) 6, if Squarefree n then orderedDegree g.roughLayout F X (j + 1) n else 0 := by
  by_cases hSF : Squarefree n
  · simp only [hSF, if_true, compositeCore, hn, true_and]
    simp_rw [orderedDegree_eq F hn hnY, Grid.roughLayout_cutoff]
    by_cases hp : n.Prime
    · have hlen : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
      simp [hp, hlen]
    · by_cases hr : srPhi (sr2Z (Y X) (g.exponent : ℝ)) n = 1
      · simp only [hp, hr, not_false_eq_true, true_and, if_true]
        let j := n.primeFactorsList.length - 1
        have h₂ := primeFactorsList_length_ge_two_of_not_prime hn hp
        have h₇ := rough_length_le_seven hX (by omega : 0 < n) hnY ht hr
        have hj : j ∈ Icc 1 6 := mem_Icc.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
        have he : j + 1 = n.primeFactorsList.length := by dsimp [j]; omega
        rw [sum_eq_single j]
        · rw [dif_pos he, Pieces.arithmeticType, if_neg hp]
          rfl
        · intro i _ hi
          exact dif_neg (by omega)
        · exact fun h => (h hj).elim
      · simp [hp, hr]
  · simp [compositeCore, hSF]

private theorem composite_subinterval (H : DirichletLZerosOnLine) {g : Grid} {F : RoughType → ℝ}
    (hF : ChamberScore g F) (ht : 1 / 8 < (g.exponent : ℝ)) (ht' : (g.exponent : ℝ) ≤ 1 / 7)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
      |dsMassIv (compositeCore g F) X a b -
        (b - (a : ℝ)) * ∑ j ∈ Icc 1 6, relativeSlice (g.exponent : ℝ) (sortedScore F (k := j + 1))| ≤
        η * x X := by
  let T := Icc (1 : ℕ) 6
  let ε := η / 6
  have hε : 0 < ε := by positivity
  obtain ⟨B, hB, _, hCap⟩ := hF.bounded
  have htG : 1 / 8 < g.roughLayout.cutoff := by rwa [Grid.roughLayout_cutoff]
  have htG' : g.roughLayout.cutoff ≤ 1 / 7 := by rwa [Grid.roughLayout_cutoff]
  let V (j : ℕ) := relativeSlice (g.exponent : ℝ) (sortedScore F (k := j + 1))
  let U (j X n : ℕ) := if Squarefree n then orderedDegree g.roughLayout F X (j + 1) n else 0
  have hD (j : ℕ) (hj : j ∈ T) :
      ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
        |(∑ n ∈ Ioc a b, U j X n) - ((b : ℝ) - a) * V j| ≤ ε * x X := by
    obtain ⟨X₀, _, h⟩ := ordered_degree_mean H htG htG' hF (mem_Icc.mp hj).1 hB
      (hCap (j + 1) (by have := (mem_Icc.mp hj).2; omega)) ε hε
    exact eventually_atTop.mpr ⟨X₀, fun X hX a b ha hab hb => by
      simpa only [U, V, Grid.roughLayout_cutoff] using h X hX a b ha hab hb⟩
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp ((eventually_all_finset (I := T)).mpr hD)
  refine ⟨max 16 X₀, by omega, ?_⟩
  intro X hX a b ha hab hb
  have hX16 : 16 ≤ X := (le_max_left ..).trans hX
  have h₁ : 1 ≤ a := by
    have hxr : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX16
    exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have hsum : dsMassIv (compositeCore g F) X a b = ∑ j ∈ T, ∑ n ∈ Ioc a b, U j X n := by
    unfold dsMassIv
    rw [sum_comm]
    exact sum_congr rfl fun n hn =>
      compositeCore_eq_degrees g F ht (by omega) (h₁.trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans hb)
  change |dsMassIv _ X a b - ((b : ℝ) - a) * ∑ j ∈ T, V j| ≤ _
  rw [hsum, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ T, |(∑ n ∈ Ioc a b, U j X n) - ((b : ℝ) - a) * V j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ T, ε * x X := sum_le_sum fun j hj => h₀ X ((le_max_right ..).trans hX) j hj a b ha hab hb
    _ = _ := by simp [T, ε, sum_const, nsmul_eq_mul, Nat.card_Icc]; ring

private theorem subintervalMean_const_mul {W : DSWeight} {I : ℕ → Finset ℕ} {d : ℝ}
    (h : DS5Plan.SubintervalMean W I d) (c : ℝ) :
    DS5Plan.SubintervalMean (fun X n => c * W X n) I (c * d) := by
  intro ε hε
  let δ := ε / (|c| + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨X₀, hX₀, h₀⟩ := h δ hδ
  refine ⟨X₀, hX₀, fun X hX lo hi hlo hhi => ?_⟩
  simp only [dsMassIv, ← mul_sum, mul_assoc, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h₀ X hX lo hi hlo hhi) (abs_nonneg _)).trans ?_
  calc
    _ ≤ (|c| + 1) * (δ * x X) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hδ.le (Nat.cast_nonneg X))
    _ = _ := by dsimp [δ]; field_simp

private theorem clipped_composite (H : DirichletLZerosOnLine) {g : Grid} {F : RoughType → ℝ}
    (hF : ChamberScore g F) (ht : 1 / 8 < (g.exponent : ℝ)) (ht' : (g.exponent : ℝ) ≤ 1 / 7)
    (s : Slot) :
    DS5Plan.SubintervalMean (fun X n => if n ∈ s.support X then compositeCore g F X n else 0) s.support
      (∑ j ∈ Icc 1 6, relativeSlice (g.exponent : ℝ) (sortedScore F (k := j + 1))) := by
  intro η hη
  obtain ⟨X₀, _, h⟩ := composite_subinterval H hF ht ht' η hη
  refine ⟨max 16 X₀, by omega, ?_⟩
  intro X hX lo hi _ hhi
  let S := Ioc lo hi ∩ s.support X
  let d := ∑ j ∈ Icc 1 6, relativeSlice (g.exponent : ℝ) (sortedScore F (k := j + 1))
  have hsum : dsMassIv (fun X n => if n ∈ s.support X then compositeCore g F X n else 0) X lo hi =
      ∑ n ∈ S, compositeCore g F X n := by
    unfold dsMassIv
    rw [← sum_filter, filter_mem_eq_inter]
  change |dsMassIv _ X lo hi - d * (S.card : ℝ)| ≤ _
  rw [hsum]
  by_cases hS : S.Nonempty
  · obtain ⟨a, b, hab, hb, he⟩ := clipped_interval (slot_interval_support s) X lo hi hS
    change S = Ioc a b at he
    have hab' : a < b := by
      obtain ⟨n, hn⟩ := hS
      rw [he] at hn
      exact (mem_Ioc.mp hn).1.trans_le (mem_Ioc.mp hn).2
    have h₁ : a + 1 ∈ s.support X := (mem_inter.mp (show a + 1 ∈ S from he.symm ▸ mem_Ioc.mpr
      ⟨by omega, by omega⟩)).2
    have hs := (support_bounds s h₁).1
    have hX₁ : (16 : ℝ) ≤ x X := by
      have h16 : 16 ≤ X := (le_max_left ..).trans hX
      unfold x
      exact_mod_cast h16
    have ha : x X / 16 ≤ (a : ℝ) := by rw [Nat.cast_add, Nat.cast_one] at hs; linarith
    rw [he, Nat.card_Ioc, Nat.cast_sub hab, mul_comm d]
    exact h X ((le_max_right ..).trans hX) a b ha hab (hb.trans hhi)
  · have he := not_nonempty_iff_eq_empty.mp hS
    rw [he, sum_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hη.le (Nat.cast_nonneg X)

/-- Exact signed subinterval means for every fixed DS6 chamber score,
including the admissible table rows and the rough constant. -/
theorem sharpScore_mean (H : DirichletLZerosOnLine) {g : Grid} {F : RoughType → ℝ} {t : ℚ}
    (hg : g.Valid t) (ht : (1 / 8 : ℚ) < t) (ht' : t < (1 / 7 : ℚ))
    (hF : ChamberScore g F) (s : Slot) :
    DS5Plan.SubintervalMean (sharpScore s (t : ℝ) F) s.support (typeMean t F) := by
  have htR : (1 / 8 : ℝ) < (t : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (t : ℝ) := Rat.cast_lt.mpr ht
    norm_num at h ⊢
    exact h
  have htR' : (t : ℝ) < (1 / 7 : ℝ) := by
    have h : (t : ℝ) < ((1 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr ht'
    norm_num at h ⊢
    exact h
  have hP := subintervalMean_const_mul
    (sharpPrime_mean H s (by linarith : 0 < (t : ℝ)) (by linarith : (t : ℝ) < 1)) (F .prime)
  have hC := clipped_composite H hF (by rwa [hg.exponent_eq]) (by rw [hg.exponent_eq]; exact htR'.le) s
  have hEq : sharpScore s (t : ℝ) F = fun X n =>
      F .prime * sharpPrime s (t : ℝ) X n +
        (if n ∈ s.support X then compositeCore g F X n else 0) := by
    funext X n
    by_cases hp : n.Prime
    · have hR : srPhi (sr2Z (Y X) (t : ℝ)) n = 1 ↔ sr2Z (Y X) (t : ℝ) ≤ n := by
        rw [phi_eq_one_iff]
        simp [Nat.Prime.primeFactors hp, hp.pos]
      simp only [sharpScore, sharpPrime, compositeCore, hp, hp.one_lt, hp.squarefree, true_and,
        hR, not_true_eq_false, false_and, and_false, if_false, Pieces.arithmeticType, if_true]
      split_ifs <;> simp_all <;> ring
    · by_cases hs : n ∈ s.support X
      · simp [sharpScore, sharpPrime, compositeCore, hp, hs, hg.exponent_eq]
      · simp [sharpScore, sharpPrime, compositeCore, hs]
  rw [hEq, typeMean_degrees ht ht']
  simpa only [mul_one, hg.exponent_eq] using subintervalMean_add hP hC

theorem sharpWeight_mean (H : DirichletLZerosOnLine) {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < (1 / 7 : ℚ)) (D : Table) (s : Slot) :
    DS5Plan.SubintervalMean (Pieces.sharpWeight g D (t : ℝ) s.ends) s.support (typeMean t (D.score g)) := by
  rw [← sharpScore_eq_table]
  exact sharpScore_mean H hg ht ht' (table_chamberScore hg D) s

end

end Goldbach.DS6
