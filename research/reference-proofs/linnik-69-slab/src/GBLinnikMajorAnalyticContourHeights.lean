import GBLinnikMajorAnalyticContourCanonical
import GBLinnikMajorAnalyticPoissonMoments
open Complex Set Filter MeasureTheory
open scoped Topology
namespace GBLinnikMajorAnalyticContourHeights
/- The next two combinatorial selection lemmas are reused from project GrhProgressionError. -/
/-- A unit interval contains a height separated by `1 / (2 * (1 + S.card))`
from all ordinates in a finite family. -/
theorem exists_goodHeight {α : Type*} (S : Finset α) (ordinate : α → ℝ) (T : ℝ) :
    ∃ u ∈ Set.Icc T (T + 1),
      ∀ a ∈ S, (1 : ℝ) / (2 * (1 + (S.card : ℝ))) ≤ |u - ordinate a| := by
  classical
  let den : ℝ := 1 + (S.card : ℝ)
  let gap : ℝ := 1 / (2 * den)
  let grid (j : Fin (S.card + 1)) : ℝ := T + (j.val : ℝ) / den
  have hDen : 0 < den := by dsimp [den]; positivity
  have hGrid (j : Fin (S.card + 1)) : grid j ∈ Set.Icc T (T + 1) := by
    have hj : (j.val : ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hLower : 0 ≤ (j.val : ℝ) / den := div_nonneg (by positivity) hDen.le
    have hUpper : (j.val : ℝ) / den ≤ 1 := by
      apply (div_le_one hDen).mpr
      dsimp [den]
      linarith only [hj]
    exact ⟨by dsimp [grid]; linarith only [hLower], add_le_add le_rfl hUpper⟩
  have hGridGap {j k : Fin (S.card + 1)} (hjk : j ≠ k) :
      gap + gap ≤ |grid j - grid k| := by
    have hNat : j.val ≠ k.val := fun heq ↦ hjk (Fin.ext heq)
    have hInt : (j.val : ℤ) ≠ (k.val : ℤ) := by exact_mod_cast hNat
    have hAbsInt : (1 : ℤ) ≤ |(j.val : ℤ) - (k.val : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hInt)
    have hAbs : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by exact_mod_cast hAbsInt
    have hGridSub : grid j - grid k = ((j.val : ℝ) - (k.val : ℝ)) / den := by
      dsimp [grid]
      ring
    calc
      gap + gap = 1 / den := by
        dsimp [gap]
        field_simp [hDen.ne']
        norm_num
      _ ≤ |(j.val : ℝ) - (k.val : ℝ)| / den := div_le_div_of_nonneg_right hAbs hDen.le
      _ = |grid j - grid k| := by rw [hGridSub, abs_div, abs_of_pos hDen]
  by_contra hNoGood
  have hBad (j : Fin (S.card + 1)) : ∃ a : S, |grid j - ordinate a| < gap := by
    by_contra hNoBad
    apply hNoGood
    refine ⟨grid j, hGrid j, ?_⟩
    intro a ha
    exact le_of_not_gt (fun h ↦ hNoBad ⟨⟨a, ha⟩, h⟩)
  let badAt (j : Fin (S.card + 1)) : S := (hBad j).choose
  have hBadAt (j : Fin (S.card + 1)) : |grid j - ordinate (badAt j)| < gap :=
    (hBad j).choose_spec
  have hInjective : Function.Injective badAt := by
    intro j k hEqual
    by_contra hDifferent
    have hPair : |grid j - ordinate (badAt j)| + |grid k - ordinate (badAt j)| < gap + gap :=
      (add_lt_add (hBadAt j) (by simpa only [hEqual] using hBadAt k))
    have hTri : |grid j - grid k| ≤
        |grid j - ordinate (badAt j)| + |grid k - ordinate (badAt j)| := by
      simpa only [abs_sub_comm (ordinate (badAt j)) (grid k)] using
        abs_sub_le (grid j) (ordinate (badAt j)) (grid k)
    exact not_lt_of_ge (hGridGap hDifferent) (hTri.trans_lt hPair)
  have hCard : S.card + 1 ≤ S.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective badAt hInjective
  omega
/-- Good heights in unit intervals on both sides of zero give lower and upper contour
sequences with explicit enclosures, signs, and divergence of their absolute values. -/
theorem exists_height_sequences (P : ℝ → Prop)
    (hFind : ∀ T : ℝ, (1 ≤ T ∨ T + 1 ≤ -1) → ∃ u ∈ Icc T (T + 1), P u) :
    ∃ lower upper : ℕ → ℝ,
      (∀ n : ℕ, lower n ∈ Icc (-(n : ℝ) - 2) (-(n : ℝ) - 1) ∧
        upper n ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) ∧
      (∀ n, lower n < 0 ∧ 0 < upper n) ∧ (∀ n, P (lower n) ∧ P (upper n)) ∧
      Tendsto lower atTop atBot ∧ Tendsto upper atTop atTop ∧
      Tendsto (fun n ↦ |lower n|) atTop atTop ∧ Tendsto (fun n ↦ |upper n|) atTop atTop := by
  classical
  have hFindLower (n : ℕ) : ∃ u ∈ Icc (-(n : ℝ) - 2) (-(n : ℝ) - 1), P u := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hT : -(n : ℝ) - 2 + 1 ≤ -1 := by linarith only [hn]
    simpa only [show -(n : ℝ) - 2 + 1 = -(n : ℝ) - 1 by ring] using
      hFind (-(n : ℝ) - 2) (Or.inr hT)
  have hFindUpper (n : ℕ) : ∃ u ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2), P u := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hT : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn]
    simpa only [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using
      hFind ((n : ℝ) + 1) (Or.inl hT)
  choose lower hLower hLowerP using hFindLower
  choose upper hUpper hUpperP using hFindUpper
  have hSign (n : ℕ) : lower n < 0 ∧ 0 < upper n := by
    have hn : (0 : ℝ) ≤ n := by positivity
    exact ⟨by linarith only [(hLower n).2, hn], by linarith only [(hUpper n).1, hn]⟩
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNegNat : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hNat
  have hLowerLim : Tendsto lower atTop atBot :=
    tendsto_atBot_mono (fun n ↦ by linarith only [(hLower n).2]) hNegNat
  have hUpperLim : Tendsto upper atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith only [(hUpper n).1]) hNat
  have hLowerAbs : Tendsto (fun n ↦ |lower n|) atTop atTop := by
    apply tendsto_atTop_mono _ hNat
    intro n
    rw [abs_of_nonpos (hSign n).1.le]
    linarith only [(hLower n).2]
  have hUpperAbs : Tendsto (fun n ↦ |upper n|) atTop atTop := by
    apply tendsto_atTop_mono _ hNat
    intro n
    rw [abs_of_pos (hSign n).2]
    linarith only [(hUpper n).1]
  exact ⟨lower, upper, fun n ↦ ⟨hLower n, hUpper n⟩, hSign,
    fun n ↦ ⟨hLowerP n, hUpperP n⟩, hLowerLim, hUpperLim, hLowerAbs, hUpperAbs⟩

open GBLinnikMajorAnalyticPoissonMoments

/-- The checked positive Lorentzian row supplies heights with inverse-linear
distance to every zero slot, including any multiplicity. -/
theorem row_good_height {ι : Type*} (γ : ι → ℝ) {A : ℝ} (hA : 0≤A)
    (hS : ∀ t, Summable (fun i => K (t-γ i)))
    (hR : ∀ t, (∑' i, K (t-γ i)) ≤ A*(2+|t|)) (T : ℝ) :
    ∃ u∈Icc T (T+1), ∀ i, 1/(10*(A+1)*(1+|u|)) ≤ |u-γ i| := by
  classical
  let v := T+1/2
  let P := {i | |v-γ i|≤1}
  have hLowerBound (i : ι) (hi : i∈P) : (4/5:ℝ)≤ K (v-γ i) := by
    have h := pow_le_pow_left₀ (abs_nonneg (v-γ i)) (show |v-γ i|≤1 from hi) 2
    rw [sq_abs] at h
    unfold K
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hFinite : P.Finite := by
    have hh := (hS v).tendsto_cofinite_zero
    have hv : ∀ᶠ i in cofinite, K (v-γ i)<4/5 := (tendsto_order.mp hh).2 _ (by norm_num)
    apply (Filter.eventually_cofinite.mp hv).subset
    intro i hi
    exact not_lt_of_ge (hLowerBound i hi)
  let S := hFinite.toFinset
  have hcount : (4/5:ℝ)*S.card ≤ A*(2+|v|) := by
    calc
      _ = ∑ i ∈ S, (4/5:ℝ) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ S, K (v-γ i) := Finset.sum_le_sum (fun i hi => hLowerBound i (hFinite.mem_toFinset.mp hi))
      _ ≤ _ := ((hS v).sum_le_tsum S (fun _ _ => K_nonneg _)).trans (hR v)
  obtain ⟨u,hu,hN⟩ := exists_goodHeight S γ T
  refine ⟨u,hu,fun i => ?_⟩
  have huv : |u-v|≤1/2 := by
    apply abs_le.mpr
    unfold v
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hv' : |v|≤ |u|+1/2 := by
    have hh := abs_add_le u (v-u)
    rw [add_sub_cancel,abs_sub_comm v u] at hh
    linarith
  have hDen : 2*(1+(S.card:ℝ)) ≤ 10*(A+1)*(1+|u|) := by
    have hh := mul_le_mul_of_nonneg_left hv' hA
    nlinarith only [hcount,hh,hA,abs_nonneg u,mul_nonneg hA (abs_nonneg u)]
  have hsub : 1/(10*(A+1)*(1+|u|)) ≤ 1/(2*(1+(S.card:ℝ))) :=
    one_div_le_one_div_of_le (by positivity) hDen
  by_cases hi : i∈P
  · exact hsub.trans (hN i (hFinite.mem_toFinset.mpr hi))
  · have hh : 1 < |v-γ i| := lt_of_not_ge hi
    have ht := abs_sub_le v u (γ i)
    rw [abs_sub_comm v u] at ht
    have hf : (1/2:ℝ)≤ |u-γ i| := by linarith
    have hmin : (1:ℝ)/(2*(1+(S.card:ℝ))) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) S.card])
    exact hsub.trans (hmin.trans hf)

end GBLinnikMajorAnalyticContourHeights
#print axioms GBLinnikMajorAnalyticContourHeights.row_good_height
