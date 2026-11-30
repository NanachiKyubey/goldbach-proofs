import Mathlib
import Conjectures.Goldbach.BulkPrefixEquivalence

open Finset Set MeasureTheory
open Conjectures.Goldbach.BulkPrefixEquivalence_aux

theorem Conjectures.Cuts.Taskf8862c49ce98a5ee87fb2d50 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∫ (x8 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x4, x2 x4 x8 ^ (2 : ℕ) * x1 (-↑x4 * x8)).re ≤ ∑ x8 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x9 ∈ Finset.range x8 with x9.Coprime x8, (∫ (x10 : ℝ) in -((105 : ℝ) / (↑x8 * ↑x4))..(105 : ℝ) / (↑x8 * ↑x4), x2 x4 (↑x9 / ↑x8 + x10) ^ (2 : ℕ) * x1 (-↑x4 * (↑x9 / ↑x8 + x10))).re) := by
  classical
  dsimp only
  intro n hn _ _
  let E : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 n,
    (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
  let A : Set ℝ := {t | ∃ q a : ℕ, ∃ z : ℤ, 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧
    a.Coprime q ∧ |t - ((a : ℝ) / q + (z : ℝ))| ≤ 105 / ((q : ℝ) * n)}
  let F : ℝ → ℂ := fun t => S t ^ 2 * E (-(n : ℝ) * t)
  change (∫ t in Set.Icc 0 1 ∩ A, F t).re ≤
    ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ Finset.range q with a.Coprime q,
      (∫ b in -(105 / ((q : ℝ) * n))..105 / ((q : ℝ) * n),
        F ((a : ℝ) / q + b)).re
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hscale : 2 * 105 ^ 2 < n := by omega
  have hEint (z : ℤ) (t : ℝ) : E ((z : ℝ) * (t + 1)) = E ((z : ℝ) * t) := by
    dsimp only [E]
    rw [show (((2 * Real.pi * ((z : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * ((z : ℝ) * t) : ℝ) : ℂ) * Complex.I +
        (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hSper : Function.Periodic S 1 := by
    intro t
    dsimp only [S]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k : ℝ) * (t + 1) = ((k : ℤ) : ℝ) * (t + 1) by norm_cast,
      hEint (k : ℤ) t]
    norm_cast
  have hFper : Function.Periodic F 1 := by
    intro t
    have hphase : E (-(n : ℝ) * (t + 1)) = E (-(n : ℝ) * t) := by
      convert hEint (-(n : ℤ)) t using 1 <;> push_cast <;> ring
    dsimp only [F]
    rw [hSper t, hphase]
  have hFcont : Continuous F := by
    dsimp only [F, S, E]
    fun_prop
  have harcs (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      t ∈ A ↔ t ∈ GoldbachMinor.catalogueArcs 105 n := by
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    constructor
    · rintro ⟨q, a, z, hq, hq105, haq, hcop, hbound⟩
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hr : 105 / ((q : ℝ) * n) < 1 / (q : ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos hqR hnR) hqR]
        have h105 : (105 : ℝ) < n := by exact_mod_cast (by omega : 105 < n)
        nlinarith [mul_lt_mul_of_pos_right h105 hqR]
      by_cases ha0 : a = 0
      · subst a
        have hq1 : q = 1 := by simpa using hcop
        subst q
        have hr1 : 105 / (n : ℝ) < 1 := by
          apply (div_lt_one hnR).mpr
          exact_mod_cast (by omega : 105 < n)
        have hzlo : (-1 : ℤ) < z := by
          exact_mod_cast (show (-1 : ℝ) < (z : ℝ) by
            rw [abs_le] at hbound
            norm_num at hbound
            linarith [hbound.1])
        have hzhi : z < 2 := by
          exact_mod_cast (show (z : ℝ) < 2 by
            rw [abs_le] at hbound
            norm_num at hbound
            linarith [hbound.2])
        have hz : z = 0 ∨ z = 1 := by omega
        rcases hz with rfl | rfl
        · exact ⟨1, 0, le_rfl, by norm_num, by norm_num, by norm_num, by simpa using hbound⟩
        · exact ⟨1, 1, le_rfl, by norm_num, le_rfl, by norm_num, by simpa using hbound⟩
      · have ha1 : 1 ≤ a := by omega
        have hauc : a + 1 ≤ q := by omega
        have hz0 : z = 0 := by
          by_contra hz
          rcases lt_or_gt_of_ne hz with hzneg | hzpos
          · have hzle : z ≤ -1 := by omega
            have hzleR : (z : ℝ) ≤ -1 := by exact_mod_cast hzle
            have hlow : (1 : ℝ) / q ≤ |t - ((a : ℝ) / q + (z : ℝ))| := by
              have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
              have haucR : (a : ℝ) + 1 ≤ q := by exact_mod_cast hauc
              have hfrac : (a : ℝ) / q ≤ 1 - 1 / q := by
                have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by linarith
                calc
                  (a : ℝ) / q ≤ ((q : ℝ) - 1) / q :=
                    (div_le_div_iff_of_pos_right hqR).mpr ha_le
                  _ = 1 - 1 / q := by field_simp
              rw [le_abs]
              left
              nlinarith
            exact (not_lt_of_ge hbound) (hr.trans_le hlow)
          · have hzge : 1 ≤ z := by omega
            have hzgeR : (1 : ℝ) ≤ z := by exact_mod_cast hzge
            have hhigh : (1 : ℝ) / q ≤ |t - ((a : ℝ) / q + (z : ℝ))| := by
              have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
              have hfrac : 1 / (q : ℝ) ≤ (a : ℝ) / q :=
                div_le_div_of_nonneg_right haR hqR.le
              rw [le_abs]
              right
              nlinarith
            exact (not_lt_of_ge hbound) (hr.trans_le hhigh)
        subst z
        exact ⟨q, a, hq, hq105, haq.le, hcop, by simpa using hbound⟩
    · rintro ⟨q, a, hq, hq105, haq, hcop, hbound⟩
      by_cases hlt : a < q
      · exact ⟨q, a, 0, hq, hq105, hlt, hcop, by simpa using hbound⟩
      · have haqq : a = q := by omega
        have hq1 : q = 1 := by
          subst a
          simpa using hcop
        subst q
        have ha1 : a = 1 := by omega
        subst a
        exact ⟨1, 0, 1, le_rfl, by norm_num, by norm_num, by norm_num,
          by simpa using hbound⟩
  have hleft : (∫ t in Set.Icc 0 1 ∩ A, F t) =
      ∫ t in (0 : ℝ)..1, (GoldbachMinor.catalogueArcs 105 n).indicator F t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [show Set.Icc 0 1 ∩ A = Set.Icc 0 1 ∩ GoldbachMinor.catalogueArcs 105 n by
      ext t
      exact and_congr_right (harcs t)]
    exact (MeasureTheory.setIntegral_indicator
      (GoldbachMinor.measurable_catalogue 105 n)).symm
  have hmain := GoldbachMinor.catalogue_major_periodic 105 n hscale F hFcont hFper
  have hcomplex : (∫ t in Set.Icc 0 1 ∩ A, F t) =
      ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ Finset.range q with a.Coprime q,
        ∫ t in (a : ℝ) / q - 105 / ((q : ℝ) * n)..
          (a : ℝ) / q + 105 / ((q : ℝ) * n), F t := hleft.trans hmain
  apply le_of_eq
  rw [hcomplex]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_comp_add_left]
  congr 2 <;> ring
