import Goldbach.SieveRange2Defs

/-! Support, Type I coefficients and the physical sizes of the stopped rectangles. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x D_gt_one abs_mu_le_one mem_I_bounds mem_sides_bounds)

namespace SieveRange2Pieces

theorem mem_marks {X : ℕ} {t : ℝ} {n q : ℕ} (hn : n ≠ 0) :
    q ∈ sr2Marks X t n ↔ q.Prime ∧ q ∣ n ∧ sr2Z X t ≤ q ∧ q ≤ (X / 2).sqrt := by
  simp only [sr2Marks, mem_filter, Nat.mem_primeFactors_of_ne_zero hn, and_assoc]

theorem marks_subset_divisors (X : ℕ) (t : ℝ) (n : ℕ) :
    sr2Marks X t n ⊆ n.divisors := by
  intro q hq
  obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact Nat.mem_divisors.mpr ⟨hd, hn⟩

theorem rect_coordinates {X : ℕ} {p : SRParams2} {b : ℕ × ℕ} (hb : b ∈ sr2Rects X p) :
    (∀ k ∈ J_N b.1, 1 ≤ k ∧ k ≤ Y X) ∧ (∀ s ∈ J_N b.2, 1 ≤ s ∧ s ≤ Y X) := by
  obtain ⟨hsides, k, hk, s, hs, _, hi⟩ := mem_filter.mp hb
  obtain ⟨hM, hN⟩ := mem_product.mp hsides
  have hM0 := (mem_sides_bounds hM).1
  have hN0 := (mem_sides_bounds hN).1
  have hk0 := hM0.trans_le (mem_Ico.mp hk).1
  have hs0 := hN0.trans_le (mem_Ico.mp hs).1
  have hi' := (mem_Ioc.mp hi).2
  have hM' := (mem_Ico.mp hk).1.trans ((Nat.le_mul_of_pos_right _ hs0).trans hi')
  have hN' := (mem_Ico.mp hs).1.trans ((Nat.le_mul_of_pos_left _ hk0).trans hi')
  constructor <;> intro j hj <;> obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  · change j < 2 * b.1 at hhi
    unfold Y
    omega
  · change j < 2 * b.2 at hhi
    unfold Y
    omega

end SieveRange2Pieces

open SieveRange2Pieces

theorem sr2_typeI_coeff_of : sr2_typeI_coeff := by
  intro X p hX k hk
  have hx := one_lt_x hX
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hlog := Real.log_nonneg hx.le
  have hsmall (d : ℕ) : |sr2Small X p d| ≤ 1 := by
    unfold sr2Small
    split_ifs
    · exact abs_mu_le_one _
    · simp
  have hbound : |∑ q ∈ sr2Marks X p.t k, sr2Small X p (k / q)| ≤ (k.divisors.card : ℝ) := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ q ∈ sr2Marks X p.t k, (1 : ℝ) :=
        norm_sum_le_of_le _ fun q _ => by simpa only [Real.norm_eq_abs] using hsmall (k / q)
      _ = ((sr2Marks X p.t k).card : ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (card_le_card (marks_subset_divisors X p.t k))
  refine ⟨?_, ?_⟩
  · rw [sr2TypeICoeff, abs_mul, abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hsmall _) hbound)) hlog
  · have hH : srD X p.primeSide ≤ x X ^ (1 / 2 + srR p.primeSide) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    intro h
    by_contra! hkH
    have hzero (d : ℕ) (hd : srD X p.primeSide ≤ (d : ℝ)) : sr2Small X p d = 0 :=
      if_neg (fun hh => (not_lt_of_ge hd) hh.2)
    have hmarked (q : ℕ) (hq : q ∈ sr2Marks X p.t k) : sr2Small X p (k / q) = 0 := by
      obtain ⟨_, hqd, _, hqs⟩ := (mem_marks (by omega)).mp hq
      apply hzero
      by_contra! hlt
      have hq2 : q * q ≤ X := (Nat.le_sqrt.mp hqs).trans (Nat.div_le_self _ _)
      have hqreal : (q : ℝ) ≤ x X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg q) hx0.le]
        change (q : ℝ) ^ 2 ≤ (X : ℝ)
        exact_mod_cast (show q ^ 2 ≤ X by simpa [pow_two] using hq2)
      have hprod : (k : ℝ) = (q : ℝ) * (↑(k / q) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hqd).symm
      have hh := mul_le_mul hqreal hlt.le (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      rw [← hprod, srD, ← Real.rpow_add hx0] at hh
      exact (not_le_of_gt hkH) hh
    exact h (by simp [sr2TypeICoeff, hzero _ (hH.trans hkH.le), sum_eq_zero hmarked])

theorem sr2_rect_sizes_of : sr2_rect_sizes := by
  intro p
  have ht : p.t + srR p.primeSide < 1 := by
    have hshort : p.t + srR p.primeSide < p.a := by
      change p.t + (4 / 15 + min (p.a - p.t) (1 / 15) - 4 / 15) / 4 < p.a
      linarith only [p.t_lt_a, min_le_left (p.a - p.t) (1 / 15 : ℝ)]
    linarith only [hshort, p.a_le_third]
  obtain ⟨X₁, hX₁, hbudget⟩ := ps_log_budget_of 4 (1 - (p.t + srR p.primeSide)) 0 (by linarith)
  refine ⟨X₁, hX₁, fun X hX => ⟨?_, ?_⟩⟩
  · calc
      (sr2Rects X p).card ≤ (srSides X ×ˢ srSides X).card := card_filter_le _ _
      _ = (srSides X).card ^ 2 := by rw [card_product, pow_two]
      _ ≤ dyadicLevels (Y X) ^ 2 := by
        apply Nat.pow_le_pow_left
        simpa [srSides] using
          (card_image_le : ((range (dyadicLevels (Y X))).image fun i => (2 : ℕ) ^ i).card ≤
            (range (dyadicLevels (Y X))).card)
  · intro b hb
    obtain ⟨hside, k, hk, s, hs, hstop, hi⟩ := mem_filter.mp hb
    obtain ⟨hM, hN⟩ := mem_product.mp hside
    have hM0 := (mem_sides_bounds hM).1
    have hN0 := (mem_sides_bounds hN).1
    obtain ⟨hMk, hk2⟩ := mem_Ico.mp hk
    obtain ⟨hNs, hs2⟩ := mem_Ico.mp hs
    obtain ⟨hsmooth, hsD, hprev⟩ := hstop
    have hx := one_lt_x (hX₁.trans hX)
    have hx0 : 0 < x X := zero_lt_one.trans hx
    have hs1 : s ≠ 1 := by
      intro he
      exact (not_le_of_gt (D_gt_one (hX₁.trans hX) p.primeSide)) (by simpa [he] using hsD)
    have hmin : (s.minFac : ℝ) < x X ^ p.t := by
      apply Nat.lt_ceil.mp
      exact hsmooth.2.2 _ (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hs1, Nat.minFac_dvd _, hsmooth.1.ne'⟩)
    have hsprod : (s : ℝ) = (↑(s / s.minFac) : ℝ) * s.minFac := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
    have hslt : (s : ℝ) < x X ^ (p.t + srR p.primeSide) := by
      rw [srLeast, if_neg hs1] at hprev
      rw [hsprod, Real.rpow_add hx0, mul_comm (x X ^ p.t)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hprev hmin.le
        (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx0 _)
    have hscale : x X ^ (p.t + srR p.primeSide) ≤ x X / 4 := by
      have h4 : (4 : ℝ) ≤ x X ^ (1 - (p.t + srR p.primeSide)) := by simpa using hbudget X hX
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      calc
        _ ≤ x X ^ (p.t + srR p.primeSide) * x X ^ (1 - (p.t + srR p.primeSide)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = x X := by rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
    have hM2 : 2 ≤ b.1 := by
      by_contra! hlt
      have hk1 : k = 1 := by change k < 2 * b.1 at hk2; omega
      have hs4 : s ≤ X / 4 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < (4 : ℕ))).2
        have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (hslt.le.trans hscale)
        change (s : ℝ) * 4 ≤ (X : ℝ) at h
        exact_mod_cast h
      exact (not_lt_of_ge hs4) (by simpa [srI, hk1] using (mem_Ioc.mp hi).1)
    refine ⟨hM2, hN0, (Nat.mul_le_mul hMk hNs).trans (mem_I_bounds hi).2, ?_,
      (Nat.cast_le.mpr hNs).trans_lt hslt⟩
    have hs2' : (s : ℝ) < 2 * (b.2 : ℝ) := by
      change s < 2 * b.2 at hs2
      exact_mod_cast hs2
    linarith only [hsD, hs2']


end
end Goldbach
