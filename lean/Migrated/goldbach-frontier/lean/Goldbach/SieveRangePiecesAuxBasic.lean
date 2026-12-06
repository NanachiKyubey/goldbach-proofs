import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingElementary

/-! Support, dyadic intervals and the sizes of retained sieve rectangles. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

theorem r_pos (p : SRParams) : 0 < srR p := by
  unfold srR
  linarith [p.t_lt_a]

theorem eps_pos (p : SRParams) : 0 < srEps p := by
  unfold srEps srLambda
  linarith [r_pos p]

theorem one_lt_x {X : ℕ} (hX : 3 ≤ X) : 1 < x X :=
  Nat.one_lt_cast.mpr (by omega)

theorem D_gt_one {X : ℕ} (hX : 3 ≤ X) (p : SRParams) : 1 < srD X p :=
  Real.one_lt_rpow (one_lt_x hX) (r_pos p)

theorem one_le_L {X : ℕ} (hX : 3 ≤ X) : 1 ≤ L X := by
  unfold L
  have hx := one_lt_x hX
  linarith only [Real.log_nonneg (by linarith only [hx] : 1 ≤ 2 * x X)]

theorem log_x_le_L {X : ℕ} (hX : 3 ≤ X) : Real.log (x X) ≤ L X := by
  have hx := one_lt_x hX
  unfold L
  linarith only [Real.log_le_log (by linarith only [hx] : 0 < x X)
    (by linarith only [hx] : x X ≤ 2 * x X)]

theorem abs_mu_le_one (n : ℕ) : |srMu n| ≤ 1 := by
  rw [srMu, ← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem mem_marks {X : ℕ} {p : SRParams} {n q : ℕ} (hn : n ≠ 0) :
    q ∈ srMarks X p n ↔ q.Prime ∧ q ∣ n ∧ srZ X p ≤ q ∧ q ≤ (X / 2).sqrt := by
  simp only [srMarks, mem_filter, Nat.mem_primeFactors_of_ne_zero hn, and_assoc]

theorem marks_subset_divisors (X : ℕ) (p : SRParams) (n : ℕ) :
    srMarks X p n ⊆ n.divisors := by
  intro q hq
  obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact Nat.mem_divisors.mpr ⟨hd, hn⟩

theorem mem_I_bounds {X n : ℕ} (hn : n ∈ srI X) : 1 ≤ n ∧ n ≤ Y X := by
  obtain ⟨_, _⟩ := mem_Ioc.mp hn
  unfold Y
  omega

theorem mem_prod_I {X k s : ℕ} (hk : 0 < k) :
    k * s ∈ srI X ↔ s ∈ Ioc (X / 4 / k) (X / 2 / k) := by
  simp only [srI, mem_Ioc, Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk,
    Nat.mul_comm s k]

theorem mem_sides_bounds {X K : ℕ} (hK : K ∈ srSides X) : 0 < K ∧ K ≤ Y X := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hK
  have hi' := mem_range.mp hi
  by_cases hY : Y X = 0
  · simp [dyadicLevels, hY] at hi'
  · have hil : i ≤ Nat.log 2 (Y X) := by
      simpa only [dyadicLevels, if_neg hY, Nat.lt_add_one_iff] using hi'
    exact ⟨by positivity, (Nat.pow_le_pow_right (by decide) hil).trans
      (Nat.pow_log_le_self _ hY)⟩

theorem dyadic_mem {X n : ℕ} (hn : n ∈ Icc 1 (Y X)) :
    ∃ K ∈ srSides X, n ∈ J_N K ∧ ∀ K' ∈ srSides X, n ∈ J_N K' → K' = K := by
  obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
  have hY : Y X ≠ 0 := by omega
  let K := 2 ^ Nat.log 2 n
  refine ⟨K, mem_image.mpr ⟨Nat.log 2 n, ?_, rfl⟩, ?_, ?_⟩
  · rw [mem_range, dyadicLevels, if_neg hY]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hnY)
  · refine mem_Ico.mpr ⟨Nat.pow_log_le_self _ (by omega), ?_⟩
    change n < 2 * 2 ^ Nat.log 2 n
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  · intro K' hK' hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hK'
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmem
    change n < 2 * 2 ^ i at hhi
    rw [mul_comm, ← pow_succ] at hhi
    change 2 ^ i = 2 ^ Nat.log 2 n
    rw [Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]

theorem rect_coordinates {X : ℕ} {p : SRParams} {b : ℕ × ℕ} (hb : b ∈ srRects X p) :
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

theorem sum_dyadic (X : ℕ) (F : ℕ → ℂ) (hF : ∀ n, n ∉ Icc 1 (Y X) → F n = 0) :
    (∑ n ∈ Icc 1 (Y X), F n) = ∑ K ∈ srSides X, ∑ n ∈ J_N K, F n := by
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ∑ K ∈ srSides X, if n ∈ J_N K then F n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨K, hK, hmem, huniq⟩ := dyadic_mem hn
      symm
      rw [sum_eq_single_of_mem K hK, if_pos hmem]
      intro K' hK' hne
      exact if_neg fun hn' => hne (huniq _ hK' hn')
    _ = ∑ K ∈ srSides X, ∑ n ∈ J_N K, F n := by
      rw [sum_comm]
      refine sum_congr rfl fun K _ => ?_
      rw [← sum_filter]
      exact sum_subset (fun n hn => (mem_filter.mp hn).2) fun n hn hnot =>
        hF n (fun hi => hnot (mem_filter.mpr ⟨hi, hn⟩))

end SieveRangePieces

open SieveRangePieces

theorem sr_typeI_coeff_of : sr_typeI_coeff := by
  intro X p hX k hk
  have hx := one_lt_x hX
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hlog := Real.log_nonneg hx.le
  have hsmall (d : ℕ) : |srSmall X p d| ≤ 1 := by
    unfold srSmall
    split_ifs
    · exact abs_mu_le_one _
    · simp
  have hbound : |∑ q ∈ srMarks X p k, srSmall X p (k / q)| ≤ (k.divisors.card : ℝ) := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ q ∈ srMarks X p k, (1 : ℝ) :=
        norm_sum_le_of_le _ fun q _ => by simpa only [Real.norm_eq_abs] using hsmall (k / q)
      _ = ((srMarks X p k).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_card (marks_subset_divisors X p k)
  refine ⟨?_, ?_⟩
  · rw [srTypeICoeff, abs_mul, abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hsmall _) hbound)) hlog
  · have hH : srD X p ≤ x X ^ (1 / 2 + srR p) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    intro h
    by_contra! hkH
    have hzero (d : ℕ) (hd : srD X p ≤ (d : ℝ)) : srSmall X p d = 0 :=
      if_neg (fun hh => (not_lt_of_ge hd) hh.2)
    have hmarked (q : ℕ) (hq : q ∈ srMarks X p k) : srSmall X p (k / q) = 0 := by
      obtain ⟨hqprime, hqd, _, hqs⟩ := (mem_marks (by omega)).mp hq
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
    exact h (by simp [srTypeICoeff, hzero _ (hH.trans hkH.le), sum_eq_zero hmarked])

theorem sr_rect_sizes_of : sr_rect_sizes := by
  intro p
  have ht : p.t + srR p < 1 := by
    unfold srR
    linarith [p.t_lt_a, p.a_le_third]
  obtain ⟨X₁, hX₁, hbudget⟩ := ps_log_budget_of 4 (1 - (p.t + srR p)) 0 (by linarith)
  refine ⟨X₁, hX₁, fun X hX => ⟨?_, ?_⟩⟩
  · calc
      (srRects X p).card ≤ (srSides X ×ˢ srSides X).card := card_filter_le _ _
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
      exact (not_le_of_gt (D_gt_one (hX₁.trans hX) p)) (by simpa [he] using hsD)
    have hmin : (s.minFac : ℝ) < x X ^ p.t := by
      apply Nat.lt_ceil.mp
      exact hsmooth.2.2 _ (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hs1, Nat.minFac_dvd _, hsmooth.1.ne'⟩)
    have hsprod : (s : ℝ) = (↑(s / s.minFac) : ℝ) * s.minFac := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
    have hslt : (s : ℝ) < x X ^ (p.t + srR p) := by
      rw [srLeast, if_neg hs1] at hprev
      rw [hsprod, Real.rpow_add hx0, mul_comm (x X ^ p.t)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hprev hmin.le
        (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx0 _)
    have hscale : x X ^ (p.t + srR p) ≤ x X / 4 := by
      have h4 : (4 : ℝ) ≤ x X ^ (1 - (p.t + srR p)) := by simpa using hbudget X hX
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      calc
        _ ≤ x X ^ (p.t + srR p) * x X ^ (1 - (p.t + srR p)) :=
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
