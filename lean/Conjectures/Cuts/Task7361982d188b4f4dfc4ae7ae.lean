import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Mathlib

namespace Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit MeasureTheory Set


noncomputable def ker (t : ℝ) : ℝ := (Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ))

noncomputable def ker' (t : ℝ) : ℝ :=
  -(2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2) / (t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ))

noncomputable def gker (t : ℝ) : ℝ := 1 / (t * Real.log t)

noncomputable def psi1 (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

theorem hasDerivAt_ker {t : ℝ} (ht : 1 < t) : HasDerivAt ker (ker' t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hne2 : t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hL)
  have hne3 : t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 3 hL)
  have hlog : HasDerivAt Real.log (1 / t) t := (Real.hasDerivAt_log ht0).congr_deriv (by rw [one_div])
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hsq : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (t + t) t := by
    refine ((hid.pow (2 : ℕ)).congr_deriv ?_)
    norm_num
    ring
  have hlogsq : HasDerivAt (fun x : ℝ => Real.log x ^ (2 : ℕ))
      (2 * Real.log t / t) t := by
    refine ((hlog.pow (2 : ℕ)).congr_deriv ?_)
    norm_num
    ring
  have hden : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))
      ((t + t) * Real.log t ^ (2 : ℕ) + t ^ (2 : ℕ) * (2 * Real.log t / t)) t :=
    hsq.mul hlogsq
  have h := (hlog.add_const (1 : ℝ)).div hden hne2
  unfold ker
  refine h.congr_deriv ?_
  unfold ker'
  field_simp [ht0, hL, hne2, hne3]
  ring

theorem ker'_nonpos {t : ℝ} (ht : 1 < t) : ker' t ≤ 0 := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  unfold ker'
  have hnum : 0 < 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2 := by positivity
  have hden : 0 < t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) := by positivity
  rw [neg_div]
  exact neg_nonpos.mpr (le_of_lt (div_pos hnum hden))

theorem hasDerivAt_gker {t : ℝ} (ht : 1 < t) : HasDerivAt gker (-ker t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hne : t * Real.log t ≠ 0 := mul_ne_zero ht0 hL
  have hne2 : t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hL)
  have hlog : HasDerivAt Real.log (1 / t) t := (Real.hasDerivAt_log ht0).congr_deriv (by rw [one_div])
  have hden : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * (1 / t)) t :=
    (hasDerivAt_id' t).mul hlog
  have h := (hasDerivAt_const t (1 : ℝ)).div hden hne
  unfold gker
  refine h.congr_deriv ?_
  unfold ker
  field_simp [ht0, hL, hne, hne2]
  ring

lemma contDiffAt_ker {x : ℝ} (hx : 1 < x) : ContDiffAt ℝ 1 ker x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : ContDiffAt ℝ 1 Real.log x := Real.contDiffAt_log.mpr hx0
  have hid : ContDiffAt ℝ 1 (fun t : ℝ => t) x := contDiffAt_id
  unfold ker
  refine ContDiffAt.div (hl.add contDiffAt_const) ((hid.pow 2).mul (hl.pow 2)) ?_
  exact mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 (ne_of_gt (Real.log_pos hx)))

lemma contDiffOn_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContDiffOn ℝ 1 ker (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (contDiffAt_ker (by linarith [hx.1])).contDiffWithinAt

lemma continuousOn_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn ker (Set.uIcc a b) := (contDiffOn_ker ha hab).continuousOn

lemma continuousAt_ker' {x : ℝ} (hx : 1 < x) : ContinuousAt ker' x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : ContinuousAt Real.log x := Real.continuousAt_log hx0
  unfold ker'
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (((continuousAt_const.mul (hl.pow 2)).add (continuousAt_const.mul hl)).add
      continuousAt_const).neg
  · exact (continuousAt_id.pow 3).mul (hl.pow 3)
  · exact mul_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 3 (ne_of_gt (Real.log_pos hx)))

lemma continuousOn_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn ker' (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (continuousAt_ker' (by linarith [hx.1])).continuousWithinAt

theorem integral_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ker t = gker a - gker b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt gker (-ker x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_gker (by linarith [hx.1])
  have hint : IntervalIntegrable (fun x => -ker x) MeasureTheory.volume a b :=
    (continuousOn_ker ha hab).intervalIntegrable.neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem integral_abs_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, |ker' t| = ker a - ker b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt ker (ker' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ker (by linarith [hx.1])
  have hint : IntervalIntegrable ker' MeasureTheory.volume a b :=
    (continuousOn_ker' ha hab).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h2 : ∫ t in a..b, |ker' t| = ∫ t in a..b, -ker' t := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact abs_of_nonpos (ker'_nonpos (by linarith [hx.1]))
  rw [h2, intervalIntegral.integral_neg, h]
  ring

lemma psi_nonneg (t : ℝ) : 0 ≤ Chebyshev.psi t := by
  unfold Chebyshev.psi
  exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma chebyshev_psi_eq (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hset : Finset.Ioc (0 : ℕ) ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold Chebyshev.psi
  rw [hset]

lemma sum_Icc_split (f : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.Icc 1 M, f n + ∑ n ∈ Finset.Ioc M N, f n := by
  have hset : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
  omega

lemma psi1_sub_eq {s t : ℝ} (hst : s ≤ t) :
    psi1 t - psi1 s =
      (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
        ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
  have hMN : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  unfold psi1
  rw [sum_Icc_split (fun n => (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) hMN]
  have hA : ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
        (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n := by
    have h : ∀ n : ℕ, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
        (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
          (t - s) * ArithmeticFunction.vonMangoldt n := fun n => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA]
  ring

lemma psi1_sub_bounds {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ psi1 t - psi1 s ∧ psi1 t - psi1 s ≤ (t - s) * Chebyshev.psi t := by
  have hMN : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  have hterm : ∀ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊,
      0 ≤ (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ∧
        (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
          (t - s) * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hns : s < (n : ℝ) := by
      have h1 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
      have h2 : (⌊s⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      linarith
    have hnt : (n : ℝ) ≤ t := by
      have h1 : (n : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn.2
      have h2 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      linarith
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    exact ⟨mul_nonneg (by linarith) hΛ, mul_le_mul_of_nonneg_right (by linarith) hΛ⟩
  have hsum_nonneg : 0 ≤
      ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n hn => (hterm n hn).1)
  have hsum_le : ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
      (t - s) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n hn => (hterm n hn).2)
  have hP : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  refine ⟨?_, ?_⟩
  · rw [psi1_sub_eq hst]
    have : 0 ≤ (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n :=
      mul_nonneg (by linarith) hP
    linarith
  · rw [psi1_sub_eq hst, chebyshev_psi_eq t, sum_Icc_split ArithmeticFunction.vonMangoldt hMN]
    calc (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n
        ≤ (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          (t - s) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
          linarith
      _ = (t - s) * (∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) :=
          (mul_add _ _ _).symm

lemma abs_psi1_sub_le (b : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxb : x ≤ b) (hyb : y ≤ b) :
    |psi1 x - psi1 y| ≤ Chebyshev.psi b * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h1 := psi1_sub_bounds hx0 hxy
    rw [abs_sub_comm (psi1 x) (psi1 y), abs_of_nonneg h1.1, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    calc psi1 y - psi1 x ≤ (y - x) * Chebyshev.psi y := h1.2
      _ ≤ (y - x) * Chebyshev.psi b :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hyb) (sub_nonneg.mpr hxy)
      _ = Chebyshev.psi b * (y - x) := mul_comm _ _
  · have h1 := psi1_sub_bounds hy0 hyx
    rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    calc psi1 x - psi1 y ≤ (x - y) * Chebyshev.psi x := h1.2
      _ ≤ (x - y) * Chebyshev.psi b :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hxb) (sub_nonneg.mpr hyx)
      _ = Chebyshev.psi b * (x - y) := mul_comm _ _

lemma lipschitzOnWith_psi1 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    LipschitzOnWith ⟨Chebyshev.psi b, psi_nonneg b⟩ psi1 (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_psi1_sub_le b (by linarith [hx.1]) (by linarith [hy.1]) hx.2 hy.2

lemma psi1_eq_on_Ioo (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    psi1 s = psi1 (k : ℝ) +
      (s - (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hfloor : ⌊s⌋₊ = k :=
    (Nat.floor_eq_iff hs0).mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold psi1
  rw [hfloor, Nat.floor_natCast]
  have h : ∀ n : ℕ, (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
      ((k : ℝ) - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
        (s - (k : ℝ)) * ArithmeticFunction.vonMangoldt n := fun n => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma hasDerivAt_psi1_of_not_nat {t : ℝ}
    (ht : t ∉ Set.range (fun n : ℕ => (n : ℝ))) :
    HasDerivAt psi1 (Chebyshev.psi t) t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · set k : ℕ := ⌊t⌋₊
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hk_lt : (k : ℝ) < t := by
      refine lt_of_le_of_ne hk_le ?_
      intro h
      exact ht ⟨k, by linarith⟩
    have hk1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hP : Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
      rw [chebyshev_psi_eq t]
    rw [hP]
    have hd : HasDerivAt (fun s : ℝ => psi1 (k : ℝ) +
        (s - (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n)
        (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) t := by
      simpa using (((hasDerivAt_id' t).sub_const (k : ℝ)).mul_const
        (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n)).const_add (psi1 (k : ℝ))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hk_lt hk1] with s hs
    exact psi1_eq_on_Ioo k hs
  · have ht1 : t < 1 := by linarith
    have hP : Chebyshev.psi t = 0 := by
      rw [chebyshev_psi_eq t, Nat.floor_eq_zero.mpr ht1]
      simp
    rw [hP]
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with s hs
    have hfloor : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs
    unfold psi1
    rw [hfloor]
    simp

lemma deriv_psi1_ae :
    ∀ᵐ t ∂MeasureTheory.volume, deriv psi1 t = Chebyshev.psi t := by
  have h : ∀ᵐ t ∂MeasureTheory.volume, t ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
    (Set.countable_range _).ae_notMem MeasureTheory.volume
  filter_upwards [h] with t ht
  exact (hasDerivAt_psi1_of_not_nat ht).deriv

theorem ibp {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Chebyshev.psi t * ker t =
      psi1 b * ker b - psi1 a * ker a - ∫ t in a..b, psi1 t * ker' t := by
  have hker : AbsolutelyContinuousOnInterval ker a b :=
    (contDiffOn_ker ha hab).absolutelyContinuousOnInterval
  have hpsi : AbsolutelyContinuousOnInterval psi1 a b :=
    (lipschitzOnWith_psi1 ha hab).absolutelyContinuousOnInterval
  have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hker hpsi
  have h1 : ∫ x in a..b, ker x * deriv psi1 x = ∫ x in a..b, Chebyshev.psi x * ker x := by
    rw [intervalIntegral.integral_congr_ae]
    filter_upwards [deriv_psi1_ae] with x hx _
    rw [hx, mul_comm]
  have h2 : ∫ x in a..b, deriv ker x * psi1 x = ∫ x in a..b, psi1 x * ker' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    rw [(hasDerivAt_ker (by linarith [hx.1])).deriv, mul_comm]
  rw [h1, h2] at h
  rw [mul_comm (ker b) (psi1 b), mul_comm (ker a) (psi1 a)] at h
  exact h


abbrev K : Type := { z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 }

noncomputable def m (z : K) : ℂ := ((analyticOrderNatAt riemannZeta (z : ℂ) : ℕ) : ℂ)

private lemma aux_riemannXi_form : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 :=
  fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1

private noncomputable def aux_zeroEquiv : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
  XiZetaOrder.zeroEquiv riemannXi aux_riemannXi_form riemannXi_zero_re_mem

private lemma aux_zeroEquiv_val (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    ((aux_zeroEquiv ρ : K) : ℂ) = (ρ : ℂ) := rfl

private lemma aux_m_zeroEquiv (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    m (aux_zeroEquiv ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
  unfold m
  rw [aux_zeroEquiv_val, XiZetaOrder.order_eq riemannXi aux_riemannXi_form differentiable_riemannXi (ρ : ℂ)
    (riemannXi_zero_re_mem ρ.property)]

theorem summable_zero_term (x : ℝ) (hx : 2 ≤ x) :
    Summable (fun z : K => m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) :=
  (GoldbachRealPsi.first_premise x hx).1

private lemma aux_norm_term_bound (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    ‖((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))‖
      ≤ 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.property
  have ha : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.property)
  have hb : 1 ≤ ‖(ρ : ℂ) + 1‖ := by
    have hre := Complex.abs_re_le_norm ((ρ : ℂ) + 1)
    rw [Complex.add_re, Complex.one_re, abs_of_pos (by linarith : 0 < (ρ : ℂ).re + 1)] at hre
    linarith
  have hab : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ + 1 := by
    have := norm_sub_le ((ρ : ℂ) + 1) 1
    simpa using this
  have hsq : ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ 2 * ‖(ρ : ℂ) + 1‖ := by
    calc ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ (2 * ‖(ρ : ℂ) + 1‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ha.le (by linarith) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * ‖(ρ : ℂ) + 1‖ ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * ‖(ρ : ℂ) + 1‖ :=
          mul_le_mul
            (by
              have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
                (y := 1 / 2) (z := 1) (by norm_num)
              simpa using this)
            (Real.rpow_le_self_of_one_le hb (by norm_num)) (by positivity) (by norm_num)
  have h32 : ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) = ‖(ρ : ℂ)‖ * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have hkey : ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) ≤ 2 * (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    rw [h32]
    have := mul_le_mul_of_nonneg_left hsq ha.le
    linarith
  rw [norm_div, norm_mul, Complex.norm_natCast,
    show 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ))
      = 2 * (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) by ring,
    div_le_div_iff₀ (mul_pos ha (by linarith)) (Real.rpow_pos_of_pos ha _)]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hkey hm
  linarith

theorem summable_norm_C0 : Summable (fun z : K => ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖) := by
  have hsum := summable_riemannXi_zeros_rpow (τ := 3 / 2) (by norm_num)
  have h := (hsum.mul_left 2).of_nonneg_of_le (fun ρ => norm_nonneg _) (fun ρ => aux_norm_term_bound ρ)
  have h' : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ‖m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))‖) := by
    simpa only [aux_m_zeroEquiv] using h
  exact (aux_zeroEquiv.summable_iff (f := fun z : K => ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖)).mp h'

theorem psi1_explicit (x : ℝ) (hx : 2 ≤ x) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      = ((x ^ 2 / 2 : ℝ) : ℂ) - ∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))
        - (Real.log (2 * Real.pi) : ℂ) * ((x - 1 : ℝ) : ℂ) - 1 / 2
        + (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1)))
        - (∑' k : ℕ, ZetaTrivialSeries.correction x k) := by
  have hxpos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hne (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    simp only [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at H
    linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨_, _, hE⟩ := explicit_formula_real x (by linarith) 1 (Or.inl zero_lt_one) hne
  have hLreal : x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ (1 : ℝ)))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_one]
    field_simp [hxpos.ne']
  have hL : (x : ℂ) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ (1 : ℝ)) : ℝ) : ℂ)
      = ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hLreal]
  have hpairE (w : ℂ) : pairE x 1 w = RealPsiAlgebra.e x w := by
    simp only [pairE, RealPsiAlgebra.e, Complex.ofReal_one, one_mul, Complex.cpow_neg_one]
  have hscaled (w : ℂ) : (x : ℂ) * RealPsiAlgebra.e x w =
      ((x : ℂ) ^ (w + 1) - 1) / (w * (w + 1)) := by
    rw [RealPsiAlgebra.e, Complex.cpow_add _ _ hx0, Complex.cpow_one, ← mul_div_assoc, mul_sub,
      mul_inv_cancel₀ hx0, mul_comm (x : ℂ) ((x : ℂ) ^ w)]
  have hA : (x : ℂ) * pairE x 1 1 = ((x ^ 2 / 2 : ℝ) : ℂ) - 1 / 2 := by
    rw [hpairE, hscaled, show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_ofNat]
    have hcast : ((x ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 / 2 := by push_cast; ring
    rw [hcast]
    ring
  have hB : (x : ℂ) * ((Real.log (2 * Real.pi) : ℂ) * ((1 - x ^ (-(1 : ℝ)) : ℝ) : ℂ))
      = (Real.log (2 * Real.pi) : ℂ) * ((x - 1 : ℝ) : ℂ) := by
    rw [Real.rpow_neg_one, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one,
      mul_left_comm, mul_sub, mul_one, mul_inv_cancel₀ hx0]
    push_cast
    ring
  have hC : (x : ℂ) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
      = (∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
        - (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))) := by
    have hterm (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
        (x : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
          = m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
            - m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
      rw [hpairE, mul_left_comm, hscaled, aux_m_zeroEquiv]
      ring
    have hsum1 : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) :=
      (aux_zeroEquiv.summable_iff (f := fun z : K =>
        m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))).mpr
        (summable_zero_term x hx)
    have hsum2 : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) :=
      (aux_zeroEquiv.summable_iff (f := fun z : K => m z / ((z : ℂ) * ((z : ℂ) + 1)))).mpr
        summable_norm_C0.of_norm
    calc (x : ℂ) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
        = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (x : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ) :=
          (tsum_mul_left).symm
      _ = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
              - m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := tsum_congr hterm
      _ = (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))
          - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := Summable.tsum_sub hsum1 hsum2
      _ = (∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
          - (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))) :=
          congrArg₂ (· - ·)
            (aux_zeroEquiv.tsum_eq (fun z : K =>
              m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))))
            (aux_zeroEquiv.tsum_eq (fun z : K => m z / ((z : ℂ) * ((z : ℂ) + 1))))
  have hD : (x : ℂ) * (∑' k : ℕ, pairE x 1 (trivZero k)) =
      ∑' k : ℕ, ZetaTrivialSeries.correction x k := by
    have hstep : (x : ℂ) * (∑' k : ℕ, pairE x 1 (trivZero k)) =
        ∑' k : ℕ, (x : ℂ) * pairE x 1 (trivZero k) := (tsum_mul_left).symm
    rw [hstep]
    exact tsum_congr fun k => by rw [hpairE, hscaled]; rfl
  have hmain := congrArg (fun z : ℂ => (x : ℂ) * z) hE
  rw [hL, mul_sub, mul_sub, mul_sub, hA, hB, hC, hD] at hmain
  rw [hmain]
  ring


noncomputable def x1 (X : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t in Set.Ioi X, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ

noncomputable def Zf (t : ℝ) : ℂ :=
  ∑' z : K, m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))

noncomputable def Tf (t : ℝ) : ℂ := ∑' k : ℕ, ZetaTrivialSeries.correction t k

noncomputable def C0 : ℂ := ∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))

lemma continuousOn_ker_Ioi : ContinuousOn ker (Set.Ioi (1 : ℝ)) := by
  intro t ht
  exact (contDiffAt_ker (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt

lemma continuousOn_ker'_Ioi : ContinuousOn ker' (Set.Ioi (1 : ℝ)) := by
  intro t ht
  exact (continuousAt_ker' (Set.mem_Ioi.mp ht)).continuousWithinAt

lemma log_ge_one {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  exact h3.trans (Real.log_le_log (by norm_num) ht)

lemma ker_pos {t : ℝ} (ht : 1 < t) : 0 < ker t := by
  unfold ker
  have h1 : 0 < Real.log t := Real.log_pos ht
  positivity

lemma ker_le_one {t : ℝ} (ht : 3 ≤ t) : ker t ≤ 1 := by
  unfold ker
  have ht1 : 1 < t := by linarith
  have hL1 : 1 ≤ Real.log t := log_ge_one ht
  rw [div_le_one (by positivity)]
  have h1 : Real.log t + 1 ≤ 2 * Real.log t := by linarith
  have h2 : 2 * Real.log t ≤ 2 * Real.log t ^ 2 := by nlinarith
  have h3 : (2 : ℝ) ≤ t ^ 2 := by nlinarith
  have h4 : 2 * Real.log t ^ 2 ≤ t ^ 2 * Real.log t ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

lemma abs_ker'_le_one {t : ℝ} (ht : 3 ≤ t) : |ker' t| ≤ 1 := by
  unfold ker'
  have ht1 : 1 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hL1 : 1 ≤ Real.log t := log_ge_one ht
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2),
    abs_of_pos (by positivity : (0 : ℝ) < t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ)),
    div_le_one (by positivity)]
  have h1 : 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2 ≤ 7 * Real.log t ^ (2 : ℕ) := by nlinarith
  have h2 : (7 : ℝ) ≤ t ^ (3 : ℕ) := by
    calc (7 : ℝ) ≤ 3 ^ (3 : ℕ) := by norm_num
      _ ≤ t ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) ht 3
  have h3 : 7 * Real.log t ^ (2 : ℕ) ≤ t ^ (3 : ℕ) * Real.log t ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : Real.log t ^ (2 : ℕ) ≤ Real.log t ^ (3 : ℕ) := by nlinarith
  have h5 : t ^ (3 : ℕ) * Real.log t ^ (2 : ℕ) ≤ t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

lemma continuousOn_cpow {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : w ≠ 0) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ w) (Set.Ioi X) := by
  intro t ht
  have hne : t ≠ 0 := by have := Set.mem_Ioi.mp ht; linarith
  exact (hasDerivAt_ofReal_cpow_const hne hw).continuousAt.continuousWithinAt

lemma norm_cpow_ofReal {t : ℝ} (ht : 0 < t) (w : ℂ) : ‖(t : ℂ) ^ w‖ = t ^ w.re := by
  rw [Complex.norm_cpow_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, Complex.arg_ofReal_of_nonneg ht.le]
  simp

lemma integrableOn_ker_cpow {X : ℝ} (hX : 3 ≤ X) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi X) volume := by
  have hXpos : 0 < X := by linarith
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have hdom : IntegrableOn (fun t : ℝ => (2 / ‖ρ‖) * t ^ (ρ.re - 2)) (Set.Ioi X) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := ρ.re - 2) (c := X) (by linarith) hXpos
    exact h.const_mul (2 / ‖ρ‖)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hk : ContinuousOn ker (Set.Ioi X) :=
      continuousOn_ker_Ioi.mono (fun t ht => by
        simp only [Set.mem_Ioi]
        have := Set.mem_Ioi.mp ht
        linarith)
    have hc := continuousOn_cpow hXpos hρne
    exact ((Complex.continuous_ofReal.comp_continuousOn hk).mul hc).div_const ρ
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have htX : X < t := Set.mem_Ioi.mp ht
    have ht3 : 3 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hlog1 : 1 ≤ Real.log t := log_ge_one ht3
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ker_pos (by linarith)), norm_cpow_ofReal htpos ρ]
    have hrw : ker t * t ^ ρ.re = ((Real.log t + 1) / (Real.log t) ^ (2 : ℕ)) * t ^ (ρ.re - 2) := by
      unfold ker
      rw [Real.rpow_sub htpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [htpos.ne', (Real.log_pos (by linarith : 1 < t)).ne']
    rw [hrw]
    have h2 : (Real.log t + 1) / (Real.log t) ^ (2 : ℕ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc ((Real.log t + 1) / (Real.log t) ^ (2 : ℕ)) * t ^ (ρ.re - 2) / ‖ρ‖
        ≤ 2 * t ^ (ρ.re - 2) / ‖ρ‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg ρ)
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg htpos.le _)
      _ = 2 / ‖ρ‖ * t ^ (ρ.re - 2) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

lemma x1_diff {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    x1 X ρ - x1 Y ρ = ∫ t in X..Y, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ := by
  have hIX : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi X) volume :=
    integrableOn_ker_cpow hX h0 h1
  have hIY : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi Y) volume :=
    integrableOn_ker_cpow (by linarith) h0 h1
  have hunion : Set.Ioi X = Set.Ioc X Y ∪ Set.Ioi Y := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ Y
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (by linarith)
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · linarith
  have hdisj : Disjoint (Set.Ioc X Y) (Set.Ioi Y) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 := Set.mem_Ioc.mp ht1
    have h2 := Set.mem_Ioi.mp ht2
    linarith
  have hIoc : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioc X Y) volume :=
    hIX.mono_set (by rw [hunion]; exact Set.subset_union_left)
  have hU : x1 X ρ = (∫ t in Set.Ioc X Y, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) + x1 Y ρ := by
    unfold x1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hIoc hIY]
  rw [hU, intervalIntegral.integral_of_le hXY]
  ring


lemma continuousOn_Zf {X Y : ℝ} (hX : 2 ≤ X) : ContinuousOn Zf (Set.Icc X Y) := by
  have hcont : ∀ z : K, ContinuousOn
      (fun t : ℝ => m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
      (Set.Icc X Y) := by
    intro z
    have hz1 : (z : ℂ) + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [z.property.1]
    have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
      intro t ht
      have hne : t ≠ 0 := by linarith [ht.1]
      exact (hasDerivAt_ofReal_cpow_const hne hz1).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hcpow).div_const _
  unfold Zf
  refine continuousOn_tsum (f := fun z : K => fun t : ℝ =>
      m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
    hcont (summable_norm_C0.mul_right (Y ^ (2 : ℝ))) ?_
  intro z t ht
  have htpos : 0 < t := by linarith [ht.1]
  rw [show m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)) =
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * (t : ℂ) ^ ((z : ℂ) + 1) by ring,
    norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re]
  have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
  have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)

lemma integral_Zf_ker' {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ∫ t in X..Y, Zf t * (ker' t : ℂ) =
      Zf Y * (ker Y : ℂ) - Zf X * (ker X : ℂ) - ∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have : Countable K := aux_zeroEquiv.symm.injective.countable
  have hz0 : ∀ z : K, (z : ℂ) ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re] at hre
    linarith [z.property.1]
  have hz1 : ∀ z : K, (z : ℂ) + 1 ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [z.property.1]
  have hcontI : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz1 z)).continuousAt.continuousWithinAt
  have hcontI' : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z : ℂ)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz0 z)).continuousAt.continuousWithinAt
  have hkerI : ContinuousOn (fun t : ℝ => (ker t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker hX2 hXY)
  have hker'I : ContinuousOn (fun t : ℝ => (ker' t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker' hX2 hXY)
  have hnormbd : ∀ z : K, ∀ t ∈ Set.Icc X Y,
      ‖(t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) := by
    intro z t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
    have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
    have h3 : |ker' t| ≤ 1 := abs_ker'_le_one (by linarith [ht.1])
    calc t ^ ((z : ℂ).re + 1) * |ker' t|
        ≤ t ^ (2 : ℝ) * |ker' t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ t ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg htpos.le _)
      _ = t ^ (2 : ℝ) := mul_one _
      _ ≤ Y ^ (2 : ℝ) := h2
  have hIbd : ∀ z : K,
      ‖∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) * (Y - X) := by
    intro z
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
      (a := X) (b := Y) (C := Y ^ (2 : ℝ)) (fun t ht => by
        rw [Set.uIoc_of_le hXY] at ht
        exact hnormbd z t (Set.Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X)] at h
    exact h
  have hIBP : ∀ z : K,
      ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
      (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
    intro z
    have hderiv : ∀ t ∈ Set.uIcc X Y,
        HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1) * (ker s : ℂ))
          (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hXY] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hc : HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1))
          (((z : ℂ) + 1) * (t : ℂ) ^ (((z : ℂ) + 1) - 1)) t :=
        hasDerivAt_ofReal_cpow_const (by linarith) (hz1 z)
      have hk : HasDerivAt (fun s : ℝ => (ker s : ℂ)) ((ker' t : ℂ)) t :=
        (hasDerivAt_ker ht1).ofReal_comp
      refine (hc.mul hk).congr_deriv ?_
      rw [show ((z : ℂ) + 1) - 1 = (z : ℂ) by ring]
      ring
    have hint : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_const.mul ((hcontI' z).mul hkerI)).add ((hcontI z).mul hker'I)
    have hftc : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hA : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact continuousOn_const.mul ((hcontI' z).mul hkerI)
    have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (hcontI z).mul hker'I
    have hsplit : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) :=
      (intervalIntegral.integral_add hA hB).trans
        (congrArg (fun w => w + ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          (intervalIntegral.integral_const_mul ((z : ℂ) + 1)
            (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))))
    have hJ : (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) =
        (z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      have hxd := x1_diff hX hXY z.property.1 z.property.2.1 (ρ := (z : ℂ))
      have hrew : (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ (z : ℂ)) / (z : ℂ)) =
          (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ) / (z : ℂ)) := by
        funext t
        ring
      rw [hrew, intervalIntegral.integral_div (z : ℂ)
        (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))] at hxd
      rw [hxd, mul_div_cancel₀ _ (hz0 z)]
    calc ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
          (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        = ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by rw [hJ]
      _ = (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := hsplit.symm
      _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hftc
  have hpt : ∀ z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) =
      m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    intro z
    have hzD : (z : ℂ) * ((z : ℂ) + 1) ≠ 0 := mul_ne_zero (hz0 z) (hz1 z)
    have h1 : (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
      calc (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          = ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
              (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by ring
        _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hIBP z
    have hA1 : (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      calc (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)))
          = ((m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1))) *
              (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by ring
        _ = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by rw [div_mul_cancel₀ _ hzD]
    calc m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))
        = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ))) := hA1.symm
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) -
            (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            rw [h1]
      _ = m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
  have hS1 : Summable (fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term Y hY2).mul_right (ker Y : ℂ)).congr (fun z => ?_)
    ring
  have hS2 : Summable (fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term X hX2).mul_right (ker X : ℂ)).congr (fun z => ?_)
    ring
  have hS3 : Summable (fun z : K => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
    Summable.of_norm_bounded (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X))) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hIbd z) (norm_nonneg _))
  have hF_int : ∀ z : K, Integrable (fun t : ℝ => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) (volume.restrict (Set.Ioc X Y)) := by
    intro z
    have hc : IntegrableOn (fun t : ℝ => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) (Set.Icc X Y) volume :=
      (continuousOn_const.mul ((hcontI z).mul hker'I)).integrableOn_Icc
    exact hc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun z : K => ∫ t in Set.Ioc X Y,
      ‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg (fun t => norm_nonneg _)) (fun z => ?_)
      (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X)))
    have hpt' : ∀ t ∈ Set.uIoc X Y,
        ‖‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖‖ ≤
          ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖ * Y ^ (2 : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le hXY] at ht
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormbd z t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ =>
        ‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖)
      (a := X) (b := Y) (C := ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖ * Y ^ (2 : ℝ)) hpt'
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hXY
        (fun t _ => norm_nonneg _)), abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X),
      mul_assoc] at hb
    rwa [← intervalIntegral.integral_of_le hXY]
  have hfun : ∀ t ∈ Set.Ioc X Y, Zf t * (ker' t : ℂ) =
      ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have h1 : Zf t * (ker' t : ℂ) =
        ∑' z : K, (m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker' t : ℂ) := by
      unfold Zf
      exact (tsum_mul_right (f := fun z : K => m z * (t : ℂ) ^ ((z : ℂ) + 1) /
        ((z : ℂ) * ((z : ℂ) + 1)))).symm
    rw [h1]
    exact tsum_congr (fun z => by ring)
  have hint : (∫ t in X..Y, Zf t * (ker' t : ℂ)) =
      ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    rw [intervalIntegral.integral_of_le hXY]
    calc (∫ t in Set.Ioc X Y, Zf t * (ker' t : ℂ))
        = ∫ t in Set.Ioc X Y, ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioc (fun t ht => hfun t ht)
      _ = ∑' z : K, ∫ t in Set.Ioc X Y, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
          (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
      _ = ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
          refine tsum_congr (fun z => ?_)
          rw [← intervalIntegral.integral_of_le hXY,
            intervalIntegral.integral_const_mul (m z / ((z : ℂ) * ((z : ℂ) + 1)))
              (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))]
  have htsum : (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) =
      (∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
      (∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
      (∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by
    calc (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)))
        = ∑' z : K, ((m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
            (m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
            ((m z / ((z : ℂ) * ((z : ℂ) + 1))) *
              ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := tsum_congr hpt
      _ = _ := by
          rw [Summable.tsum_sub (hS1.sub hS2) hS3, Summable.tsum_sub hS1 hS2]
  have hS1t : Zf Y * (ker Y : ℂ) =
      ∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) := by
    calc Zf Y * (ker Y : ℂ)
        = (∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker Y : ℂ) := rfl
      _ = ∑' z : K, (m z * (Y : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker Y : ℂ) :=
          (tsum_mul_right (f := fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) /
            ((z : ℂ) * ((z : ℂ) + 1)))).symm
      _ = ∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) :=
          tsum_congr (fun z => by ring)
  have hS2t : Zf X * (ker X : ℂ) =
      ∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) := by
    calc Zf X * (ker X : ℂ)
        = (∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker X : ℂ) := rfl
      _ = ∑' z : K, (m z * (X : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker X : ℂ) :=
          (tsum_mul_right (f := fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) /
            ((z : ℂ) * ((z : ℂ) + 1)))).symm
      _ = ∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) :=
          tsum_congr (fun z => by ring)
  rw [hint, htsum, hS1t, hS2t]
  ring

lemma summable_x1 {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    Summable (fun z : K => m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have hz0 : ∀ z : K, (z : ℂ) ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re] at hre
    linarith [z.property.1]
  have hz1 : ∀ z : K, (z : ℂ) + 1 ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [z.property.1]
  have hcontI : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz1 z)).continuousAt.continuousWithinAt
  have hcontI' : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z : ℂ)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz0 z)).continuousAt.continuousWithinAt
  have hkerI : ContinuousOn (fun t : ℝ => (ker t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker hX2 hXY)
  have hker'I : ContinuousOn (fun t : ℝ => (ker' t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker' hX2 hXY)
  have hnormbd : ∀ z : K, ∀ t ∈ Set.Icc X Y,
      ‖(t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) := by
    intro z t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
    have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
    have h3 : |ker' t| ≤ 1 := abs_ker'_le_one (by linarith [ht.1])
    calc t ^ ((z : ℂ).re + 1) * |ker' t|
        ≤ t ^ (2 : ℝ) * |ker' t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ t ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg htpos.le _)
      _ = t ^ (2 : ℝ) := mul_one _
      _ ≤ Y ^ (2 : ℝ) := h2
  have hIbd : ∀ z : K,
      ‖∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) * (Y - X) := by
    intro z
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
      (a := X) (b := Y) (C := Y ^ (2 : ℝ)) (fun t ht => by
        rw [Set.uIoc_of_le hXY] at ht
        exact hnormbd z t (Set.Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X)] at h
    exact h
  have hIBP : ∀ z : K,
      ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
      (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
    intro z
    have hderiv : ∀ t ∈ Set.uIcc X Y,
        HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1) * (ker s : ℂ))
          (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hXY] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hc : HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1))
          (((z : ℂ) + 1) * (t : ℂ) ^ (((z : ℂ) + 1) - 1)) t :=
        hasDerivAt_ofReal_cpow_const (by linarith) (hz1 z)
      have hk : HasDerivAt (fun s : ℝ => (ker s : ℂ)) ((ker' t : ℂ)) t :=
        (hasDerivAt_ker ht1).ofReal_comp
      refine (hc.mul hk).congr_deriv ?_
      rw [show ((z : ℂ) + 1) - 1 = (z : ℂ) by ring]
      ring
    have hint : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_const.mul ((hcontI' z).mul hkerI)).add ((hcontI z).mul hker'I)
    have hftc : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hA : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact continuousOn_const.mul ((hcontI' z).mul hkerI)
    have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (hcontI z).mul hker'I
    have hsplit : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) :=
      (intervalIntegral.integral_add hA hB).trans
        (congrArg (fun w => w + ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          (intervalIntegral.integral_const_mul ((z : ℂ) + 1)
            (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))))
    have hJ : (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) =
        (z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      have hxd := x1_diff hX hXY z.property.1 z.property.2.1 (ρ := (z : ℂ))
      have hrew : (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ (z : ℂ)) / (z : ℂ)) =
          (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ) / (z : ℂ)) := by
        funext t
        ring
      rw [hrew, intervalIntegral.integral_div (z : ℂ)
        (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))] at hxd
      rw [hxd, mul_div_cancel₀ _ (hz0 z)]
    calc ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
          (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        = ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by rw [hJ]
      _ = (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := hsplit.symm
      _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hftc
  have hpt : ∀ z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) =
      m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    intro z
    have hzD : (z : ℂ) * ((z : ℂ) + 1) ≠ 0 := mul_ne_zero (hz0 z) (hz1 z)
    have h1 : (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
      calc (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          = ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
              (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by ring
        _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hIBP z
    have hA1 : (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      calc (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)))
          = ((m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1))) *
              (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by ring
        _ = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by rw [div_mul_cancel₀ _ hzD]
    calc m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))
        = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ))) := hA1.symm
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) -
            (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            rw [h1]
      _ = m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
  have hS1 : Summable (fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term Y hY2).mul_right (ker Y : ℂ)).congr (fun z => ?_)
    ring
  have hS2 : Summable (fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term X hX2).mul_right (ker X : ℂ)).congr (fun z => ?_)
    ring
  have hS3 : Summable (fun z : K => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
    Summable.of_norm_bounded (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X))) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hIbd z) (norm_nonneg _))
  refine ((hS1.sub hS2).sub hS3).congr (fun z => (hpt z).symm)

lemma correction_norm_le (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    ‖ZetaTrivialSeries.correction x k‖ ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  let t : ℝ := 2*((k:ℝ)+1)
  have h : 2 ≤ t := by dsimp [t]; linarith [k.cast_nonneg (α:=ℝ)]
  have hpt : ZetaTrivialSeries.point k = ((-t:ℝ):ℂ) := by simp [ZetaTrivialSeries.point,t]
  have hpt' : ZetaTrivialSeries.point k + 1 = ((1-t:ℝ):ℂ) := by rw [hpt]; push_cast; ring
  have hu := Real.rpow_nonneg (show 0 ≤ x by linarith) (1-t)
  have hle : x^(1-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hd : 0 < t*(t-1) := mul_pos (by linarith) (by linarith)
  have hrepr : ZetaTrivialSeries.correction x k =
      (((x^(1-t) - 1)/(t*(t-1)):ℝ):ℂ) := by
    unfold ZetaTrivialSeries.correction
    rw [hpt',hpt,← Complex.ofReal_cpow (by linarith : 0 ≤ x)]
    push_cast; ring
  rw [hrepr, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_of_nonpos (by linarith : x^(1-t)-1 ≤ 0)]
  apply le_trans (b:=1/(t*(t-1)))
  · apply div_le_div_of_nonneg_right _ hd.le
    linarith
  · dsimp [t]
    have hk : 0 ≤ (k:ℝ) := k.cast_nonneg
    have hfac : 0 < 2*((k:ℝ)+1)-1 := by linarith
    field_simp [hfac]
    nlinarith

lemma continuousOn_Tf {X Y : ℝ} (hX : 1 ≤ X) : ContinuousOn Tf (Set.Icc X Y) := by
  have hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ => ZetaTrivialSeries.correction t k)
      (Set.Icc X Y) := by
    intro k
    have hw : ZetaTrivialSeries.point k + 1 ≠ 0 := by
      have hpt : ZetaTrivialSeries.point k + 1 = (((-(2 * ((k : ℝ) + 1)) + 1) : ℝ) : ℂ) := by
        unfold ZetaTrivialSeries.point
        push_cast
        ring
      rw [hpt]
      exact Complex.ofReal_ne_zero.mpr (by linarith [k.cast_nonneg (α := ℝ)])
    have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ZetaTrivialSeries.point k + 1))
        (Set.Icc X Y) := by
      intro t ht
      have hne : t ≠ 0 := by linarith [ht.1, hX]
      exact (hasDerivAt_ofReal_cpow_const hne hw).continuousAt.continuousWithinAt
    unfold ZetaTrivialSeries.correction
    exact (hcpow.sub continuousOn_const).div_const _
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hu : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    refine summable_of_sum_range_le (c := 1) (fun k => ?_) (fun N => ?_)
    · exact sub_nonneg.mpr
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [k.cast_nonneg (α := ℝ)]))
    · rw [hsum N]
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
  unfold Tf
  refine continuousOn_tsum (f := fun k : ℕ => fun t : ℝ => ZetaTrivialSeries.correction t k)
    (u := fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) hcont hu ?_
  intro n x hx
  exact correction_norm_le x (by linarith [hx.1]) n

lemma Tf_norm_le (x : ℝ) (hx : 1 ≤ x) : ‖Tf x‖ ≤ 1 := (ZetaTrivialSeries.bound x hx).2

lemma norm_E_le {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)‖ ≤ 2 * ker X := by
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hkY : ContinuousOn ker' (Set.Icc X Y) :=
    continuousOn_ker'_Ioi.mono (fun t ht => by
      have hXt : X ≤ t := ht.1
      show 1 < t
      linarith)
  have hcont : ContinuousOn (fun t : ℝ => Tf t * (ker' t : ℂ)) (Set.Icc X Y) :=
    (continuousOn_Tf hX1).mul (Complex.continuous_ofReal.comp_continuousOn hkY)
  have hint1 : IntervalIntegrable (fun t : ℝ => Tf t * (ker' t : ℂ)) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact hcont
  have hint2 : IntervalIntegrable (fun t : ℝ => ‖Tf t * (ker' t : ℂ)‖) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact continuous_norm.comp_continuousOn hcont
  have hint3 : IntervalIntegrable (fun t : ℝ => |ker' t|) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact continuous_abs.comp_continuousOn hkY
  have hnorm : ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ ≤ ∫ t in X..Y, |ker' t| := by
    calc ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖
        ≤ ∫ t in X..Y, ‖Tf t * (ker' t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hXY
      _ ≤ ∫ t in X..Y, |ker' t| := by
          refine intervalIntegral.integral_mono_on (hab := hXY) (hf := hint2) (hg := hint3) ?_
          intro t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hT : ‖Tf t‖ ≤ 1 := Tf_norm_le t (by linarith [ht.1])
          calc ‖Tf t‖ * |ker' t| ≤ 1 * |ker' t| := mul_le_mul_of_nonneg_right hT (abs_nonneg _)
            _ = |ker' t| := one_mul _
  have h1 : ‖Tf Y * (ker Y : ℂ)‖ ≤ ker Y := by
    have hkYpos : 0 < ker Y := ker_pos (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkYpos]
    calc ‖Tf Y‖ * ker Y ≤ 1 * ker Y := mul_le_mul_of_nonneg_right (Tf_norm_le Y hY1) hkYpos.le
      _ = ker Y := one_mul _
  have h2 : ‖Tf X * (ker X : ℂ)‖ ≤ ker X := by
    have hkXpos : 0 < ker X := ker_pos (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkXpos]
    calc ‖Tf X‖ * ker X ≤ 1 * ker X := mul_le_mul_of_nonneg_right (Tf_norm_le X hX1) hkXpos.le
      _ = ker X := one_mul _
  have h3 : ∫ t in X..Y, |ker' t| = ker X - ker Y := integral_abs_ker' (by linarith) hXY
  calc ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)‖
      ≤ ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ)‖ + ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ‖Tf Y * (ker Y : ℂ)‖ + ‖Tf X * (ker X : ℂ)‖ + ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ := by
        have hsub := norm_sub_le (Tf Y * (ker Y : ℂ)) (Tf X * (ker X : ℂ))
        linarith
    _ ≤ ker Y + ker X + ∫ t in X..Y, |ker' t| := by linarith
    _ = ker Y + ker X + (ker X - ker Y) := by rw [h3]
    _ = 2 * ker X := by ring

lemma endpoint_bound {X Y : ℝ} (hX : (90000000000 : ℝ) ≤ X) (hXY : X ≤ Y) :
    Real.log (2 * Real.pi) * (gker X - gker Y) + 2 * ker X ≤ 2 * gker X := by
  have hlog19 : Real.log (2 * Real.pi) ≤ 1.9 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 := Real.sum_le_exp_of_nonneg (x := (1.9 : ℝ)) (by norm_num) 6
    have h2 : (6.3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1.9 : ℝ) ^ i / ((Nat.factorial i : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [Real.pi_lt_d2]
  have hlog0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hX1 : 1 < X := by linarith
  have hY1 : 1 < Y := by linarith
  have hgX : 0 ≤ gker X := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hX1)).le
  have hgY : 0 ≤ gker Y := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hY1)).le
  have hker : 2 * ker X ≤ (1 / 20) * gker X := by
    have hL1 : 1 ≤ Real.log X := log_ge_one (by linarith)
    have hLpos : 0 < Real.log X := by linarith
    have hXpos : 0 < X := by linarith
    have hkey : 40 * (Real.log X + 1) ≤ X * Real.log X := by
      have hA : 40 * (Real.log X + 1) ≤ 80 * Real.log X := by linarith
      have hB : 80 * Real.log X ≤ X * Real.log X :=
        mul_le_mul_of_nonneg_right (by linarith : (80 : ℝ) ≤ X) (by linarith)
      linarith
    have h1 : 0 < X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ) :=
      mul_pos (pow_pos hXpos 2) (pow_pos hLpos 2)
    have h2 : 0 < 20 * (X * Real.log X) := by positivity
    have hXL : 0 ≤ X * Real.log X := (mul_pos hXpos hLpos).le
    have hrw1 : 2 * ker X = (2 * (Real.log X + 1)) / (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by
      unfold ker; ring
    have hrw2 : (1 / 20 : ℝ) * gker X = 1 / (20 * (X * Real.log X)) := by
      unfold gker; ring
    rw [hrw1, hrw2, div_le_div_iff₀ h1 h2]
    calc 2 * (Real.log X + 1) * (20 * (X * Real.log X))
        = 40 * (Real.log X + 1) * (X * Real.log X) := by ring
      _ ≤ (X * Real.log X) * (X * Real.log X) := mul_le_mul_of_nonneg_right hkey hXL
      _ = 1 * (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by ring
  have hmain : Real.log (2 * Real.pi) * (gker X - gker Y) ≤ 1.9 * gker X := by
    have hsub : gker X - gker Y ≤ gker X := by linarith
    calc Real.log (2 * Real.pi) * (gker X - gker Y)
        ≤ Real.log (2 * Real.pi) * gker X := mul_le_mul_of_nonneg_left hsub hlog0
      _ ≤ 1.9 * gker X := mul_le_mul_of_nonneg_right hlog19 hgX
  linarith

noncomputable def Af (t : ℝ) : ℂ := ((t ^ 2 / 2 : ℝ) : ℂ)

noncomputable def gf (t : ℝ) : ℂ :=
  -(Real.log (2 * Real.pi) : ℂ) * ((t - 1 : ℝ) : ℂ) - 1 / 2 + C0

lemma psi1c_eq {t : ℝ} (ht : 2 ≤ t) : (psi1 t : ℂ) = Af t - Zf t + gf t - Tf t := by
  have h := psi1_explicit t ht
  unfold Af gf Zf Tf C0 psi1
  rw [h]
  ring

lemma ibp_complex {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ((Chebyshev.psi t * ker t : ℝ) : ℂ) =
      (psi1 b : ℂ) * (ker b : ℂ) - (psi1 a : ℂ) * (ker a : ℂ) -
        ∫ t in a..b, ((psi1 t * ker' t : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h := congrArg (fun z : ℝ => (z : ℂ)) (ibp ha hab)
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using h

lemma integral_sq_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2 / 2) * ker' t =
      (b ^ 2 / 2) * ker b - (a ^ 2 / 2) * ker a - ∫ t in a..b, t * ker t := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 * ker t) (x * ker x + x ^ 2 / 2 * ker' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      convert h using 1
      ring
    exact h1.mul (hasDerivAt_ker (by linarith [hx.1]))
  have hA : IntervalIntegrable (fun x : ℝ => x * ker x) volume a b :=
    (continuousOn_id.mul (continuousOn_ker ha hab)).intervalIntegrable
  have hB : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2 * ker' x) volume a b :=
    (((continuousOn_id.pow 2).div_const 2).mul (continuousOn_ker' ha hab)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hA.add hB)
  rw [intervalIntegral.integral_add hA hB] at h
  linarith

lemma integral_Af_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Af t * (ker' t : ℂ) =
      Af b * (ker b : ℂ) - Af a * (ker a : ℂ) - ∫ t in a..b, ((t * ker t : ℝ) : ℂ) := by
  have e1 : (∫ t in a..b, Af t * (ker' t : ℂ)) =
      ∫ t in a..b, (((t ^ 2 / 2) * ker' t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold Af
    push_cast
    ring
  rw [e1, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h := congrArg (fun z : ℝ => (z : ℂ)) (integral_sq_ker' ha hab)
  unfold Af
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    using h

lemma hasDerivAt_gf {t : ℝ} : HasDerivAt gf (-(Real.log (2 * Real.pi) : ℂ)) t := by
  unfold gf
  have h1 : HasDerivAt (fun y : ℝ => ((y - 1 : ℝ) : ℂ)) 1 t :=
    ((hasDerivAt_id' t).sub_const 1).ofReal_comp
  have h2 := (hasDerivAt_const t (-(Real.log (2 * Real.pi) : ℂ))).mul h1
  have h3 := (h2.sub_const ((1 : ℂ) / 2)).add_const C0
  convert h3 using 1
  ring

lemma integral_gf_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, gf t * (ker' t : ℂ) =
      gf b * (ker b : ℂ) - gf a * (ker a : ℂ) +
        (Real.log (2 * Real.pi) : ℂ) * ((gker a - gker b : ℝ) : ℂ) := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => gf t * (ker t : ℂ))
      (-(Real.log (2 * Real.pi) : ℂ) * (ker x : ℂ) + gf x * (ker' x : ℂ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_gf.mul ((hasDerivAt_ker (by linarith [hx.1])).ofReal_comp)
  have hg : ContinuousOn gf (Set.uIcc a b) := by
    unfold gf
    exact (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.sub continuousOn_const)).const_mul _).sub continuousOn_const).add
      continuousOn_const
  have hA : IntervalIntegrable (fun x : ℝ => -(Real.log (2 * Real.pi) : ℂ) * (ker x : ℂ))
      volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker ha hab)).const_mul
      (-(Real.log (2 * Real.pi) : ℂ))).intervalIntegrable
  have hB : IntervalIntegrable (fun x : ℝ => gf x * (ker' x : ℂ)) volume a b :=
    (hg.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker' ha hab))).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hA.add hB)
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul] at h
  have hker : (∫ t in a..b, (ker t : ℂ)) = ((gker a - gker b : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_ker ha hab]
  rw [hker] at h
  linear_combination h

lemma main_identity {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ((-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) : ℂ) =
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (Real.log (2 * Real.pi) : ℂ) * ((gker X - gker Y : ℝ) : ℂ) +
        (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have hIψ : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t * ker t) volume X Y :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (continuousOn_ker hX2 hXY)
  have hIt : IntervalIntegrable (fun t : ℝ => t * ker t) volume X Y :=
    (continuousOn_id.mul (continuousOn_ker hX2 hXY)).intervalIntegrable
  have hreal : (-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) =
      -(∫ t in X..Y, Chebyshev.psi t * ker t) + ∫ t in X..Y, t * ker t := by
    have hsub : (∫ t in X..Y, (Chebyshev.psi t - t) * ker t) =
        (∫ t in X..Y, Chebyshev.psi t * ker t) - ∫ t in X..Y, t * ker t := by
      rw [← intervalIntegral.integral_sub hIψ hIt]
      exact intervalIntegral.integral_congr fun t _ => by ring
    linarith
  have hstep : ((-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) : ℂ) =
      -((psi1 Y : ℂ) * (ker Y : ℂ) - (psi1 X : ℂ) * (ker X : ℂ) -
          ∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ)) +
        ∫ t in X..Y, ((t * ker t : ℝ) : ℂ) := by
    have hr := congrArg (fun z : ℝ => (z : ℂ)) hreal
    have hi := ibp_complex hX2 hXY
    have e : (∫ t in X..Y, ((psi1 t * ker' t : ℝ) : ℂ)) =
        ∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast
      ring
    rw [e] at hi
    rw [hr, Complex.ofReal_add, Complex.ofReal_neg]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal, hi]
  have hcongr : (∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ)) =
      ∫ t in X..Y, (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hXY] at ht
    rw [psi1c_eq (by linarith [ht.1])]
  have hIA : IntervalIntegrable (fun t : ℝ => Af t * (ker' t : ℂ)) volume X Y :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).div_const 2)).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker' hX2 hXY))).intervalIntegrable
  have hk' : ContinuousOn ker' (Set.Icc X Y) := by
    rw [← Set.uIcc_of_le hXY]
    exact continuousOn_ker' hX2 hXY
  have hIZ : IntervalIntegrable (fun t : ℝ => Zf t * (ker' t : ℂ)) volume X Y := by
    have h1 : ContinuousOn (fun t : ℝ => Zf t * (ker' t : ℂ)) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_Zf hX2).mul (Complex.continuous_ofReal.comp_continuousOn hk')
    exact h1.intervalIntegrable
  have hIg : IntervalIntegrable (fun t : ℝ => gf t * (ker' t : ℂ)) volume X Y := by
    have hg : ContinuousOn gf (Set.uIcc X Y) := by
      unfold gf
      exact (((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.sub continuousOn_const)).const_mul _).sub continuousOn_const).add
        continuousOn_const
    exact (hg.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_ker' hX2 hXY))).intervalIntegrable
  have hIT : IntervalIntegrable (fun t : ℝ => Tf t * (ker' t : ℂ)) volume X Y := by
    have h1 : ContinuousOn (fun t : ℝ => Tf t * (ker' t : ℂ)) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_Tf (by linarith)).mul (Complex.continuous_ofReal.comp_continuousOn hk')
    exact h1.intervalIntegrable
  have hsplit : (∫ t in X..Y, (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ)) =
      (∫ t in X..Y, Af t * (ker' t : ℂ)) + (∫ t in X..Y, gf t * (ker' t : ℂ)) -
        ((∫ t in X..Y, Zf t * (ker' t : ℂ)) + ∫ t in X..Y, Tf t * (ker' t : ℂ)) := by
    have e1 : (fun t : ℝ => (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ)) =
        fun t : ℝ => (Af t * (ker' t : ℂ) + gf t * (ker' t : ℂ)) -
          (Zf t * (ker' t : ℂ) + Tf t * (ker' t : ℂ)) := by
      ext t
      ring
    rw [e1, intervalIntegral.integral_sub (hIA.add hIg) (hIZ.add hIT),
      intervalIntegral.integral_add hIA hIg, intervalIntegral.integral_add hIZ hIT]
  rw [hstep, hcongr, hsplit, integral_Af_ker' hX2 hXY, integral_gf_ker' hX2 hXY,
    integral_Zf_ker' hX hXY, psi1c_eq hY2, psi1c_eq hX2]
  ring

lemma main_real {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    -∫ t in X..Y, (Chebyshev.psi t - t) * ker t ≤
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))).re +
        Real.log (2 * Real.pi) * (gker X - gker Y) + 2 * ker X := by
  have h := congrArg Complex.re (main_identity hX hXY)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at h
  have hE : (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)).re ≤
      2 * ker X := by
    have h1 := norm_E_le hX hXY
    have h2 := Complex.re_le_norm (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) -
      ∫ t in X..Y, Tf t * (ker' t : ℂ))
    linarith
  linarith

lemma main_bound {X Y : ℝ} (hX : (90000000000 : ℝ) ≤ X) (hXY : X ≤ Y) :
    -∫ t in X..Y, (Chebyshev.psi t - t) * ker t ≤
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))).re + 2 * gker X := by
  have h1 := main_real (by linarith : 3 ≤ X) hXY
  have h2 := endpoint_bound hX hXY
  linarith


abbrev lowZ : Type :=
  { z : ℂ // (0 : ℝ) < z.re ∧ z.re < (1 : ℝ) ∧ riemannZeta z = (0 : ℂ) ∧
    |z.im| < (3000000000000 : ℝ) }

abbrev highZ : Type :=
  { z : ℂ // (0 : ℝ) < z.re ∧ z.re < (1 : ℝ) ∧ riemannZeta z = (0 : ℂ) ∧
    (3000000000000 : ℝ) ≤ |z.im| }

noncomputable def splitTo (z : K) : lowZ ⊕ highZ :=
  if h : |(z : ℂ).im| < (3000000000000 : ℝ) then
    Sum.inl ⟨z, z.property.1, z.property.2.1, z.property.2.2, h⟩
  else Sum.inr ⟨z, z.property.1, z.property.2.1, z.property.2.2, not_lt.mp h⟩

noncomputable def splitInv (s : lowZ ⊕ highZ) : K :=
  Sum.casesOn s (fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩)
    (fun b => ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1⟩)

noncomputable def splitEquiv : K ≃ lowZ ⊕ highZ :=
  { toFun := splitTo
    invFun := splitInv
    left_inv := fun z => by
      dsimp only [splitTo, splitInv]
      split_ifs <;> rfl
    right_inv := fun s => by
      cases s with
      | inl a =>
        dsimp only [splitTo, splitInv]
        split_ifs with h
        · rfl
        · exact absurd a.property.2.2.2 h
      | inr b =>
        dsimp only [splitTo, splitInv]
        split_ifs with h
        · exact absurd h (by linarith [b.property.2.2.2])
        · rfl }

lemma tsum_split {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) =
      (∑' z : lowZ, ((analyticOrderNatAt riemannZeta (z : ℂ) : ℕ) : ℂ) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
      (∑' z : highZ, ((analyticOrderNatAt riemannZeta (z : ℂ) : ℕ) : ℂ) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) := by
  let G : lowZ ⊕ highZ → ℂ := fun s => Sum.casesOn s
    (fun a => ((analyticOrderNatAt riemannZeta (a : ℂ) : ℕ) : ℂ) * (x1 X (a : ℂ) - x1 Y (a : ℂ)))
    (fun b => ((analyticOrderNatAt riemannZeta (b : ℂ) : ℕ) : ℂ) * (x1 X (b : ℂ) - x1 Y (b : ℂ)))
  have hG : ∀ z : K, G (splitEquiv z) = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
    intro z
    simp only [splitEquiv, Equiv.coe_fn_mk, splitTo, G]
    split_ifs <;> rfl
  have h1 : Summable (G ∘ splitEquiv) := by
    have h2 : G ∘ splitEquiv = fun z : K => m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := funext hG
    rw [h2]
    exact summable_x1 hX hXY
  have hGsum : Summable G := (splitEquiv.summable_iff (f := G)).mp h1
  calc (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)))
      = ∑' z : K, G (splitEquiv z) := tsum_congr fun z => (hG z).symm
    _ = ∑' s : lowZ ⊕ highZ, G s := splitEquiv.tsum_eq G
    _ = (∑' a : lowZ, G (Sum.inl a)) + ∑' b : highZ, G (Sum.inr b) :=
        (hGsum.comp_injective Sum.inl_injective).tsum_sum (hGsum.comp_injective Sum.inr_injective)
    _ = _ := rfl

end Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux

theorem Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae :
    have x1 : ℝ → ℂ → ℂ := fun (x1 : ℝ) (x2 : ℂ) => ∫ (x3 : ℝ) in Set.Ioi x1, ↑((Real.log x3 + (1 : ℝ)) / (x3 ^ (2 : ℕ) * Real.log x3 ^ (2 : ℕ))) * ↑x3 ^ x2 / x2; let x2 : Type := { x2 : ℂ // (0 : ℝ) < x2.re ∧ x2.re < (1 : ℝ) ∧ riemannZeta x2 = (0 : ℂ) ∧ |x2.im| < (3000000000000 : ℝ) }; let x3 : Type := { x3 : ℂ // (0 : ℝ) < x3.re ∧ x3.re < (1 : ℝ) ∧ riemannZeta x3 = (0 : ℂ) ∧ (3000000000000 : ℝ) ≤ |x3.im| }; ∀ (x4 : ℝ), (90000000000 : ℝ) ≤ x4 → x4 ≤ (10 : ℝ) ^ (12 : ℕ) → -∫ (x7 : ℝ) in x4..(10 : ℝ) ^ (19 : ℕ), (Chebyshev.psi x7 - x7) * (Real.log x7 + (1 : ℝ)) / (x7 ^ (2 : ℕ) * Real.log x7 ^ (2 : ℕ)) ≤ (∑' (x7 : x2), ↑(analyticOrderNatAt riemannZeta ↑x7) * (x1 x4 ↑x7 - x1 ((10 : ℝ) ^ (19 : ℕ)) ↑x7)).re + (∑' (x7 : x3), ↑(analyticOrderNatAt riemannZeta ↑x7) * (x1 x4 ↑x7 - x1 ((10 : ℝ) ^ (19 : ℕ)) ↑x7)).re + (2 : ℝ) / (x4 * Real.log x4) := by
  intro x1f low high x4 hX hX12
  have hY : x4 ≤ (10 : ℝ) ^ (19 : ℕ) := by
    calc x4 ≤ (10 : ℝ) ^ (12 : ℕ) := hX12
      _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have h := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_bound hX hY
  have h2 : (∫ t in x4..(10 : ℝ) ^ (19 : ℕ),
        (Chebyshev.psi t - t) * Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker t) =
      ∫ (x7 : ℝ) in x4..(10 : ℝ) ^ (19 : ℕ),
        (Chebyshev.psi x7 - x7) * (Real.log x7 + (1 : ℝ)) /
          (x7 ^ (2 : ℕ) * Real.log x7 ^ (2 : ℕ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    ring
  rw [h2, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.tsum_split (by linarith : 3 ≤ x4) hY] at h
  simp only [Complex.add_re] at h
  have hg : 2 * Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.gker x4 = (2 : ℝ) / (x4 * Real.log x4) := by
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.gker
    rw [mul_one_div]
  rw [hg] at h
  exact h
