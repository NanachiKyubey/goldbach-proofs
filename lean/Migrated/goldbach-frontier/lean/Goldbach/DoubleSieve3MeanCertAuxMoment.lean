import Goldbach.DoubleSieve3MeanCertAuxPoly

/-! Double sieve 3, module C2: volume and moments of the truncated cubes `{v ∈ [0,1]^k : Σ v ≤ m}`
(Lemma M2).  Truncated powers `pp n x = x₊ⁿ` (`pp 0` is the indicator `1[x ≥ 0]`), the Irwin–Hall
formula `∫_{[0,1]^k} pp n (r - Σ v) = n!/(n+k)! Σ_i (-1)^i C(k,i) pp (n+k) (r - i)` (`unest_pp`), the
position symmetry `k ∫ (v₁ - 1/2) Λ = ∫ Λ·(r - y - k/2)` (`unest_ctr_sym`, from the swap lemma), and the
frozen `ds3VolC`, `ds3MomC` for `k ≤ 4`, `1 ≤ m < k` (`cut_moments`). -/

namespace Goldbach.DoubleSieve3MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- Truncated power `x₊ⁿ` (with `pp 0 x = 1[0 ≤ x]`). -/
def pp (n : ℕ) (x : ℝ) : ℝ := if 0 ≤ x then x ^ n else 0

lemma pp_LOK (n : ℕ) : LOK (pp n) := (LOK.of_continuous (continuous_pow n)).ind 0

lemma pp_succ_eq (n : ℕ) : pp (n + 1) = fun x => (max x 0) ^ (n + 1) := by
  funext x
  simp only [pp]
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h), zero_pow (Nat.succ_ne_zero n)]

lemma pp_succ_continuous (n : ℕ) : Continuous (pp (n + 1)) := by
  rw [pp_succ_eq]
  exact (continuous_id.max continuous_const).pow _

lemma pp_zero_mul (x : ℝ) : pp 0 x * x = pp 1 x := by
  simp only [pp]
  split_ifs <;> simp

lemma LOK.iint {Λ : ℝ → ℝ} (h : LOK Λ) (a b : ℝ) : IntervalIntegrable Λ volume a b := by
  obtain ⟨M, hM⟩ := h.bdd (min a b) (max a b)
  rw [intervalIntegrable_iff]
  have hfin : volume (Ι a b) ≠ ⊤ :=
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  refine Measure.integrableOn_of_bounded (M := M) hfin h.meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_)
  have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
  rw [Real.norm_eq_abs]
  exact hM x hx'

private lemma pp_hasDerivWithin (n : ℕ) (x : ℝ) :
    HasDerivWithinAt (fun y => pp (n + 1) y / ((n : ℝ) + 1)) (pp n x) (Ioi x) x := by
  by_cases hx : 0 ≤ x
  · have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hd : HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x :=
      ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv (by
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp)
    have heq : pp n x = x ^ n := by simp [pp, hx]
    rw [heq]
    refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · have : 0 ≤ y := hx.trans (le_of_lt hy)
      simp [pp, this]
    · simp [pp, hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    have heq : pp n x = 0 := by simp [pp, hx]
    rw [heq]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_ |>.hasDerivWithinAt
    filter_upwards [Iio_mem_nhds hx'] with y hy
    have : ¬ 0 ≤ y := not_le.2 hy
    simp [pp, this]

lemma pp_integral (n : ℕ) (z : ℝ) :
    ∫ v in (0:ℝ)..1, pp n (z - v) = (pp (n + 1) z - pp (n + 1) (z - 1)) / ((n : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (pp n) z, sub_zero]
  have hcont : ContinuousOn (fun y => pp (n + 1) y / ((n : ℝ) + 1)) (Icc (z - 1) z) :=
    ((pp_succ_continuous n).div_const _).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith) hcont
    (fun x _ => pp_hasDerivWithin n x) ((pp_LOK n).iint _ _), sub_div]

private lemma pascal_sum (k : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * (g i - g (i + 1)) =
      ∑ i ∈ Finset.range (k + 2), (-1:ℝ) ^ i * ((k + 1).choose i : ℝ) * g i := by
  have hG : ∑ i ∈ Finset.range (k + 2), (-1:ℝ) ^ i * (k.choose i : ℝ) * g i =
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * g i := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hR := Finset.sum_range_succ' (fun i => (-1:ℝ) ^ i * ((k + 1).choose i : ℝ) * g i) (k + 1)
  have hG' := Finset.sum_range_succ' (fun i => (-1:ℝ) ^ i * (k.choose i : ℝ) * g i) (k + 1)
  rw [hR]
  simp only [Nat.choose_succ_succ', Nat.cast_add, pow_succ, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_one] at hG' ⊢
  rw [hG] at hG'
  have hsplit : ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (-1) * ((k.choose i : ℝ) +
      (k.choose (i + 1) : ℝ)) * g (i + 1) =
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (-1) * (k.choose (i + 1) : ℝ) * g (i + 1) -
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * g (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  have hL : ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * (g i - g (i + 1)) =
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * g i -
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * g (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL]
  linarith only [hG']

/-- The Irwin–Hall formula for truncated powers. -/
lemma unest_pp (n k : ℕ) (r : ℝ) :
    unest (pp n) (ones k) r = (n.factorial : ℝ) / ((n + k).factorial : ℝ) *
      ∑ i ∈ Finset.range (k + 1), (-1:ℝ) ^ i * (k.choose i : ℝ) * pp (n + k) (r - i) := by
  induction k generalizing r with
  | zero =>
    have h : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [ones, h]
  | succ k ih =>
    rw [ones_succ, unest_one_cons]
    simp only [ih]
    set C : ℝ := (n.factorial : ℝ) / ((n + k).factorial : ℝ)
    have hint : ∀ i ∈ Finset.range (k + 1), IntervalIntegrable
        (fun v => (-1:ℝ) ^ i * (k.choose i : ℝ) * pp (n + k) (r - v - i)) volume 0 1 := by
      intro i _
      have := iint_shift ((pp_LOK (n + k)).comp_sub (i : ℝ)) r
      exact this.const_mul _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (∫ v in (0:ℝ)..1, (-1:ℝ) ^ i * (k.choose i : ℝ) * pp (n + k) (r - v - i)) =
          (-1:ℝ) ^ i * (k.choose i : ℝ) * ((pp (n + k + 1) (r - i) - pp (n + k + 1) (r - (i + 1 : ℕ))) /
            ((n + k : ℕ) + 1 : ℝ)) := by
      intro i _
      rw [intervalIntegral.integral_const_mul]
      have heq : ∀ v ∈ uIcc (0:ℝ) 1, pp (n + k) (r - v - i) = pp (n + k) ((r - i) - v) :=
        fun v _ => by rw [sub_right_comm]
      rw [intervalIntegral.integral_congr heq, pp_integral]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hterm]
    have hpas := pascal_sum k (fun i => pp (n + k + 1) (r - i))
    have hfac : ((n + (k + 1)).factorial : ℝ) = ((n + k : ℕ) + 1 : ℝ) * ((n + k).factorial : ℝ) := by
      rw [show n + (k + 1) = (n + k) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have hpos : (0:ℝ) < ((n + k).factorial : ℝ) := by positivity
    have hpos' : (0:ℝ) < ((n + k : ℕ) + 1 : ℝ) := by positivity
    rw [show n + (k + 1) = n + k + 1 by ring] at hfac ⊢
    rw [← hpas, hfac, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C]
    field_simp

/-- The centred moment at the first position, symmetrized over the positions (swap lemma). -/
lemma unest_ctr_sym {Λ : ℝ → ℝ} (hΛ : LOK Λ) (k : ℕ) (r : ℝ) :
    ((k + 1 : ℕ) : ℝ) * unest Λ (ctr :: ones k) r =
      unest (fun y => Λ y * (r - y - ((k + 1 : ℕ) : ℝ) / 2)) (ones (k + 1)) r := by
  induction k generalizing r with
  | zero =>
    rw [ones_succ, unest_one_cons, unest_cons]
    simp only [ones, List.replicate_zero, unest_nil, Nat.zero_add, Nat.cast_one, one_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [ctr]
    ring
  | succ k ih =>
    have hctr : ∀ q ∈ ctr :: ones k, WOK q := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ctr_WOK
      · exact ones_WOK k q hq
    have hJ : LOK (unest Λ (ctr :: ones k)) := unest_LOK hΛ hctr
    have hswap : unest Λ (ctr :: one :: ones k) r = unest Λ (one :: ctr :: ones k) r :=
      unest_swap hΛ ctr_WOK one_WOK (ones_WOK k) r
    calc ((k + 1 + 1 : ℕ) : ℝ) * unest Λ (ctr :: ones (k + 1)) r
        = unest Λ (ctr :: ones (k + 1)) r + ((k + 1 : ℕ) : ℝ) * unest Λ (one :: ctr :: ones k) r := by
          rw [← hswap, ones_succ]
          push_cast
          ring
      _ = ∫ v in (0:ℝ)..1, (ctr v * unest Λ (ones (k + 1)) (r - v) +
            ((k + 1 : ℕ) : ℝ) * unest Λ (ctr :: ones k) (r - v)) := by
          rw [unest_cons, unest_one_cons, ← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (iint_unest hΛ (ones_WOK _) ctr_WOK r)
              ((iint_shift hJ r).const_mul _)]
      _ = ∫ v in (0:ℝ)..1, unest (fun y => Λ y * (r - y - ((k + 1 + 1 : ℕ) : ℝ) / 2))
            (ones (k + 1)) (r - v) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          have h1 : LOK fun y => ctr v * Λ y := (LOK.const _).mul hΛ
          have h2 : LOK fun y => Λ y * (r - v - y - ((k + 1 : ℕ) : ℝ) / 2) :=
            hΛ.mul (LOK.of_continuous (continuous_const.sub continuous_id |>.sub continuous_const))
          rw [ih (r - v), ← unest_const_mul, ← unest_add h1 h2 (ones (k + 1)) (ones_WOK _) (r - v)]
          refine unest_congr _ _ fun y _ => ?_
          simp only [ctr]
          push_cast
          ring
      _ = _ := by rw [ones_succ (k + 1), unest_one_cons]

/-- Volume and centred first moment of `{v ∈ [0,1]^k : Σ v ≤ m}` for the cut boxes
(`k ≤ 4`, `1 ≤ m < k`): the frozen `ds3VolC` and `ds3MomC`. -/
lemma cut_moments {k m : ℕ} (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    unest (pp 0) (ones k) (m : ℝ) = ((ds3VolC k m : ℚ) : ℝ) ∧
    ((m : ℝ) - k / 2) * unest (pp 0) (ones k) m - unest (pp 1) (ones k) m =
      k * (((ds3MomC k m / k - ds3VolC k m / 2 : ℚ) : ℝ)) := by
  rw [unest_pp, unest_pp]
  interval_cases k <;> interval_cases m <;>
    norm_num [ds3VolC, ds3MomC, pp, Finset.sum_range_succ, List.range_succ, Nat.choose,
      Nat.factorial]

end

end Goldbach.DoubleSieve3MeanCert
