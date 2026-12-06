import Goldbach.DoubleSieve4MeanCertAuxSplit

/-! Double sieve 4, module C2: the exact factors of Lemma M1.  `L(m) = ∫₀¹ dv/(m+v) = log(1 + 1/m)`
with the rational bounds `ds4LogLo m ≤ L(m) ≤ ds4LogHi m` (`log(1 + 1/m) = 2 artanh y`,
`y = 1/(2m+1)`, the series of `Real.hasSum_log_one_add_inv`), the first moment
`∫₀¹ v dv/(m+v) = 1 - m L(m)`, the centred moment `ξ(m) = (m + 1/2) L(m) - 1 ∈ [0, ds4XHi m]`, and the
nested integral of an affine leaf with the weights `1/(m_i + v)`. -/

namespace Goldbach.DoubleSieve4MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- `L(m) = log(1 + 1/m)`. -/
def Lg (m : ℕ) : ℝ := Real.log (1 + 1 / (m : ℝ))

/-- First moment `∫₀¹ v dv/(m+v) = 1 - m L(m)`. -/
def Mu (m : ℕ) : ℝ := 1 - (m : ℝ) * Lg m

lemma integral_cellW {m : ℕ} (hm : 1 ≤ m) : ∫ v in (0:ℝ)..1, cellW m v = Lg m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := intervalIntegral.integral_comp_add_left (fun x : ℝ => 1 / x) (a := 0) (b := 1) (m : ℝ)
  simp only [cellW]
  rw [h, add_zero, integral_one_div_of_pos hm' (by linarith only [hm']), Lg]
  congr 1
  field_simp

lemma integral_v_cellW {m : ℕ} (hm : 1 ≤ m) : ∫ v in (0:ℝ)..1, v * cellW m v = Mu m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc : ContinuousOn (cellW m) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun v hv => ?_
    have := hv.1
    positivity
  have hI : IntervalIntegrable (cellW m) volume 0 1 := hc.intervalIntegrable
  have heq : ∀ v ∈ uIcc (0:ℝ) 1, v * cellW m v = 1 - (m : ℝ) * cellW m v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have hpos : (0:ℝ) < (m:ℝ) + v := by have := hv.1; positivity
    simp only [cellW]
    field_simp
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub intervalIntegrable_const
    (hI.const_mul _), intervalIntegral.integral_const_mul, integral_cellW hm, Mu]
  simp

lemma Lg_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Lg m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  exact Real.log_pos (by have : 0 < 1 / (m:ℝ) := by positivity
                         linarith)

/-! ### The rational bounds of `L(m)` -/

private lemma y_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < 1 / (2 * (m:ℝ) + 1) ∧ 1 / (2 * (m:ℝ) + 1) < 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

lemma log_bounds {m : ℕ} (hm : 1 ≤ m) :
    ((ds4LogLo m : ℚ) : ℝ) ≤ Lg m ∧ Lg m ≤ ((ds4LogHi m : ℚ) : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hy0, hy1⟩ := y_bounds hm
  set y : ℝ := 1 / (2 * (m:ℝ) + 1) with hy
  have hS := Real.hasSum_log_one_add_inv hm'
  have hLg : Real.log (1 + (m:ℝ)⁻¹) = Lg m := by rw [Lg, one_div]
  rw [hLg] at hS
  set t : ℕ → ℝ := fun k => 2 * (1 / (2 * (k:ℝ) + 1)) * y ^ (2 * k + 1) with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => by simp only [ht]; positivity
  have hLo : ((ds4LogLo m : ℚ) : ℝ) = ∑ k ∈ Finset.range 2, t k := by
    simp only [ds4LogLo, Finset.sum_range_succ, Finset.sum_range_zero, ht, hy]
    push_cast
    ring
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg1 : HasSum (fun k : ℕ => 2 / 5 * y * (y ^ 2) ^ k) (2 / 5 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / 5 * y)
  let d : ℕ → ℝ := fun k => if k < 2 then (2 / (2 * (k:ℝ) + 1) - 2 / 5) * y ^ (2 * k + 1) else 0
  have hg2 : HasSum d (∑ k ∈ Finset.range 2, d k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp only [d, if_neg (by omega : ¬ k < 2)]
  have hg := hg1.add hg2
  have hle : ∀ k, t k ≤ 2 / 5 * y * (y ^ 2) ^ k + d k := by
    intro k
    have hp : y ^ (2 * k + 1) = y * (y ^ 2) ^ k := by rw [← pow_mul, pow_succ]; ring
    simp only [ht, d]
    split_ifs with hk
    · rw [hp]; ring_nf; exact le_refl _
    · rw [hp, add_zero]
      have hk' : (5:ℝ) ≤ 2 * (k:ℝ) + 1 := by
        have : (2:ℝ) ≤ k := by exact_mod_cast (not_lt.1 hk)
        linarith
      have hyk : 0 ≤ y * (y ^ 2) ^ k := by positivity
      have h25 : 2 * (1 / (2 * (k:ℝ) + 1)) ≤ 2 / 5 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      nlinarith
  refine ⟨hLo ▸ sum_le_hasSum (Finset.range 2) (fun k _ => ht0 k) hS, ?_⟩
  refine (hasSum_le hle hS hg).trans_eq ?_
  have hHi : ((ds4LogHi m : ℚ) : ℝ) = 2*y + 2*y^3/3 + 2*y^5/(5*(1 - y^2)) := by
    simp only [ds4LogHi]
    push_cast
    rw [← hy]
  have hd : ∑ k ∈ Finset.range 2, d k = (2 - 2/5)*y + (2/3 - 2/5)*y^3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, d]
    norm_num
  rw [hHi, hd]
  have h1 : 1 - y^2 ≠ 0 := by linarith
  field_simp
  ring

/-! ### The centred moment `ξ(m) = (m + 1/2) L(m) - 1` -/

def Xi (m : ℕ) : ℝ := ((m : ℝ) + 1/2) * Lg m - 1

lemma Xi_eq (m : ℕ) : Lg m / 2 - Mu m = Xi m := by
  simp only [Xi, Mu]
  ring

lemma Xi_bounds {m : ℕ} (hm : 1 ≤ m) : 0 ≤ Xi m ∧ Xi m ≤ ((ds4XHi m : ℚ) : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hlo, hhi⟩ := log_bounds hm
  have hc : (0:ℝ) < (m:ℝ) + 1/2 := by positivity
  have h2 : (2 * (m:ℝ) + 1) ≠ 0 := by positivity
  have hy2 : (1:ℝ) - (1 / (2 * (m:ℝ) + 1)) ^ 2 ≠ 0 := by
    obtain ⟨hy0, hy1⟩ := y_bounds hm
    nlinarith
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hc.le
    have heq : ((m:ℝ) + 1/2) * ((ds4LogLo m : ℚ) : ℝ) - 1 = (1 / (2 * (m:ℝ) + 1)) ^ 2 / 3 := by
      simp only [ds4LogLo]
      push_cast
      field_simp
      ring
    have : 0 ≤ (1 / (2 * (m:ℝ) + 1)) ^ 2 / 3 := by positivity
    simp only [Xi]
    linarith
  · have h := mul_le_mul_of_nonneg_left hhi hc.le
    have heq : ((m:ℝ) + 1/2) * ((ds4LogHi m : ℚ) : ℝ) - 1 = ((ds4XHi m : ℚ) : ℝ) := by
      simp only [ds4LogHi, ds4XHi]
      push_cast
      field_simp
      ring
    simp only [Xi]
    linarith

end

end Goldbach.DoubleSieve4MeanCert
