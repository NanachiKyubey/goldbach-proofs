import Goldbach.PowerSavingDefs
import Goldbach.ModelMajorAux1
import Goldbach.ProgressionAuxWeights

/-! The unit-density exponential sum at a reduced rational approximation. -/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

private abbrev mobius (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

private lemma mobius_indicator {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ l ∈ d.divisors.filter (fun l => l ∣ n), mobius l =
      if n.Coprime d then 1 else 0 := by
  have hset : d.divisors.filter (fun l => l ∣ n) = (Nat.gcd n d).divisors := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hd.ne', (Nat.gcd_pos_of_pos_right n hd).ne', and_comm]
  rw [hset, ← Int.cast_sum, ModelCount.sum_moebius_divisors]
  simp [Nat.Coprime]

private lemma unit_expansion {d : ℕ} (hd : 0 < d) (hi : ℕ) (α : ℝ) :
    expSum (unitDensity d) hi α = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, mobius l * ∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α)) := by
  have hterm (n : ℕ) : unitDensity d n * e ((n : ℝ) * α) = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, if l ∣ n then mobius l * e ((n : ℝ) * α) else 0 := by
    rw [← sum_filter, ← sum_mul, mobius_indicator hd]
    unfold unitDensity
    split_ifs <;> simp
  simp only [expSum, hterm]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hd
  rw [← sum_filter, ← mul_sum, ModelMajor.sum_filter_dvd_Icc _ _ hl₀]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul]
  congr 1
  ring

private lemma geom_interval (hi : ℕ) (y : ℝ) :
    (∑ j ∈ Icc 1 hi, e ((j : ℝ) * y)) = intervalGeom 1 hi y := by
  unfold intervalGeom
  refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j _ k _ he
    exact_mod_cast he
  · intro j hj
    have := mem_Ico.mp hj
    exact ⟨j.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    rw [Int.cast_natCast]

private lemma dist_of_small_divisor {α : ℝ} (arc : ArcData) (ht : 1 ≤ arc.q)
    (hc : arc.num.Coprime arc.q) (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2)
    (hα : α = (arc.num : ℝ) / arc.q + arc.β + arc.shift) {l : ℕ} (hl : 0 < l)
    (hsmall : (l : ℝ) < (arc.q : ℝ) / 2) :
    1 / (2 * (arc.q : ℝ)) ≤ torusDist ((l : ℝ) * α) := by
  have ht₀ : 0 < (arc.q : ℝ) := Nat.cast_pos.mpr ht
  let j := round ((l : ℝ) * α)
  let n : ℤ := (l : ℤ) * arc.num - (j - (l : ℤ) * arc.shift) * arc.q
  have hn : n ≠ 0 := by
    intro hn
    have he := sub_eq_zero.mp hn
    have hdvd : (arc.q : ℤ) ∣ (l : ℤ) * arc.num :=
      ⟨j - (l : ℤ) * arc.shift, by rw [he, mul_comm]⟩
    have hlq : arc.q ∣ l := hc.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp (by
      simpa only [Nat.cast_mul] using hdvd))
    have hlq' : (arc.q : ℝ) ≤ l := Nat.cast_le.mpr (Nat.le_of_dvd hl hlq)
    linarith only [ht₀, hsmall, hlq']
  have hnum : 1 / (arc.q : ℝ) ≤ |(n : ℝ) / arc.q| := by
    rw [abs_div, abs_of_pos ht₀]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn) ht₀.le
  have herr : |(l : ℝ) * arc.β| ≤ 1 / (2 * (arc.q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
    calc
      _ ≤ ((arc.q : ℝ) / 2) * (1 / (arc.q : ℝ) ^ 2) :=
        mul_le_mul hsmall.le hβ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  change _ ≤ |(l : ℝ) * α - (j : ℝ)|
  have hsplit : (l : ℝ) * α - (j : ℝ) = (n : ℝ) / arc.q + (l : ℝ) * arc.β := by
    rw [hα]
    unfold n
    push_cast
    field_simp
    ring
  rw [hsplit]
  have htri := abs_sub_abs_le_abs_add ((n : ℝ) / arc.q) ((l : ℝ) * arc.β)
  have hhalf : 1 / (arc.q : ℝ) = 2 * (1 / (2 * (arc.q : ℝ))) := by ring
  linarith only [hnum, herr, htri, hhalf]

private lemma geom_divisor_le (hgeom : ps_interval_geom) {α : ℝ} (arc : ArcData)
    (ht : 1 ≤ arc.q) (hc : arc.num.Coprime arc.q) (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2)
    (hα : α = (arc.num : ℝ) / arc.q + arc.β + arc.shift) (hi : ℕ) {l : ℕ} (hl : 0 < l) :
    ‖∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α))‖ ≤
      max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q) := by
  have ht₀ : 0 < (arc.q : ℝ) := Nat.cast_pos.mpr ht
  rw [geom_interval]
  obtain ⟨hcount, hrecip⟩ := hgeom 1 (hi / l) ((l : ℝ) * α)
  by_cases hsmall : (l : ℝ) < (arc.q : ℝ) / 2
  · have hdist := dist_of_small_divisor arc ht hc hβ hα hl hsmall
    have hpos : 0 < torusDist ((l : ℝ) * α) := (by positivity : 0 < 1 / (2 * (arc.q : ℝ))).trans_le hdist
    apply (hrecip hpos).trans (le_trans ?_ (le_max_left _ _))
    rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (arc.q : ℝ))).mp hdist
    linarith only [h]
  · have hl₀ : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    calc
      _ ≤ ((hi / l : ℕ) : ℝ) := hcount
      _ ≤ (hi : ℝ) / l := (le_div_iff₀ hl₀).mpr (by exact_mod_cast Nat.div_mul_le_self hi l)
      _ ≤ (hi : ℝ) / ((arc.q : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (le_of_not_gt hsmall)
      _ = 2 * (hi : ℝ) / arc.q := by rw [div_div_eq_mul_div, mul_comm]
      _ ≤ _ := le_max_right _ _

/-- Bound the Möbius expansion by the larger of the denominator and the long-divisor count. -/
lemma unit_expSum_le (hgeom : ps_interval_geom) {d : ℕ} (hd : 0 < d) (hi : ℕ)
    {α : ℝ} {order : ℕ} (arc : ArcData) (harc : Arc order α arc)
    (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2) :
    ‖expSum (unitDensity d) hi α‖ ≤ Progression.rowScale d * (d.divisors.card : ℝ) *
      max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q) := by
  let bound := max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q)
  have hbound : 0 ≤ bound := (Nat.cast_nonneg arc.q).trans (le_max_left _ _)
  rw [unit_expansion hd, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← Progression.rowScale, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Progression.rowScale_nonneg d)
  calc
    _ ≤ ∑ l ∈ d.divisors, ‖mobius l * ∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _l ∈ d.divisors, bound := by
      refine sum_le_sum fun l hl => ?_
      have hl₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hd
      rw [norm_mul, Complex.norm_intCast]
      exact (mul_le_mul (Progression.abs_muR_le_one l)
        (geom_divisor_le hgeom arc harc.1 harc.2.2.1 hβ harc.2.2.2.2 hi hl₀)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul bound)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end
end Goldbach.PowerSavingRankRange
