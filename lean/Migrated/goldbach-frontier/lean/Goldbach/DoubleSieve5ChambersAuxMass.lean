import Goldbach.DoubleSieve5Chambers
import Goldbach.DoubleSieve5ChambersAuxCompute

/-! First-moment enclosures for the reciprocal density. The measure may be
volume restricted to a simplex, a chamber, or a union of chambers. -/

namespace Goldbach.DS5Chambers

open Finset MeasureTheory
open scoped Classical

noncomputable section

private def second {ι : Type*} (s : Finset ι) (z : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else z i * z j) / 2

private theorem second_insert {ι : Type*} {s : Finset ι} {a : ι} (ha : a ∉ s)
    (z : ι → ℝ) :
    second (insert a s) z = second s z + z a * (∑ i ∈ s, z i) := by
  unfold second
  rw [sum_insert ha]
  have hrow : (∑ j ∈ insert a s, if a = j then 0 else z a * z j) =
      z a * (∑ j ∈ s, z j) := by
    rw [sum_insert ha, if_pos rfl, zero_add, mul_sum]
    exact sum_congr rfl fun j hj => if_neg (show a ≠ j from fun h => ha (h.symm ▸ hj))
  have hrows : (∑ i ∈ s, ∑ j ∈ insert a s, if i = j then 0 else z i * z j) =
      (∑ i ∈ s, z i * z a) + ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else z i * z j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sum_insert ha, if_neg (show i ≠ a from fun h => ha (h ▸ hi))]
  rw [hrow, hrows, ← sum_mul]
  ring

private theorem bonferroni {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑ i ∈ s, z i) ≤ ∏ i ∈ s, (1 - z i) ∧
      ∏ i ∈ s, (1 - z i) ≤ 1 - (∑ i ∈ s, z i) + second s z := by
  induction s using Finset.induction_on with
  | empty => simp [second]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, second_insert ha]
    have h1 := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hz a).2)
    have h2 := mul_le_mul_of_nonneg_left ih.1 (hz a).1
    have hsum : 0 ≤ ∑ i ∈ s, z i := sum_nonneg fun i _ => (hz i).1
    have h3 := mul_nonneg (hz a).1 hsum
    constructor <;> linarith [ih.2]

def reciprocal {ι : Type*} [Fintype ι] (b u : ι → ℝ) : ℝ :=
  ∏ i, (b i + u i)⁻¹

def endWeight (b : ℝ) : ℝ := (b + 1)⁻¹

def chordCoeff {ι : Type*} [Fintype ι] (b : ι → ℝ) (i : ι) : ℝ :=
  endWeight (b i) - (endWeight (b i) / 2) *
    ∑ j, if i = j then 0 else endWeight (b j)

private theorem reciprocal_chord {b u : ℝ} (hb : 0 < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (b + u)⁻¹ ≤ (1 - endWeight b * u) / b := by
  have hbu : 0 < b + u := by linarith [hu.1]
  have hb1 : 0 < b + 1 := by positivity
  unfold endWeight
  field_simp
  nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]

private theorem second_linear {ι : Type*} [Fintype ι] {w u : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    second univ (fun i => w i * u i) ≤
      ∑ i, (w i / 2 * (∑ j, if i = j then 0 else w j)) * u i := by
  let A := fun (i j : ι) => if i = j then 0 else w i * w j * u i
  have hswap : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := sum_comm
  have hbound : (∑ i, ∑ j, if i = j then 0 else (w i * u i) * (w j * u j)) ≤
      ∑ i, ∑ j, (A i j + A j i) / 2 := by
    apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [A]
    · rw [if_neg h]
      have hm1 : u i * u j ≤ u i := by
        simpa using mul_le_mul_of_nonneg_left (hu j).2 (hu i).1
      have hm2 : u i * u j ≤ u j := by
        simpa using mul_le_mul_of_nonneg_right (hu i).2 (hu j).1
      have hh := mul_le_mul_of_nonneg_left (show u i * u j ≤ (u i + u j) / 2 by linarith)
        (mul_nonneg (hw i) (hw j))
      dsimp [A]
      rw [if_neg h, if_neg (Ne.symm h)]
      calc
        w i * u i * (w j * u j) = (w i * w j) * (u i * u j) := by ring
        _ ≤ (w i * w j) * ((u i + u j) / 2) := hh
        _ = (w i * w j * u i + w j * w i * u j) / 2 := by ring
  simp_rw [← sum_div, sum_add_distrib, hswap] at hbound
  have hright : ∑ i, (w i / 2 * (∑ j, if i = j then 0 else w j)) * u i =
      (∑ i, ∑ j, A i j) / 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_mul, sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [A, h]; ring
  unfold second
  rw [hright]
  linarith

/-- The reciprocal chord and the quadratic Bonferroni inequality give a
pointwise upper bound linear in the fractional coordinates. -/
theorem reciprocal_upper {ι : Type*} [Fintype ι] {b u : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    reciprocal b u ≤ (1 - ∑ i, chordCoeff b i * u i) / ∏ i, b i := by
  let w := fun i => endWeight (b i)
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ 1 := by
    have hpos : 0 < b i + 1 := by linarith [hb i]
    exact ⟨(inv_pos.mpr hpos).le, (inv_le_one₀ hpos).2 (by linarith [hb i])⟩
  have hz (i : ι) : w i * u i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (hw i).1 (hu i).1, ?_⟩
    simpa using mul_le_mul (hw i).2 (hu i).2 (hu i).1 (zero_le_one : (0 : ℝ) ≤ 1)
  have hh := (bonferroni (univ : Finset ι) (fun i => w i * u i) hz).2.trans
    (add_le_add_right (second_linear (fun i => (hw i).1) hu) _)
  have he : 1 - (∑ i, w i * u i) +
      ∑ i, (w i / 2 * (∑ j, if i = j then 0 else w j)) * u i =
        1 - ∑ i, chordCoeff b i * u i := by
    simp only [chordCoeff, sub_mul, sum_sub_distrib, w]
    ring
  rw [he] at hh
  calc
    reciprocal b u ≤ ∏ i, (1 - w i * u i) / b i := by
      unfold reciprocal
      exact prod_le_prod (fun i _ => inv_nonneg.mpr (by linarith [hb i, (hu i).1]))
        (fun i _ => reciprocal_chord (hb i) (hu i))
    _ = (∏ i, (1 - w i * u i)) / ∏ i, b i := Finset.prod_div_distrib _ _
    _ ≤ (1 - ∑ i, chordCoeff b i * u i) / ∏ i, b i :=
      div_le_div_of_nonneg_right hh (prod_nonneg fun i _ => (hb i).le)

/-- The tangent bound for the reciprocal product. Integrated at the
centroid, its linear terms vanish and it gives the Jensen lower mass. -/
theorem reciprocal_tangent {ι : Type*} [Fintype ι] {b u m : ι → ℝ}
    (hu : ∀ i, 0 < b i + u i) (hm : ∀ i, 0 < b i + m i) :
    (1 - ∑ i, (u i - m i) / (b i + m i)) * reciprocal b m ≤ reciprocal b u := by
  let t := fun i => (b i + u i) / (b i + m i)
  have ht (i : ι) : 0 < t i := div_pos (hu i) (hm i)
  have hl : ∑ i, Real.log (t i) ≤ ∑ i, (u i - m i) / (b i + m i) := by
    apply sum_le_sum
    intro i _
    calc
      Real.log (t i) ≤ t i - 1 := Real.log_le_sub_one_of_pos (ht i)
      _ = (u i - m i) / (b i + m i) := by
        dsimp [t]
        field_simp [ne_of_gt (hm i)]
        ring
  have hb : 1 - (∑ i, (u i - m i) / (b i + m i)) ≤ ∏ i, (t i)⁻¹ := by
    have he := Real.add_one_le_exp (-(∑ i, Real.log (t i)))
    rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib] at he
    simp only [Real.exp_log (ht _)] at he
    linarith
  have hp : 0 ≤ reciprocal b m := prod_nonneg fun i _ => (inv_pos.mpr (hm i)).le
  refine (mul_le_mul_of_nonneg_right hb hp).trans_eq ?_
  rw [reciprocal, ← prod_mul_distrib, reciprocal]
  apply prod_congr rfl
  intro i _
  dsimp [t]
  field_simp [ne_of_gt (hm i), ne_of_gt (hu i)]

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- Integrate the pointwise upper bound using the volume and first moments
of the same measure. -/
theorem integral_reciprocal_upper (μ : Measure α) [IsFiniteMeasure μ]
    {b : ι → ℝ} {u : ι → α → ℝ}
    (hb : ∀ i, 0 < b i) (hu : ∀ᵐ x ∂μ, ∀ i, u i x ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ i, Integrable (u i) μ) (hd : Integrable (fun x => reciprocal b (fun i => u i x)) μ) :
    (∫ x, reciprocal b (fun i => u i x) ∂μ) ≤
      (μ.real Set.univ - ∑ i, chordCoeff b i * (∫ x, u i x ∂μ)) / ∏ i, b i := by
  have hs : Integrable (fun x => ∑ i, chordCoeff b i * u i x) μ :=
    integrable_finsetSum _ fun i _ => (hi i).const_mul _
  have hf :
      Integrable (fun x => (1 - ∑ i, chordCoeff b i * u i x) / ∏ i, b i) μ :=
    ((integrable_const 1).sub hs).div_const _
  calc
    _ ≤ ∫ x, (1 - ∑ i, chordCoeff b i * u i x) / (∏ i, b i) ∂μ :=
      integral_mono_ae hd hf (hu.mono fun _ hx => reciprocal_upper hb hx)
    _ = _ := by
      rw [integral_div, integral_sub (integrable_const _) hs, integral_finsetSum]
      · simp only [integral_const, smul_eq_mul, mul_one, integral_const_mul]
      · exact fun i _ => (hi i).const_mul _

/-- Integrate the lower bound at the centroid of the very same measure. -/
theorem integral_reciprocal_lower (μ : Measure α) [IsFiniteMeasure μ]
    {b m : ι → ℝ} {u : ι → α → ℝ}
    (hu : ∀ᵐ x ∂μ, ∀ i, 0 < b i + u i x) (hm : ∀ i, 0 < b i + m i)
    (hi : ∀ i, Integrable (u i) μ) (hd : Integrable (fun x => reciprocal b (fun i => u i x)) μ)
    (hc : ∀ i, (∫ x, u i x ∂μ) = μ.real Set.univ * m i) :
    μ.real Set.univ * reciprocal b m ≤ ∫ x, reciprocal b (fun i => u i x) ∂μ := by
  let f := fun (i : ι) x => (u i x - m i) / (b i + m i)
  have hf (i : ι) : Integrable (f i) μ := ((hi i).sub (integrable_const _)).div_const _
  have hz (i : ι) : (∫ x, f i x ∂μ) = 0 := by
    dsimp [f]
    rw [integral_div, integral_sub (hi i) (integrable_const _), hc i, integral_const, smul_eq_mul,
      sub_self, zero_div]
  have hs : Integrable (fun x => ∑ i, f i x) μ := integrable_finsetSum _ fun i _ => hf i
  have he : (∫ x, (1 - ∑ i, f i x) * reciprocal b m ∂μ) =
      μ.real Set.univ * reciprocal b m := by
    rw [integral_mul_const, integral_sub (integrable_const _) hs, integral_finsetSum _ (fun i _ => hf i)]
    simp only [hz, sum_const_zero, sub_zero, integral_const, smul_eq_mul, mul_one]
  rw [← he]
  exact integral_mono_ae (((integrable_const 1).sub hs).mul_const _) hd
    (hu.mono fun _ hx => reciprocal_tangent hx hm)

end

end Goldbach.DS5Chambers
