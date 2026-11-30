import Mathlib

open MeasureTheory ProbabilityTheory

namespace GoldbachReservoir

private theorem finiteBernoulliProduct (w : ℕ → Set.Icc (0 : ℝ) 1)
    (S : Finset ℕ) (g : ℕ → Bool → ℝ) :
    (∫ u : ℕ → Bool, ∏ p ∈ S, g p (u p)
      ∂Measure.infinitePi (fun p => bernoulliMeasure true false (w p))) =
      ∏ p ∈ S, ((w p : ℝ) * g p true + (1 - w p) * g p false) := by
  let μ (p : ℕ) := bernoulliMeasure true false (w p)
  let P := Measure.infinitePi μ
  have hg (p : ℕ) : Measurable (g p) := measurable_of_countable _
  have hi := iIndepFun_infinitePi (P := μ) hg
  have hr := hi.precomp (Subtype.val_injective (p := fun p => p ∈ S))
  have hm (p : ℕ) : Measurable (fun u : ℕ → Bool => g p (u p)) :=
    (hg p).comp (measurable_pi_apply p)
  have one (p : ℕ) : (∫ u : ℕ → Bool, g p (u p) ∂P) =
      (w p : ℝ) * g p true + (1 - w p) * g p false := by
    change (∫ u, g p ((fun v : ℕ → Bool => v p) u) ∂Measure.infinitePi μ) = _
    rw [← integral_map (measurable_pi_apply p).aemeasurable (hg p).aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    exact integral_bernoulliMeasure true false (w p) (g p)
  calc
    _ = ∫ u, ∏ p : S, g p (u p) ∂P := by
      apply integral_congr_ae
      filter_upwards with u
      exact (Finset.prod_coe_sort S (fun p => g p (u p))).symm
    _ = ∏ p : S, ∫ u, g p (u p) ∂P := hr.integral_fun_prod_eq_prod_integral
      (fun p => (hm p).aestronglyMeasurable)
    _ = _ := by
      simp only [one]
      exact Finset.prod_coe_sort S (fun p => (w p : ℝ) * g p true + (1 - w p) * g p false)

private def incidence {r : ℕ} {W : Finset ℕ} (D : ℕ → Finset ℕ)
    (v : Fin r → ↥W) (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r)).filter (fun j => p ∈ D (v j))).card

private noncomputable def factor (d : ℕ) (b : Bool) : ℝ :=
  if b = true then Real.exp (-(d : ℝ)) else 1

private noncomputable def penalty (T : Finset ℕ) (u : ℕ → Bool) : ℝ :=
  Real.exp (-((T.filter (fun p => u p = true)).card : ℝ))

private theorem tuple_factor {r : ℕ} {W : Finset ℕ} (S : Finset ℕ)
    (D : ℕ → Finset ℕ) (hS : ∀ n ∈ W, D n ⊆ S)
    (v : Fin r → ↥W) (u : ℕ → Bool) :
    ∏ j, penalty (D (v j)) u = ∏ p ∈ S, factor (incidence D v p) (u p) := by
  classical
  have count (j : Fin r) :
      (((D (v j)).filter (fun p => u p = true)).card : ℝ) =
        ∑ p ∈ S, if p ∈ D (v j) ∧ u p = true then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨hS _ (v j).property h.1,h⟩
    · exact fun h => h.2
  have total : (∑ j, (((D (v j)).filter (fun p => u p = true)).card : ℝ)) =
      ∑ p ∈ S, if u p = true then (incidence D v p : ℝ) else 0 := by
    simp_rw [count]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    cases u p <;> simp [incidence]
  calc
    _ = Real.exp (-(∑ j, (((D (v j)).filter (fun p => u p = true)).card : ℝ))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      rfl
    _ = _ := by
      rw [total, ← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro p _
      cases u p <;> simp [factor]

private theorem factor_nonneg (d : ℕ) (b : Bool) : 0 ≤ factor d b := by
  cases b <;> simp [factor, (Real.exp_pos _).le]

private theorem factor_le_one (d : ℕ) (b : Bool) : factor d b ≤ 1 := by
  cases b <;> simp [factor]

private theorem finiteTail : ∀ (w : ℕ → Set.Icc (0 : ℝ) 1) (S W : Finset ℕ)
      (D : ℕ → Finset ℕ), (∀ n ∈ W, D n ⊆ S) → ∀ (r : ℕ) (z : ℝ), 0 < z →
      (Measure.infinitePi (fun p => bernoulliMeasure true false (w p)))
        {u : ℕ → Bool | z < ∑ n ∈ W,
          Real.exp (-(((D n).filter (fun p => u p = true)).card : ℝ))} ≤
      ENNReal.ofReal ((∑ v : Fin r → ↥W, ∏ p ∈ S,
        (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
          (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)))) / z^r) := by
  classical
  intro w S W D hS r z hz
  let P := Measure.infinitePi (fun p => bernoulliMeasure true false (w p))
  let Z (u : ℕ → Bool) := ∑ n ∈ W, penalty (D n) u
  let term (v : Fin r → ↥W) (u : ℕ → Bool) :=
    ∏ p ∈ S, factor (incidence D v p) (u p)
  have expand (u : ℕ → Bool) : Z u ^ r = ∑ v : Fin r → ↥W, term v u := by
    dsimp only [Z]
    rw [← Finset.sum_coe_sort W (fun n => penalty (D n) u), Fintype.sum_pow]
    exact Finset.sum_congr rfl (fun v _ => tuple_factor S D hS v u)
  have integrable_term (v : Fin r → ↥W) : Integrable (term v) P := by
    have hm (p : ℕ) : Measurable (fun u : ℕ → Bool => factor (incidence D v p) (u p)) :=
      (measurable_of_countable (factor (incidence D v p))).comp (measurable_pi_apply p)
    apply Integrable.of_bound (C := 1)
    · exact (Finset.measurable_fun_prod S (fun p _ => hm p)).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun p _ => factor_nonneg _ _))]
      exact Finset.prod_le_one₀ (fun p _ => factor_nonneg _ _) (fun p _ => factor_le_one _ _)
  have moment : (∫ u, Z u ^ r ∂P) = ∑ v : Fin r → ↥W, ∏ p ∈ S,
        (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
          (-(((Finset.univ : Finset (Fin r)).filter (fun j => p ∈ D (v j))).card : ℝ))) := by
    simp_rw [expand]
    rw [integral_finsetSum _ (fun v _ => integrable_term v)]
    apply Finset.sum_congr rfl
    intro v _
    have hv := finiteBernoulliProduct w S (fun p => factor (incidence D v p))
    simpa [term, P, factor, incidence, add_comm] using hv
  have hInt : Integrable (fun u => Z u ^ r) P := by
    simp_rw [expand]
    exact integrable_finsetSum _ (fun v _ => integrable_term v)
  have hpos (u : ℕ → Bool) : 0 ≤ Z u :=
    Finset.sum_nonneg (fun n _ => (Real.exp_pos _).le)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := P) (ae_of_all _ (fun u => pow_nonneg (hpos u) r)) hInt (z^r)
  have sub : {u | z < Z u} ⊆ {u | z^r ≤ Z u ^ r} :=
    fun u h => pow_le_pow_left₀ hz.le (le_of_lt h) r
  have hreal : P.real {u | z < Z u} ≤ (∫ u, Z u ^ r ∂P) / z^r := by
    apply (le_div_iff₀ (pow_pos hz r)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (pow_nonneg hz.le r)).trans hm
  rw [moment] at hreal
  have ng := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_measureReal (measure_ne_top P {u | z < Z u})] at ng
  simpa only [P, Z, penalty, Finset.sum_boole] using ng

end GoldbachReservoir

theorem Conjectures.Cuts.Taskace6e0920f991fa2ec0ca46e :
∀ (x1 : ℕ → ↑(Set.Icc (0 : ℝ) (1 : ℝ))) (x2 x3 : Finset ℕ) (x4 : ℕ → Finset ℕ), (∀ x5 ∈ x3, x4 x5 ⊆ x2) → ∀ (x6 : ℕ) (x7 : ℝ), (0 : ℝ) < x7 → (MeasureTheory.Measure.infinitePi fun (x9 : ℕ) => ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (x1 x9)) {x9 : ℕ → Bool | x7 < ∑ x10 ∈ x3, Real.exp (-↑{x11 ∈ x4 x10 | x9 x11 = Bool.true}.card)} ≤ ENNReal.ofReal ((∑ x9 : Fin x6 → ↥x3, ∏ x10 ∈ x2, ((1 : ℝ) - ↑(x1 x10) + ↑(x1 x10) * Real.exp (-∑ x11 : Fin x6, if x10 ∈ x4 ↑(x9 x11) then (1 : ℝ) else (0 : ℝ)))) / x7 ^ x6) := by
  exact GoldbachReservoir.finiteTail
