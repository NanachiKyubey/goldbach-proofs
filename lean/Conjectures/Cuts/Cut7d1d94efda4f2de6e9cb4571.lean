import Mathlib
import Conjectures.Goldbach.BulkEnergyCap

open MeasureTheory Set
open scoped Interval

-- child 1 zh: 对充分大的偶数，正部削至二分之一后的带符号积分至少为负 n/2304 加 n/(2L) 和 n/L²。
-- child 1 en: On large even targets the signed integral against the positive part capped at one half is at least -n/2304 plus n/(2L) and n/L².
-- child 2 zh: 对充分大的偶数，未削的负部幅值对应的带符号积分至多为 n/2304 减 n/(2L) 和 n/L²。
-- child 2 en: On large even targets the signed integral against the magnitude of the uncapped negative part is at most n/2304 minus n/(2L) and n/L².

theorem Conjectures.Cuts.Cut7d1d94efda4f2de6e9cb4571
    (hPositive :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) =>
        ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * E ((k : ℝ) * t)
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let low := fun (n k : ℕ) => if k ^ 3 ≤ n then w k else 0
      let high := fun (n k : ℕ) => w k - low n k
      let levels := fun n : ℕ => max 1 (Nat.log 2 n / 2)
      let K := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (levels n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) /
          (levels n : ℝ)
      let J := fun (n : ℕ) (v : ℝ → ℝ) =>
        (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator
          (fun u => (v u : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)) t).re
      let L := fun n : ℕ => 1 + (Nat.log 2 (n + 2) : ℝ)
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        -(n : ℝ) / 2304 + ((n : ℝ) / L n) / 2 + (n : ℝ) / (L n) ^ 2 ≤
          J n (fun t => min (max (K n t) 0) (1 / 2)))
    (hNegative :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) =>
        ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * E ((k : ℝ) * t)
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let low := fun (n k : ℕ) => if k ^ 3 ≤ n then w k else 0
      let high := fun (n k : ℕ) => w k - low n k
      let levels := fun n : ℕ => max 1 (Nat.log 2 n / 2)
      let K := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (levels n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) /
          (levels n : ℝ)
      let J := fun (n : ℕ) (v : ℝ → ℝ) =>
        (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator
          (fun u => (v u : ℂ) * S n (high n) u * S n (high n) u * E (-(n : ℝ) * u)) t).re
      let L := fun n : ℕ => 1 + (Nat.log 2 (n + 2) : ℝ)
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        J n (fun t => max (-(K n t)) 0) ≤
          (n : ℝ) / 2304 - ((n : ℝ) / L n) / 2 - (n : ℝ) / (L n) ^ 2) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → (ℝ → ℝ) → ℝ := fun (x10 : ℕ) (x11 : ℝ → ℝ) => (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x10)ᶜ.indicator (fun (x13 : ℝ) => ↑(x11 x13) * x3 x10 (x7 x10) x13 * x3 x10 (x7 x10) x13 * x2 (-↑x10 * x13)) x12).re; have x11 : ℕ → ℝ := fun (x11 : ℕ) => (1 : ℝ) + ↑(Nat.log (2 : ℕ) (x11 + (2 : ℕ))); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → -↑x13 / (1152 : ℝ) + ↑x13 / x11 x13 ≤ x10 x13 fun (x16 : ℝ) => ↑⌊x11 x13 ^ (4 : ℕ) * Min.min (x9 x13 x16) (1 / 2 : ℝ)⌋ / x11 x13 ^ (4 : ℕ)) := by
  intro w E S Q arcs low high levels K J L
  obtain ⟨NP, hP⟩ := hPositive
  obtain ⟨NM, hM⟩ := hNegative
  refine ⟨max 2 (max NP NM), ?_⟩
  intro n hn hEven
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hBoth : max NP NM ≤ n := (le_max_right _ _).trans hn
  let l := L n
  have hlpos : 0 < l := by
    change 0 < 1 + (Nat.log 2 (n + 2) : ℝ)
    positivity

  let p : ℝ → ℝ := fun t => min (max (K n t) 0) (1 / 2)
  let m : ℝ → ℝ := fun t => max (-(K n t)) 0
  let f : ℝ → ℝ := fun t => min (K n t) (1 / 2)
  let q : ℝ → ℝ := fun t => (⌊l ^ 4 * f t⌋ : ℝ) / l ^ 4
  have hPlus : -(n : ℝ) / 2304 + ((n : ℝ) / l) / 2 + (n : ℝ) / l ^ 2 ≤ J n p :=
    hP n ((le_max_left _ _).trans hBoth) hEven
  have hMinus : J n m ≤ (n : ℝ) / 2304 - ((n : ℝ) / l) / 2 - (n : ℝ) / l ^ 2 :=
    hM n ((le_max_right _ _).trans hBoth) hEven
  have hK : Continuous (K n) := by
    dsimp only [K]
    simp only [div_eq_mul_inv]
    fun_prop
  have hp : Continuous p := (hK.max continuous_const).min continuous_const
  have hm : Continuous m := hK.neg.max continuous_const
  have hf : Continuous f := hK.min continuous_const
  have hq : Measurable q := by
    dsimp only [q]
    fun_prop
  have hSplit : f = fun t => p t - m t := by
    funext t
    have hcap : (0 : ℝ) ≤ 1 / 2 := by norm_num
    by_cases ht : 0 ≤ K n t
    · simp [f, p, m, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · have ht' : K n t ≤ 0 := le_of_not_ge ht
      simp only [f, p, m, min_eq_left (ht'.trans hcap), min_eq_left hcap,
        max_eq_right ht', max_eq_left (neg_nonneg.mpr ht'), zero_sub, neg_neg]

  have hArcs : MeasurableSet (arcs n) := by
    dsimp only [arcs]
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    simp only [Set.ofPred_and]
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    apply (MeasurableSet.const _).inter
    exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet

  let T := S n (high n)
  let B : ℝ → ℂ := fun t => T t * (T t * E (-(n : ℝ) * t))
  let F (v : ℝ → ℝ) : ℝ → ℂ := (arcs n)ᶜ.indicator (fun t => (v t : ℂ) * B t)
  have hB : Continuous B := by
    dsimp only [B, T, S, E]
    fun_prop
  have hJ (v : ℝ → ℝ) : J n v = (∫ t in (0 : ℝ)..1, F v t).re := by
    simp only [J, F, B, T, mul_assoc]
  have hMeas (v : ℝ → ℝ) (hv : Measurable v) : Measurable (F v) :=
    ((Complex.continuous_ofReal.measurable.comp hv).mul hB.measurable).indicator hArcs.compl
  have hInt (v : ℝ → ℝ) (hv : Continuous v) : IntervalIntegrable (F v) volume 0 1 := by
    have hc := (Complex.continuous_ofReal.comp hv).mul hB
    apply (hc.intervalIntegrable (a := 0) (b := 1)).mono_fun
      (hMeas v hv.measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
  have hFSub (v₁ v₂ : ℝ → ℝ) :
      F (fun t => v₁ t - v₂ t) = fun t => F v₁ t - F v₂ t := by
    funext t
    by_cases ht : t ∈ (arcs n)ᶜ <;> simp [F, ht, sub_mul]
  have hRaw : J n f = J n p - J n m := by
    simp only [hJ]
    rw [hSplit, hFSub, intervalIntegral.integral_sub (hInt p hp) (hInt m hm), Complex.sub_re]

  have hGrid (t : ℝ) : |f t - q t| ≤ 1 / l ^ 4 := by
    have hl4 : 0 < l ^ 4 := pow_pos hlpos _
    have hbelow := Int.floor_le (l ^ 4 * f t)
    have habove := Int.lt_floor_add_one (l ^ 4 * f t)
    have hdiff : f t - q t = (l ^ 4 * f t - (⌊l ^ 4 * f t⌋ : ℝ)) / l ^ 4 := by
      rw [sub_div, mul_comm (l ^ 4) (f t), mul_div_cancel_right₀ _ hl4.ne']
      simp only [q, mul_comm (l ^ 4) (f t)]
    rw [hdiff, abs_div, abs_of_pos hl4, abs_of_nonneg (sub_nonneg.mpr hbelow)]
    exact (div_le_div_iff_of_pos_right hl4).2 (by linarith only [habove])
  have hDom (t : ℝ) : ‖F f t - F q t‖ ≤ (1 / l ^ 4) * ‖B t‖ := by
    by_cases ht : t ∈ (arcs n)ᶜ
    · simp only [F, indicator_of_mem ht, ← sub_mul, ← Complex.ofReal_sub,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hGrid t) (norm_nonneg _)
    · simp [F, ht]
      positivity
  have hMajor : IntervalIntegrable (fun t => (1 / l ^ 4) * ‖B t‖) volume 0 1 :=
    (continuous_const.mul hB.norm).intervalIntegrable _ _
  have hDiffInt : IntervalIntegrable (fun t => F f t - F q t) volume 0 1 :=
    hMajor.mono_fun' ((hMeas f hf.measurable).sub (hMeas q hq)).aestronglyMeasurable
      (Filter.Eventually.of_forall hDom)
  have hQInt : IntervalIntegrable (F q) volume 0 1 := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using (hInt f hf).sub hDiffInt
  have hApprox : |J n f - J n q| ≤ (1 / l ^ 4) * ∫ t in (0 : ℝ)..1, ‖B t‖ := by
    rw [hJ, hJ, ← Complex.sub_re, ← intervalIntegral.integral_sub (hInt f hf) hQInt,
      ← intervalIntegral.integral_const_mul]
    exact (Complex.abs_re_le_norm _).trans
      (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t _ => hDom t) hMajor)
  have hNorm (t : ℝ) : ‖B t‖ = ‖T t‖ ^ 2 := by
    have hu : ‖E (-(n : ℝ) * t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [B, norm_mul, hu, mul_one, pow_two]
  simp_rw [hNorm] at hApprox

  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLogNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hLog : Real.log (n : ℝ) ≤ l := by
    have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 2)
    have hb' : n < 2 ^ (Nat.log 2 (n + 2) + 1) := by exact lt_trans (by omega) hb
    have hbR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by exact_mod_cast hb'
    have h := (Real.log_lt_log (by linarith : (0 : ℝ) < n) hbR).le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    have hTwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h.trans (by
      change ((Nat.log 2 (n + 2) : ℝ) + 1) * Real.log 2 ≤ 1 + (Nat.log 2 (n + 2) : ℝ)
      nlinarith only [mul_le_mul_of_nonneg_left hTwo
        (by positivity : 0 ≤ (Nat.log 2 (n + 2) : ℝ) + 1)])
  have hEnergy : (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) ≤ 2 * (n : ℝ) * l ^ 2 :=
    (Conjectures.Goldbach.BulkEnergyCap n hn2).trans
      (mul_le_mul (by linarith) (pow_le_pow_left₀ hLogNonneg hLog 2)
        (sq_nonneg _) (by positivity))
  have hError : |J n f - J n q| ≤ 2 * (n : ℝ) / l ^ 2 := calc
    _ ≤ (1 / l ^ 4) * ∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2 := hApprox
    _ ≤ (1 / l ^ 4) * (2 * (n : ℝ) * l ^ 2) :=
      mul_le_mul_of_nonneg_left hEnergy (by positivity)
    _ = _ := by field_simp [hlpos.ne']
  have hLoss : J n f - J n q ≤ 2 * ((n : ℝ) / l ^ 2) := by
    simpa only [mul_div_assoc] using (abs_le.mp hError).2
  change -(n : ℝ) / 1152 + (n : ℝ) / l ≤ J n q
  linarith only [hPlus, hMinus, hRaw, hLoss]
