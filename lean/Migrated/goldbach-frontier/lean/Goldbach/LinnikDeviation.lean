import Goldbach.LinnikDeviationAuxRegion
import Goldbach.LinnikDeviationAuxCutoff

/-!
# Module B (LinnikDeviation): cutoff, entropy, the deviation bound (4) and the bad set (5)

Deliverables (namespace `Goldbach`):

* `lk_cutoff_of : lk_cutoff` (no hypotheses);
* `lk_entropy_of : lk_entropy` (no hypotheses);
* `lk_block_deviation_of : lk_block_deviation` (no hypotheses);
* `lk_bad_measure_of : lk_bad_measure` (no hypotheses).

No interface of another module is used: the one region fact needed, the interior nesting
`region γ₁ ⊆ interior (region γ₀)` for `0 < γ₁ < γ₀`, is proved in `LinnikDeviationAuxRegion`.

Proof of (4). For a valid Chernoff parameter `p` (unit `w`, slope `t`, quadratic majorant
`log cosh (t u) ≤ A + B u²`) the products `dprod p.w p.t i y₁ · dprod p.w p.t j y₂` have
`haar₂`-integral one (`Deviation.dprod_haar₂`, doubling-map induction and Fubini), and are at
least `exp ((i+j) c - 2B)` wherever `expo p (blocks i j y) ≥ c`
(`Deviation.exp_le_dprod₂`). The finite cover `Deviation.cover` (from the interior nesting,
the entropy certificate and compactness) and Markov's inequality give (4) with
`C = 1 + ∑_{p ∈ F} exp (2 B_p)`, independent of both lengths. For (5), `zMean l α` is the
one-block mean at the phase `2α`, the doubled products also have mean one, and
`2^{-rate·ell(2X)} ≤ X^{-rate} (log X)^{O(1)}` by the cutoff.
-/

namespace Goldbach

open Finset Filter MeasureTheory Topology

noncomputable section

namespace Linnik.Deviation

/-- Markov's inequality on a finite union of upper level sets of mean-one densities. -/
lemma markov_union {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : Finset Param) (S : Set α) (Q : Param → α → ℝ) (thr : Param → ℝ)
    (hQi : ∀ p ∈ F, Integrable (Q p) μ) (hQn : ∀ p ∈ F, ∀ x, 0 ≤ Q p x)
    (hQ1 : ∀ p ∈ F, ∫ x, Q p x ∂μ = 1) (hthr : ∀ p ∈ F, 0 < thr p)
    (hS : S ⊆ ⋃ p ∈ F, {x | thr p ≤ Q p x}) :
    μ.real S ≤ ∑ p ∈ F, (thr p)⁻¹ := by
  calc μ.real S ≤ μ.real (⋃ p ∈ F, {x | thr p ≤ Q p x}) :=
        measureReal_mono hS (measure_ne_top μ _)
    _ ≤ ∑ p ∈ F, μ.real {x | thr p ≤ Q p x} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ F, (thr p)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => hQn p hp x))
        (hQi p hp) (thr p)
      rw [hQ1 p hp] at hm
      rw [← one_div, le_div_iff₀ (hthr p hp)]
      linarith

lemma norm_block_le (m : ℕ) (y : ℝ) : ‖block m y‖ ≤ m := by
  unfold block
  calc ‖∑ k ∈ range m, e ((2 : ℝ) ^ k * y)‖ ≤ ∑ k ∈ range m, ‖e ((2 : ℝ) ^ k * y)‖ :=
        norm_sum_le _ _
    _ = m := by simp [Exc.norm_e]

lemma norm_blocks_le {i j : ℕ} (hm : 0 < i + j) (y : ℝ × ℝ) : ‖blocks i j y‖ ≤ 1 := by
  unfold blocks
  have hmR : (0 : ℝ) < ((i + j : ℕ) : ℝ) := by exact_mod_cast hm
  rw [norm_div, Complex.norm_natCast, div_le_one hmR]
  calc ‖block i y.1 + block j y.2‖ ≤ ‖block i y.1‖ + ‖block j y.2‖ := norm_add_le _ _
    _ ≤ (i : ℝ) + j := add_le_add (norm_block_le _ _) (norm_block_le _ _)
    _ = ((i + j : ℕ) : ℝ) := by push_cast; ring

lemma region_mono {γ γ' : ℝ} (h0 : 0 ≤ γ) (h : γ ≤ γ') : region γ ⊆ region γ' := by
  rintro z ⟨hz, hw⟩
  refine ⟨hz, fun w hw1 => ?_⟩
  have h1 := hw w hw1
  have hmom := moment_nonneg hw1 hz
  have h2 : γ ^ 2 ≤ γ' ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith

lemma sum_Icc_one (f : ℕ → ℂ) (l : ℕ) : ∑ ν ∈ Icc 1 l, f ν = ∑ k ∈ range l, f (k + 1) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- The normalized powers-of-two sum is the one-block mean at the doubled phase. -/
lemma zMean_eq_blocks (l : ℕ) (α : ℝ) : zMean l α = blocks l 0 (2 * α, 0) := by
  unfold zMean blocks G block
  simp only [range_zero, sum_empty, add_zero]
  congr 1
  rw [sum_Icc_one]
  refine sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [pow_succ]
  ring

lemma haar_real_univ : haar.real Set.univ = 1 := by
  simp [haar, circle, measureReal_def, Real.volume_Ico]

/-- The finite Chernoff cover, with the nesting supplied by `region_subset_interior`. -/
theorem cover_γ₀ : ∃ F : Finset Param, (∀ p ∈ F, p.valid) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ region γ₀ → ∃ p ∈ F, rate * Real.log 2 < p.expo z :=
  cover (fun _ h0 hlt => region_subset_interior h0 hlt (by norm_num [γ₀]))

/-- The block-deviation bound (4), uniform in both lengths. -/
theorem block_deviation : lk_block_deviation := by
  obtain ⟨F, hFv, hF⟩ := cover_γ₀
  set c := rate * Real.log 2 with hc
  refine ⟨1 + ∑ p ∈ F, Real.exp (2 * p.B), by positivity, ?_⟩
  intro i j hm
  have hS : productBad i j γ₀ ⊆ ⋃ p ∈ F, {y : ℝ × ℝ |
      Real.exp (((i + j : ℕ) : ℝ) * c - 2 * p.B) ≤
        dprod p.w p.t i y.1 * dprod p.w p.t j y.2} := by
    intro y hy
    obtain ⟨p, hpF, hpz⟩ := hF _ (norm_blocks_le hm y) hy
    exact Set.mem_biUnion hpF (exp_le_dprod₂ (hFv p hpF) hm y hpz.le)
  have hmk := markov_union haar₂ F _ (fun p y => dprod p.w p.t i y.1 * dprod p.w p.t j y.2)
    (fun p => Real.exp (((i + j : ℕ) : ℝ) * c - 2 * p.B)) (fun p _ => integrable_dprod₂ _ _ _ _)
    (fun p _ y => (mul_pos (dprod_pos _ _ _ _) (dprod_pos _ _ _ _)).le)
    (fun p _ => dprod_haar₂ _ _ _ _) (fun p _ => Real.exp_pos _) hS
  refine hmk.trans ?_
  have h2 : (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) = Real.exp (-(((i + j : ℕ) : ℝ) * c)) := by
    rw [Real.rpow_def_of_pos two_pos, hc]
    ring_nf
  rw [h2]
  have hterm : ∀ p ∈ F, (Real.exp (((i + j : ℕ) : ℝ) * c - 2 * p.B))⁻¹ =
      Real.exp (2 * p.B) * Real.exp (-(((i + j : ℕ) : ℝ) * c)) := by
    intro p _
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [sum_congr rfl hterm, ← sum_mul]
  have hpos : 0 < Real.exp (-(((i + j : ℕ) : ℝ) * c)) := Real.exp_pos _
  nlinarith

/-- The bad set of the full sum at every cutoff `l = ell N`. -/
lemma bad_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    haar.real (bad N) ≤ C * Real.exp (-(rate * Real.log 2 * ell N)) := by
  obtain ⟨F, hFv, hF⟩ := cover_γ₀
  set c := rate * Real.log 2 with hc
  have hC1 : 1 ≤ 1 + ∑ p ∈ F, Real.exp (2 * p.B) := by
    have : 0 ≤ ∑ p ∈ F, Real.exp (2 * p.B) := sum_nonneg (fun p _ => (Real.exp_pos _).le)
    linarith
  refine ⟨1 + ∑ p ∈ F, Real.exp (2 * p.B), by linarith, ?_⟩
  intro N
  set l := ell N with hl
  rcases Nat.eq_zero_or_pos l with hl0 | hl0
  · rw [hl0]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc haar.real (bad N) ≤ haar.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := haar_real_univ
      _ ≤ _ := hC1
  · have hm : 0 < l + 0 := by omega
    have hS : bad N ⊆ ⋃ p ∈ F, {α : ℝ |
        Real.exp ((l : ℝ) * c - 2 * p.B) ≤ dprod p.w p.t l (2 * α)} := by
      intro α hα
      have hz : zMean l α ∉ region lam := hα.2
      rw [zMean_eq_blocks] at hz
      have hz' : blocks l 0 (2 * α, 0) ∉ region γ₀ := fun h =>
        hz (region_mono (by norm_num [γ₀]) (by norm_num [γ₀, lam]) h)
      obtain ⟨p, hpF, hpz⟩ := hF _ (norm_blocks_le hm _) hz'
      have := exp_le_dprod₂ (hFv p hpF) hm (2 * α, 0) hpz.le
      simp only [dprod_zero, mul_one, add_zero] at this
      exact Set.mem_biUnion hpF this
    have hmk := markov_union haar F _ (fun p α => dprod p.w p.t l (2 * α))
      (fun p => Real.exp ((l : ℝ) * c - 2 * p.B)) (fun p _ => integrable_dprod_double _ _ _)
      (fun p _ α => (dprod_pos _ _ _ _).le) (fun p _ => dprod_haar_double _ _ _)
      (fun p _ => Real.exp_pos _) hS
    refine hmk.trans ?_
    have hterm : ∀ p ∈ F, (Real.exp ((l : ℝ) * c - 2 * p.B))⁻¹ =
        Real.exp (2 * p.B) * Real.exp (-(c * l)) := by
      intro p _
      rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf
    rw [sum_congr rfl hterm, ← sum_mul]
    have hpos : 0 < Real.exp (-(c * l)) := Real.exp_pos _
    nlinarith

/-- The bad-set measure (5). -/
theorem bad_measure : lk_bad_measure := by
  obtain ⟨C, hC, hbound⟩ := bad_le
  intro ε hε
  have hr : (0 : ℝ) < rate := by norm_num [rate]
  have hl2 := log2_pos
  set δ := ε / (4 * rate) with hδ
  have hδpos : 0 < δ := by positivity
  set K := (2 / ε) * (|Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2) with hK
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [loglog_two_mul hδpos, eventually_ge_atTop 1, hlogN.eventually_ge_atTop K]
    with X hX hX1 hXK
  refine (hbound (Y X)).trans ?_
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have hlow := ell_two_mul_lower hX1
  unfold Y x
  set LL := Real.log (Real.log 2 + Real.log X)
  set l := ell (2 * X)
  rw [Real.rpow_def_of_pos hXpos, ← Real.exp_log hC, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : rate * (Real.log X - 4 * Real.log 2 - 2 * LL) < rate * ((l : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hlow hr
  have h3 : rate * LL ≤ rate * (δ * (Real.log 2 + Real.log X)) :=
    mul_le_mul_of_nonneg_left hX hr.le
  have h4 : rate * δ = ε / 4 := by
    rw [hδ]
    field_simp
  have h5 : (ε / 2) * K = |Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2 := by
    rw [hK]
    field_simp
  have h6 : (ε / 2) * K ≤ (ε / 2) * Real.log X := mul_le_mul_of_nonneg_left hXK (by positivity)
  have h7 := le_abs_self (Real.log C)
  have h8 : rate * (δ * (Real.log 2 + Real.log X)) = ε / 4 * (Real.log 2 + Real.log X) := by
    rw [← h4]
    ring
  nlinarith

end Linnik.Deviation

open Linnik Linnik.Deviation

theorem lk_cutoff_of : lk_cutoff := Linnik.Deviation.cutoff_certificate

theorem lk_entropy_of : lk_entropy := Linnik.Deviation.entropy_certificate

theorem lk_block_deviation_of : lk_block_deviation := Linnik.Deviation.block_deviation

theorem lk_bad_measure_of : lk_bad_measure := Linnik.Deviation.bad_measure

end

end Goldbach
