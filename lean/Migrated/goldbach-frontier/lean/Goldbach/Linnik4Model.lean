import Goldbach.Linnik4ModelAuxGap
import Goldbach.LinnikMassAuxClosing
import Goldbach.LinnikDeviationAuxMean

/-!
# K4 module 4X: the weighted mass outside the pricing region (`lk4_outside_mass`)

Plan §2.8(e), (f). Deliverables:

* `Goldbach.lk4_model_gap_of : lk4_model_gap` (in `Goldbach.Linnik4ModelAuxGap`);
* `Goldbach.lk4_outside_mass_of (hpos) (hmass) (hbad) (hrow) (hgap) : lk4_outside_mass F`.

Proof of the second one.

* `W(n) = ∑_{j < 3} c_j e(j n / 3)` with `c_j = ((1+κ) e(-j/3) + (1-κ) e(-2j/3)) / 3`
  (`wt_eq`), so `F_W(α) = ∑_j c_j F₂(α + j/3)`, `F₂ = expSum f₂` (`FW_eq`), and
  `∫_U |F_W|² ≤ 9 max_j |c_j|² ∫_U |F₂(· + j/3)|²` (`LinnikMass.mass_weighted_sum_le`).
* `∫_U |F₂(· + t)|² = ∫_{bad2 F (1+dil) N (-t)} |F₂|²` (periodicity, `mass_translate`).
* For each translate `V = bad2 F (1+dil) N θ ⊆ bad2 F 1 N θ` (positive offsets):
  `F₂ = F - M`, `∫_V |F|² ≤ C x^(1 - saving)` (`lk4_mass_gen` with `lk4_bad_measure F` and
  `lk4_row_majorant F`), `∫_V |M|² ≤ x^(4/3 + 2e) · x^(-rate + e) = x^(1199/1200)` for
  `e = 1/3600` (`lk4_model_gap`): the exponent is below one because `rate > 1/3`.
-/

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical

noncomputable section

open Linnik Linnik4

namespace Linnik4Model

@[fun_prop] lemma continuous_uv (l : ℕ) : Continuous (uv l) := by
  unfold uv Ge Go
  fun_prop

lemma uv_add_one (l : ℕ) (α : ℝ) : uv l (α + 1) = uv l α := by
  have h : ∀ ν : ℕ, e ((2 : ℝ) ^ ν * (α + 1)) = e ((2 : ℝ) ^ ν * α) := by
    intro ν
    have : (2 : ℝ) ^ ν * (α + 1) = (2 : ℝ) ^ ν * α + ((2 ^ ν : ℕ) : ℝ) := by
      push_cast
      ring
    rw [this, Linnik.Deviation.e_add_natCast]
  simp only [uv, Ge, Go, h]

lemma expSum_add_one (v : ℕ → ℂ) (N : ℕ) (α : ℝ) : expSum v N (α + 1) = expSum v N α := by
  unfold expSum
  refine sum_congr rfl fun m _ => ?_
  have : (m : ℝ) * (α + 1) = m * α + ((m : ℕ) : ℝ) := by ring
  rw [this, Linnik.Deviation.e_add_natCast]

lemma isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) := by
  simp only [region2, Set.ofPred_forall]
  refine isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  unfold HalfSpace.eval
  fun_prop

lemma measurableSet_bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) (θ : ℝ) :
    MeasurableSet (bad2 F c N θ) := by
  have : bad2 F c N θ = circle ∩ (fun α => uv (ell N) (α + θ)) ⁻¹' (region2 F c)ᶜ := by
    ext α
    simp [bad2]
  rw [this]
  exact LinnikMass.measurableSet_circle.inter ((isClosed_region2 F c).measurableSet.compl.preimage
    ((continuous_uv _).comp (continuous_add_const θ)).measurable)

/-- Translating the function by `t` is translating the bad set by `-t`. -/
lemma mass_translate (F : List HalfSpace) (c : ℝ) (N : ℕ) (v : ℝ → ℂ)
    (hper : ∀ α, v (α + 1) = v α) (t : ℝ) :
    mass (bad2 F c N 0) (fun α => v (α + t)) = mass (bad2 F c N (-t)) v := by
  set S : ℝ → Set ℝ := fun θ => {α | uv (ell N) (α + θ) ∉ region2 F c} with hS
  have hred : ∀ (θ : ℝ) (w : ℝ → ℂ), mass (bad2 F c N θ) w =
      ∫ α, (S θ).indicator (fun α => ‖w α‖ ^ 2) α ∂haar := by
    intro θ w
    unfold mass
    rw [← integral_indicator (measurableSet_bad2 F c N θ)]
    refine integral_congr_ae ?_
    have : ∀ᵐ α ∂haar, α ∈ circle := ae_restrict_mem LinnikMass.measurableSet_circle
    filter_upwards [this] with α hα
    by_cases h : uv (ell N) (α + θ) ∈ region2 F c
    · have h1 : α ∉ bad2 F c N θ := fun hb => hb.2 h
      have h2 : α ∉ S θ := fun hb => hb h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : α ∈ bad2 F c N θ := ⟨hα, h⟩
      have h2 : α ∈ S θ := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  rw [hred, hred, Linnik.Deviation.integral_haar_eq, Linnik.Deviation.integral_haar_eq]
  set G : ℝ → ℝ := (S (-t)).indicator (fun β => ‖v β‖ ^ 2) with hG
  have hcomp : ∀ α, (S 0).indicator (fun α => ‖v (α + t)‖ ^ 2) α = G (α + t) := by
    intro α
    have hmem : α ∈ S 0 ↔ α + t ∈ S (-t) := by
      simp only [hS, Set.mem_ofPred_eq, add_zero, add_neg_cancel_right]
    by_cases h : α ∈ S 0
    · rw [Set.indicator_of_mem h, hG, Set.indicator_of_mem (hmem.mp h)]
    · rw [Set.indicator_of_notMem h, hG,
        Set.indicator_of_notMem (fun h' => h (hmem.mpr h'))]
  have hGper : Function.Periodic G 1 := by
    intro β
    have hmem : β + 1 ∈ S (-t) ↔ β ∈ S (-t) := by
      simp only [hS, Set.mem_ofPred_eq]
      rw [show β + 1 + -t = (β + -t) + 1 by ring, uv_add_one]
    by_cases h : β ∈ S (-t)
    · rw [hG, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hper]
    · rw [hG, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_add_right G t, zero_add, add_comm 1 t,
    hGper.intervalIntegral_add_eq t 0, zero_add]

/-! ### The weight as a combination of three additive characters -/

/-- `e(-r j / 3)`. -/
def E3 (r j : ℕ) : ℂ := e (-((r : ℝ) * j) / 3)

/-- The coefficient `c_j = ((1+κ) e(-j/3) + (1-κ) e(-2j/3)) / 3`. -/
def cw (κ : ℝ) (j : ℕ) : ℂ := (((1 + κ : ℝ) : ℂ) * E3 1 j + ((1 - κ : ℝ) : ℂ) * E3 2 j) / 3

lemma sum_E3 (r n : ℕ) : ∑ j ∈ range 3, E3 r j * e ((j : ℝ) * n / 3) =
    if ((3 : ℕ) : ℤ) ∣ ((n : ℤ) - r) then ((3 : ℕ) : ℂ) else 0 := by
  rw [← Fourier.sum_e_range 3 (by norm_num) ((n : ℤ) - r)]
  refine sum_congr rfl fun j _ => ?_
  unfold E3
  rw [← Fourier.e_add]
  congr 1
  push_cast
  ring

lemma wt_eq (κ : ℝ) (n : ℕ) :
    ((wt κ n : ℝ) : ℂ) = ∑ j ∈ range 3, cw κ j * e ((j : ℝ) * n / 3) := by
  have h : ∑ j ∈ range 3, cw κ j * e ((j : ℝ) * n / 3) =
      (((1 + κ : ℝ) : ℂ) * ∑ j ∈ range 3, E3 1 j * e ((j : ℝ) * n / 3) +
        ((1 - κ : ℝ) : ℂ) * ∑ j ∈ range 3, E3 2 j * e ((j : ℝ) * n / 3)) / 3 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold cw
    ring
  rw [h, sum_E3, sum_E3]
  unfold wt
  have hn := Nat.mod_lt n (show 0 < 3 by norm_num)
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;> push_cast at * <;>
    first | (exfalso; omega) | ring

lemma FW_eq (κ : ℝ) (X : ℕ) (α : ℝ) :
    FW κ X α = ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) := by
  have h1 : ∀ m ∈ Icc 1 (Y X), fW κ X m * e (m * α) =
      ∑ j ∈ range 3, cw κ j * (f₂ X m * e ((m : ℝ) * (α + (j : ℝ) / 3))) := by
    intro m _
    unfold fW
    rw [wt_eq κ m, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have : e ((m : ℝ) * (α + (j : ℝ) / 3)) = e ((j : ℝ) * m / 3) * e (m * α) := by
      rw [← Fourier.e_add]
      congr 1
      ring
    rw [this]
    ring
  unfold FW expSum
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_one, one_mul, mul_sum]

lemma norm_cw_le (κ : ℝ) (j : ℕ) : ‖cw κ j‖ ≤ (|1 + κ| + |1 - κ|) / 3 := by
  unfold cw
  rw [norm_div]
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc _ ≤ ‖((1 + κ : ℝ) : ℂ) * E3 1 j‖ + ‖((1 - κ : ℝ) : ℂ) * E3 2 j‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_mul, norm_mul, E3, E3, ModelMajor.norm_e, ModelMajor.norm_e, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

lemma mass_const_mul (E : Set ℝ) (a : ℂ) (w : ℝ → ℂ) :
    mass E (fun α => a * w α) = ‖a‖ ^ 2 * mass E w := by
  unfold mass
  simp_rw [norm_mul, mul_pow]
  exact integral_const_mul _ _

lemma mass_nonneg (E : Set ℝ) (w : ℝ → ℂ) : 0 ≤ mass E w :=
  integral_nonneg fun _ => sq_nonneg _

/-! ### One translate -/

lemma translate_mass_small {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hmass : lk4_mass_gen) (hbad : lk4_bad_measure F) (hrow : lk4_row_majorant F)
    (hgap : lk4_model_gap) (H : DirichletLZerosOnLine) (θ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, mass (bad2 F (1 + dil) (Y X) θ) (expSum (f₂ X) (Y X)) ≤ δ * x X := by
  have hsub : ∀ X, bad2 F (1 + dil) (Y X) θ ⊆ bad2 F 1 (Y X) θ := by
    intro X α hα
    refine ⟨hα.1, fun hr => hα.2 fun h hh => ?_⟩
    have h1 := hr h hh
    have hb := hpos h hh
    have : (1 : ℝ) * h.b ≤ (1 + dil) * h.b := by
      unfold dil
      nlinarith
    linarith
  have hV : ∀ X, MeasurableSet (bad2 F (1 + dil) (Y X) θ) ∧
      bad2 F (1 + dil) (Y X) θ ⊆ circle :=
    fun X => ⟨measurableSet_bad2 _ _ _ _, fun α h => h.1⟩
  have hmeas : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      haar.real (bad2 F (1 + dil) (Y X) θ) ≤ x X ^ (-rate + ε) := by
    intro ε hε
    filter_upwards [hbad θ ε hε] with X hX
    exact (measureReal_mono (hsub X) (measure_ne_top _ _)).trans hX
  obtain ⟨C, hC, hev⟩ := hmass (fun X => bad2 F (1 + dil) (Y X) θ) hV hmeas (hrow θ) H
  have e1 := hgap (1 / 3600) (by norm_num)
  have e2 := hbad θ (1 / 3600) (by norm_num)
  have e3 := LinnikMass.eventually_const_le (4 * C / δ) saving (by norm_num [saving])
  have e4 := LinnikMass.eventually_const_le (4 / δ) (1 / 1200) (by norm_num)
  filter_upwards [hev, e1, e2, e3, e4, eventually_ge_atTop 1] with X h1 h2 h3 h4 h5 hX1
  have hx1 : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : (0 : ℝ) < x X := lt_of_lt_of_le one_pos hx1
  set V := bad2 F (1 + dil) (Y X) θ with hVdef
  set M : ℝ → ℂ := fun α => expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α with hM
  have hsplit : expSum (f₂ X) (Y X) = fun α => Goldbach.F X α + -M α := by
    funext α
    simp only [hM, Goldbach.F, expSum, Goldbach.f, f₂, sub_mul, sum_sub_distrib]
    ring
  have hMc : Continuous M := by rw [hM]; fun_prop
  have hFF : mass V (expSum (f₂ X) (Y X)) ≤
      2 * (mass V (Goldbach.F X) + mass V (fun α => -M α)) := by
    rw [hsplit]
    exact LinnikMass.mass_add_le V _ _ (LinnikMass.continuous_F X) hMc.neg
  have hMM : mass V (fun α => -M α) ≤ (x X ^ (2 / 3 + 1 / 3600 : ℝ)) ^ 2 * haar.real V :=
    LinnikMass.mass_le_const (measurableSet_bad2 _ _ _ _) hMc.neg fun α _ => by
      rw [Pi.neg_apply, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (h2 α) 2
  have hVle : haar.real V ≤ x X ^ (-rate + 1 / 3600) :=
    (measureReal_mono (hsub X) (measure_ne_top _ _)).trans h3
  have hpow : (x X ^ (2 / 3 + 1 / 3600 : ℝ)) ^ 2 * x X ^ (-rate + 1 / 3600) =
      x X ^ (1199 / 1200 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num [rate]
  have hMM' : mass V (fun α => -M α) ≤ x X ^ (1199 / 1200 : ℝ) := by
    rw [← hpow]
    exact hMM.trans (mul_le_mul_of_nonneg_left hVle (by positivity))
  -- the two power savings
  set A := x X ^ (1 - saving) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAx : x X ^ saving * A = x X := by
    rw [hA, ← Real.rpow_add hx0]
    simp
  set P := x X ^ (1199 / 1200 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPx : x X ^ (1 / 1200 : ℝ) * P = x X := by
    rw [hP, ← Real.rpow_add hx0]
    norm_num
  have k1 : 4 * C * A ≤ δ * x X := by
    have := mul_le_mul_of_nonneg_right h4 hA0
    rw [hAx] at this
    calc 4 * C * A = δ * (4 * C / δ * A) := by field_simp
      _ ≤ δ * x X := mul_le_mul_of_nonneg_left this hδ.le
  have k2 : 4 * P ≤ δ * x X := by
    have := mul_le_mul_of_nonneg_right h5 hP0
    rw [hPx] at this
    calc 4 * P = δ * (4 / δ * P) := by field_simp
      _ ≤ δ * x X := mul_le_mul_of_nonneg_left this hδ.le
  have h1' : mass V (Goldbach.F X) ≤ C * A := h1
  calc mass V (expSum (f₂ X) (Y X))
        ≤ 2 * (mass V (Goldbach.F X) + mass V (fun α => -M α)) := hFF
    _ ≤ 2 * (C * A + P) := by linarith
    _ ≤ δ * x X := by linarith

end Linnik4Model

open Linnik4Model

/-- **4X · the weighted mass outside the pricing region is `o(N)`.** -/
theorem lk4_outside_mass_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hmass : lk4_mass_gen) (hbad : lk4_bad_measure F) (hrow : lk4_row_majorant F)
    (hgap : lk4_model_gap) : lk4_outside_mass F := by
  intro H κ ε hε
  set b : ℝ := (|1 + κ| + |1 - κ|) / 3 with hb
  set δ : ℝ := ε / (9 * (b ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : δ * (9 * (b ^ 2 + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hall : ∀ j ∈ range 3, ∀ᶠ X : ℕ in atTop,
      mass (bad2 F (1 + dil) (Y X) (-((j : ℝ) / 3))) (expSum (f₂ X) (Y X)) ≤ δ * x X :=
    fun j _ => translate_mass_small hpos hmass hbad hrow hgap H _ δ hδ0
  filter_upwards [(eventually_all_finset _).2 hall] with X hX
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hcont : ∀ j : ℕ,
      Continuous (fun α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) := by
    intro j
    fun_prop
  have hfun : FW κ X = fun α => ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) :=
    funext (FW_eq κ X)
  rw [hfun]
  have hK : 0 ≤ b ^ 2 * (δ * x X) := by positivity
  have hterm : ∀ j ∈ range 3, mass (bad2 F (1 + dil) (Y X) 0)
      (fun α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) ≤ b ^ 2 * (δ * x X) := by
    intro j hj
    rw [mass_const_mul _ _ (fun α => expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)),
      mass_translate F (1 + dil) (Y X) _ (expSum_add_one _ _) ((j : ℝ) / 3)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_cw_le κ j) 2) (hX j hj)
      (mass_nonneg _ _) (sq_nonneg b)
  have hstep : mass (bad2 F (1 + dil) (Y X) 0) (fun α => ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3))) ≤
      3 ^ 2 * (b ^ 2 * (δ * x X)) :=
    LinnikMass.mass_weighted_sum_le (range 3) (fun _ => (1 : ℝ))
      (fun j α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3))
      (bad2 F (1 + dil) (Y X) 0) (fun _ _ => zero_le_one) hcont (by simp) hK hterm
  refine hstep.trans ?_
  have h9 : 9 * b ^ 2 * δ ≤ ε := by nlinarith
  calc (3 : ℝ) ^ 2 * (b ^ 2 * (δ * x X)) = (9 * b ^ 2 * δ) * x X := by ring
    _ ≤ ε * x X := mul_le_mul_of_nonneg_right h9 hx0

end

end Goldbach
