import Goldbach.LinnikDeviationAuxEntropy
import Goldbach.LinnikDeviationAuxMean

/-!
# Module B, part 3: the pointwise Chernoff bound, the witnesses and the finite cover

A parameter `p = (w, t, A, B)` is *valid* if `‖w‖ = 1`, `0 ≤ B` and
`log cosh (t u) ≤ A + B u²` for every real `u`. Its exponent is the affine function
`expo p z = t ⟨w, z⟩ - A - B · moment w z`.

* `log_dprod₂_ge`: for a valid `p` and lengths `i + j > 0`,
  `(i+j) · expo p (blocks i j y) - 2B ≤ log (dprod i y₁ · dprod j y₂)`.
  Here `U_k² = moment w (e(2^{k+1} y))` and the telescoping endpoints cost at most `2B`.
* `witness`: a strict violation of the `γ₁`-constraint gives a valid `p` with
  `I(γ₁) < expo p z` (tangent of `log cosh √s` at the optimal point `artanh γ₁`).
* `cover`: given the interior nesting `region γ₁ ⊆ interior (region γ₀)` for `γ₁ < γ₀`
  (proved in `LinnikDeviationAuxRegion`), finitely many valid parameters have exponent above
  `rate · log 2` on the whole compact set `‖z‖ ≤ 1`, `z ∉ interior (region γ₀)`.
-/

namespace Goldbach.Linnik.Deviation

open Finset Filter Topology

noncomputable section

/-- Parameters of one Chernoff test. -/
structure Param where
  w : ℂ
  t : ℝ
  A : ℝ
  B : ℝ

/-- Validity: a unit direction and a quadratic majorant of `log cosh (t u)`. -/
def Param.valid (p : Param) : Prop :=
  ‖p.w‖ = 1 ∧ 0 ≤ p.B ∧ ∀ u : ℝ, Real.log (Real.cosh (p.t * u)) ≤ p.A + p.B * u ^ 2

/-- The affine exponent of a parameter. -/
def Param.expo (p : Param) (z : ℂ) : ℝ :=
  p.t * projection p.w z - p.A - p.B * moment p.w z

/-- The linear part of `moment w`. -/
def lin2 (w z : ℂ) : ℝ := z.re * (w.re ^ 2 - w.im ^ 2) + z.im * (2 * w.re * w.im)

lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma moment_eq (w z : ℂ) : moment w z = ((w.re ^ 2 + w.im ^ 2) + lin2 w z) / 2 := by
  unfold moment lin2
  ring

lemma abs_lin2_le {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) : |lin2 w z| ≤ ‖z‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  have hz2 := norm_sq_re_im z
  have hsq : lin2 w z ^ 2 ≤ ‖z‖ ^ 2 := by
    unfold lin2
    have key : (z.re ^ 2 + z.im ^ 2) * ((w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2) -
        (z.re * (w.re ^ 2 - w.im ^ 2) + z.im * (2 * w.re * w.im)) ^ 2 =
        (z.re * (2 * w.re * w.im) - z.im * (w.re ^ 2 - w.im ^ 2)) ^ 2 := by ring
    have hP : (w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 = 1 := by
      have : (w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
        ring
      rw [this, hw2]
      norm_num
    rw [hP, mul_one] at key
    rw [hz2]
    nlinarith [sq_nonneg (z.re * (2 * w.re * w.im) - z.im * (w.re ^ 2 - w.im ^ 2))]
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg z) |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)

lemma moment_nonneg {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) : 0 ≤ moment w z := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  rw [moment_eq, hw2]
  have := abs_lin2_le hw z
  have := neg_abs_le (lin2 w z)
  linarith

lemma projection_sum (w : ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :
    projection w (∑ k ∈ s, f k) = ∑ k ∈ s, projection w (f k) := by
  unfold projection
  rw [Complex.re_sum, Complex.im_sum, mul_sum, mul_sum, ← sum_add_distrib]

lemma lin2_sum (w : ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :
    lin2 w (∑ k ∈ s, f k) = ∑ k ∈ s, lin2 w (f k) := by
  unfold lin2
  rw [Complex.re_sum, Complex.im_sum, sum_mul, sum_mul, ← sum_add_distrib]

lemma projection_add (w z₁ z₂ : ℂ) :
    projection w (z₁ + z₂) = projection w z₁ + projection w z₂ := by
  unfold projection
  simp only [Complex.add_re, Complex.add_im]
  ring

lemma lin2_add (w z₁ z₂ : ℂ) : lin2 w (z₁ + z₂) = lin2 w z₁ + lin2 w z₂ := by
  unfold lin2
  simp only [Complex.add_re, Complex.add_im]
  ring

lemma lin2_sub (w z₁ z₂ : ℂ) : lin2 w (z₁ - z₂) = lin2 w z₁ - lin2 w z₂ := by
  unfold lin2
  simp only [Complex.sub_re, Complex.sub_im]
  ring

lemma projection_div_nat (w z : ℂ) (n : ℕ) :
    projection w (z / (n : ℂ)) = projection w z / n := by
  unfold projection
  rw [Complex.div_natCast_re, Complex.div_natCast_im]
  ring

lemma lin2_div_nat (w z : ℂ) (n : ℕ) : lin2 w (z / (n : ℂ)) = lin2 w z / n := by
  unfold lin2
  rw [Complex.div_natCast_re, Complex.div_natCast_im]
  ring

/-- The double-angle identity `U² = moment w (e(2θ))`. -/
lemma projection_e_sq (w : ℂ) (θ : ℝ) : projection w (e θ) ^ 2 = moment w (e (2 * θ)) := by
  have hv : (e θ).re ^ 2 + (e θ).im ^ 2 = 1 := by rw [← norm_sq_re_im, Exc.norm_e]; norm_num
  have h2 : e (2 * θ) = e θ * e θ := by rw [two_mul, Fourier.e_add]
  rw [h2]
  unfold projection moment
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination ((w.re ^ 2 + w.im ^ 2) / 2) * hv

lemma sum_e_shift (m : ℕ) (y : ℝ) :
    ∑ k ∈ range m, e ((2 : ℝ) ^ (k + 1) * y) = block m y + e ((2 : ℝ) ^ m * y) - e y := by
  have h := sum_range_succ' (fun k => e ((2 : ℝ) ^ k * y)) m
  rw [sum_range_succ] at h
  unfold block
  simp only [pow_zero, one_mul] at h
  linear_combination -h

/-- Sum of the squared projections over one block. -/
lemma sum_sq_le {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) (y : ℝ) :
    ∑ k ∈ range m, projection w (e ((2 : ℝ) ^ k * y)) ^ 2 ≤
      (m : ℝ) / 2 + lin2 w (block m y) / 2 + 1 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  have h1 : ∀ k : ℕ, projection w (e ((2 : ℝ) ^ k * y)) ^ 2 =
      1 / 2 + lin2 w (e ((2 : ℝ) ^ (k + 1) * y)) / 2 := by
    intro k
    rw [projection_e_sq, moment_eq, hw2, pow_succ]
    ring_nf
  simp only [h1]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, ← lin2_sum, sum_e_shift,
    lin2_sub, lin2_add]
  have ha := abs_lin2_le hw (e ((2 : ℝ) ^ m * y))
  have hb := abs_lin2_le hw (e y)
  rw [Exc.norm_e] at ha hb
  have ha' := (abs_le.mp ha).2
  have hb' := (abs_le.mp hb).1
  linarith

lemma log_fac (w : ℂ) (t : ℝ) (v : ℂ) :
    Real.log (fac w t v) = t * projection w v - Real.log (Real.cosh (t * projection w v)) := by
  unfold fac
  rw [Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

/-- The one-block lower bound for the logarithm of the product. -/
lemma log_dprod_ge {p : Param} (hp : p.valid) (m : ℕ) (y : ℝ) :
    p.t * projection p.w (block m y) - m * p.A -
      p.B * ((m : ℝ) / 2 + lin2 p.w (block m y) / 2 + 1) ≤ Real.log (dprod p.w p.t m y) := by
  obtain ⟨hw, hB, hmaj⟩ := hp
  have hlog : Real.log (dprod p.w p.t m y) =
      ∑ k ∈ range m, Real.log (fac p.w p.t (e ((2 : ℝ) ^ k * y))) := by
    unfold dprod
    exact Real.log_prod (fun k _ => (fac_pos _ _ _).ne')
  rw [hlog]
  have hterm : ∀ k ∈ range m,
      p.t * projection p.w (e ((2 : ℝ) ^ k * y)) - p.A -
        p.B * projection p.w (e ((2 : ℝ) ^ k * y)) ^ 2 ≤
      Real.log (fac p.w p.t (e ((2 : ℝ) ^ k * y))) := by
    intro k _
    rw [log_fac]
    have := hmaj (projection p.w (e ((2 : ℝ) ^ k * y)))
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hsq := sum_sq_le hw m y
  have hproj : projection p.w (block m y) =
      ∑ k ∈ range m, projection p.w (e ((2 : ℝ) ^ k * y)) := by
    unfold block
    exact projection_sum _ _ _
  rw [hproj]
  nlinarith [mul_le_mul_of_nonneg_left hsq hB]

/-- The two-block lower bound: `(i+j) expo(Z) - 2B ≤ log (dprod i y₁ · dprod j y₂)`. -/
theorem log_dprod₂_ge {p : Param} (hp : p.valid) {i j : ℕ} (hm : 0 < i + j) (y : ℝ × ℝ) :
    ((i + j : ℕ) : ℝ) * p.expo (blocks i j y) - 2 * p.B ≤
      Real.log (dprod p.w p.t i y.1 * dprod p.w p.t j y.2) := by
  have h1 := log_dprod_ge hp i y.1
  have h2 := log_dprod_ge hp j y.2
  rw [Real.log_mul (dprod_pos _ _ _ _).ne' (dprod_pos _ _ _ _).ne']
  have hw2 : p.w.re ^ 2 + p.w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hp.1]; norm_num
  have hmR : (0 : ℝ) < ((i + j : ℕ) : ℝ) := by exact_mod_cast hm
  have hexpo : ((i + j : ℕ) : ℝ) * p.expo (blocks i j y) =
      p.t * (projection p.w (block i y.1) + projection p.w (block j y.2)) -
        ((i + j : ℕ) : ℝ) * p.A -
        p.B * (((i + j : ℕ) : ℝ) / 2 +
          (lin2 p.w (block i y.1) + lin2 p.w (block j y.2)) / 2) := by
    unfold Param.expo blocks
    rw [moment_eq, hw2, projection_div_nat, lin2_div_nat, projection_add, lin2_add]
    field_simp
  rw [hexpo]
  push_cast at h1 h2 ⊢
  nlinarith

/-- Exponentiated form of the pointwise bound. -/
theorem exp_le_dprod₂ {p : Param} (hp : p.valid) {i j : ℕ} (hm : 0 < i + j) {c : ℝ}
    (y : ℝ × ℝ) (hc : c ≤ p.expo (blocks i j y)) :
    Real.exp (((i + j : ℕ) : ℝ) * c - 2 * p.B) ≤ dprod p.w p.t i y.1 * dprod p.w p.t j y.2 := by
  have hpos := mul_pos (dprod_pos p.w p.t i y.1) (dprod_pos p.w p.t j y.2)
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have := log_dprod₂_ge hp hm y
  have hmR : (0 : ℝ) ≤ ((i + j : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc hmR]

/-! ## Witnesses -/

lemma valid_of_tangent {w : ℂ} (hw : ‖w‖ = 1) {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    (Param.mk w t (Real.log (Real.cosh x₀) - Real.tanh x₀ / (2 * x₀) * x₀ ^ 2)
      (Real.tanh x₀ / (2 * x₀) * t ^ 2)).valid := by
  refine ⟨hw, ?_, ?_⟩
  · have := tanh_pos_of_pos hx₀
    positivity
  · intro u
    have := logcosh_tangent hx₀ (t * u)
    simp only
    nlinarith

/-- A witness at a point with nonnegative signed projection and a strict violation. -/
lemma witness_aux {γ₁ c : ℝ} (h0 : 0 < γ₁) (h1 : γ₁ < 1) (hc : c < entropy γ₁)
    {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) (hP : 0 ≤ projection w z)
    (hlt : γ₁ ^ 2 * moment w z < projection w z ^ 2) :
    ∃ p : Param, p.valid ∧ c < p.expo z := by
  set P := projection w z with hPdef
  set V := moment w z with hVdef
  have hV : 0 ≤ V := moment_nonneg hw hz
  rcases hV.lt_or_eq with hV | hV
  · obtain ⟨hx₀, hent⟩ := entropy_eq_value h0 h1
    set x₀ := (Real.log (1 + γ₁) - Real.log (1 - γ₁)) / 2
    set κ := Real.tanh x₀ / (2 * x₀)
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
    set t := x₀ / Real.sqrt V with ht
    refine ⟨_, valid_of_tangent hw hx₀ t, ?_⟩
    unfold Param.expo
    simp only
    have htV : t ^ 2 * V = x₀ ^ 2 := by
      rw [ht, div_pow, Real.sq_sqrt hV.le]
      field_simp
    have hPgt : γ₁ * Real.sqrt V < P := by
      have hsq : (γ₁ * Real.sqrt V) ^ 2 < P ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hV.le]
        exact hlt
      exact lt_of_pow_lt_pow_left₀ 2 hP hsq
    have htP : x₀ * γ₁ < t * P := by
      have ht0 : 0 < t := div_pos hx₀ hsV
      have := mul_lt_mul_of_pos_left hPgt ht0
      have e1 : t * (γ₁ * Real.sqrt V) = x₀ * γ₁ := by
        rw [ht]
        field_simp
      linarith
    have hexp : t * P - (Real.log (Real.cosh x₀) - κ * x₀ ^ 2) - κ * t ^ 2 * V =
        t * P - Real.log (Real.cosh x₀) := by
      have : κ * t ^ 2 * V = κ * x₀ ^ 2 := by rw [mul_assoc, htV]
      linarith
    rw [hexp]
    linarith
  · have hP0 : 0 < P := by
      rw [← hV] at hlt
      have : 0 < P ^ 2 := by simpa using hlt
      exact lt_of_le_of_ne hP (fun h => by rw [← h] at this; simp at this)
    set A₀ := Real.log (Real.cosh 1) - Real.tanh 1 / (2 * 1) * 1 ^ 2
    set t := (c + A₀ + 1) / P with ht
    refine ⟨_, valid_of_tangent hw one_pos t, ?_⟩
    unfold Param.expo
    simp only
    rw [← hPdef, ← hVdef, ← hV]
    have : t * P = c + A₀ + 1 := by
      rw [ht]
      field_simp
    have hA₀ : A₀ = Real.log (Real.cosh 1) - Real.tanh 1 / (2 * 1) * 1 ^ 2 := rfl
    simp only [mul_zero, sub_zero]
    linarith

/-- A witness at any point of the closed disk outside `region γ₁`. -/
lemma witness {γ₁ c : ℝ} (h0 : 0 < γ₁) (h1 : γ₁ < 1) (hc : c < entropy γ₁)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hzr : z ∉ region γ₁) :
    ∃ p : Param, p.valid ∧ c < p.expo z := by
  unfold region at hzr
  simp only [Set.mem_ofPred_eq, not_and, not_forall, not_le] at hzr
  obtain ⟨w, hw, hlt⟩ := hzr hz
  by_cases hP : 0 ≤ projection w z
  · exact witness_aux h0 h1 hc hw hz hP hlt
  · have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    have hproj : projection (-w) z = -projection w z := by
      unfold projection
      simp only [Complex.neg_re, Complex.neg_im]
      ring
    have hmom : moment (-w) z = moment w z := by
      unfold moment
      simp only [Complex.neg_re, Complex.neg_im]
      ring
    refine witness_aux h0 h1 hc hw' hz (by rw [hproj]; linarith) ?_
    rw [hproj, hmom, neg_sq]
    exact hlt

/-! ## The finite cover -/

lemma continuous_expo (p : Param) : Continuous p.expo := by
  unfold Param.expo projection moment
  fun_prop

lemma continuousAt_entropy {γ : ℝ} (h0 : -1 < γ) (h1 : γ < 1) : ContinuousAt entropy γ := by
  have ha : ContinuousAt (fun g : ℝ => Real.log (1 + g)) γ :=
    (continuousAt_const.add continuousAt_id).log (show (1 : ℝ) + γ ≠ 0 by linarith)
  have hb : ContinuousAt (fun g : ℝ => Real.log (1 - g)) γ :=
    (continuousAt_const.sub continuousAt_id).log (show (1 : ℝ) - γ ≠ 0 by linarith)
  have : entropy = fun g : ℝ =>
      ((1 + g) * Real.log (1 + g) + (1 - g) * Real.log (1 - g)) / 2 := rfl
  rw [this]
  exact (((continuousAt_const.add continuousAt_id).mul ha).add
    ((continuousAt_const.sub continuousAt_id).mul hb)).div_const 2

/-- A level `γ₁ < γ₀` whose entropy still beats `rate · log 2`. -/
lemma exists_level : ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ < γ₀ ∧ rate * Real.log 2 < entropy γ₁ := by
  have hent := entropy_certificate
  unfold lk_entropy at hent
  have hcont := continuousAt_entropy (γ := γ₀) (by norm_num [γ₀]) (by norm_num [γ₀])
  have hev := hcont.eventually_const_lt hent
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hg : (0 : ℝ) < γ₀ := by norm_num [γ₀]
  refine ⟨γ₀ - min ε γ₀ / 2, ?_, ?_, ?_⟩
  · have := min_le_right ε γ₀
    linarith
  · have := lt_min hε hg
    linarith
  · apply hball
    rw [Real.dist_eq, abs_lt]
    have h1 := min_le_left ε γ₀
    have h2 := lt_min hε hg
    constructor <;> linarith

/-- The finite cover of `{‖z‖ ≤ 1, z ∉ region γ₀}` by Chernoff tests of rate above
`rate · log 2`. -/
theorem cover (hnest : ∀ γ₁ : ℝ, 0 < γ₁ → γ₁ < γ₀ → region γ₁ ⊆ interior (region γ₀)) :
    ∃ F : Finset Param, (∀ p ∈ F, p.valid) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ region γ₀ → ∃ p ∈ F, rate * Real.log 2 < p.expo z := by
  classical
  obtain ⟨γ₁, h0, hlt, hent⟩ := exists_level
  have hγ₀1 : γ₀ < 1 := by norm_num [γ₀]
  have hsub : region γ₁ ⊆ interior (region γ₀) := hnest γ₁ h0 hlt
  set c := rate * Real.log 2
  set K : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∩ (interior (region γ₀))ᶜ with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right isOpen_interior.isClosed_compl
  let U : {p : Param // p.valid} → Set ℂ := fun q => {z | c < q.1.expo z}
  have hUo : ∀ q, IsOpen (U q) := fun q => isOpen_lt continuous_const (continuous_expo q.1)
  have hKU : K ⊆ ⋃ q, U q := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz.1
    have hz2 : z ∉ region γ₁ := fun h => hz.2 (hsub h)
    obtain ⟨p, hp, hpz⟩ := witness h0 (hlt.trans hγ₀1) hent hz1 hz2
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpz⟩
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover U hUo hKU
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.2
  · intro z hz hzr
    have hzK : z ∈ K := ⟨by simpa using hz, fun h => hzr (interior_subset h)⟩
    obtain ⟨q, hq, hqz⟩ := Set.mem_iUnion₂.mp (hT hzK)
    exact ⟨q.1, mem_image_of_mem _ hq, hqz⟩

end

end Goldbach.Linnik.Deviation
