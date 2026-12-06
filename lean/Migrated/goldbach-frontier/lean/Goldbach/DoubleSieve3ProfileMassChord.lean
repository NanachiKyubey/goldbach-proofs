import Goldbach.DoubleSieve3ProfileMassWin

/-! # Double sieve 3 · A2m: chord bound and Bonferroni (Lemmas R2, R3) and the weights

* `chord1`: `1/(c+s) ≤ (1/c)(1 - s/(c+1))` on `s ∈ [0,1]`;
* `chord5`, `chord2`: `∏ 1/(cᵢ+sᵢ) ≤ (1/∏cᵢ)(1 - Σ aᵢ sᵢ)` with `aᵢ = yᵢ(1 - (e₁ - yᵢ)/2)`,
  `yᵢ = 1/(cᵢ+1)` (chord, Bonferroni to second order, `sᵢsⱼ ≤ (sᵢ+sⱼ)/2`); `Σ aᵢ = e₁ - e₂`;
* the weights `idm s = 1 - s` and `thq` (thin band in the cell coordinate). -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

lemma chord1 {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / (c + s) ≤ 1 / c * (1 - 1 / (c + 1) * s) := by
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / c * (1 - 1 / (c + 1) * s) * (c + s) = 1 + s * (1 - s) / (c * (c + 1)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ s * (1 - s) / (c * (c + 1)) :=
    div_nonneg (mul_nonneg hs0 (by linarith)) (by positivity)
  linarith

lemma bonf_step {P S T d : ℝ} (hu : P ≤ 1 - S + T) (hl : 1 - S ≤ P) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hS : 0 ≤ S) :
    P * (1 - d) ≤ 1 - (S + d) + (T + d * S) ∧ 1 - (S + d) ≤ P * (1 - d) := by
  have h1 := mul_le_mul_of_nonneg_left hl hd0
  have h2 := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hd1)
  have h3 := mul_nonneg hd0 hS
  constructor <;> nlinarith

lemma pairb {y y' s s' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hs : 0 ≤ s ∧ s ≤ 1)
    (hs' : 0 ≤ s' ∧ s' ≤ 1) : y * s * (y' * s') ≤ y * y' * (s + s') / 2 := by
  have h1 : s * s' ≤ (s + s') / 2 := by nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hy hy')
  calc y * s * (y' * s') = y * y' * (s * s') := by ring
    _ ≤ y * y' * ((s + s') / 2) := h2
    _ = _ := by ring

lemma bonf5 {d0 d1 d2 d3 d4 : ℝ} (h0 : 0 ≤ d0 ∧ d0 ≤ 1) (h1 : 0 ≤ d1 ∧ d1 ≤ 1)
    (h2 : 0 ≤ d2 ∧ d2 ≤ 1) (h3 : 0 ≤ d3 ∧ d3 ≤ 1) (h4 : 0 ≤ d4 ∧ d4 ≤ 1) :
    (1 - d0) * (1 - d1) * (1 - d2) * (1 - d3) * (1 - d4) ≤ 1 - (d0 + d1 + d2 + d3 + d4) +
      (d0 * d1 + d2 * (d0 + d1) + d3 * (d0 + d1 + d2) + d4 * (d0 + d1 + d2 + d3)) := by
  have b2 : (1 - d0) * (1 - d1) ≤ 1 - (d0 + d1) + d0 * d1 ∧
      1 - (d0 + d1) ≤ (1 - d0) * (1 - d1) := by
    constructor
    · exact le_of_eq (by ring)
    · nlinarith [mul_nonneg h0.1 h1.1]
  have b3 := bonf_step b2.1 b2.2 h2.1 h2.2 (add_nonneg h0.1 h1.1)
  have b4 := bonf_step b3.1 b3.2 h3.1 h3.2 (add_nonneg (add_nonneg h0.1 h1.1) h2.1)
  have b5 := bonf_step b4.1 b4.2 h4.1 h4.2
    (add_nonneg (add_nonneg (add_nonneg h0.1 h1.1) h2.1) h3.1)
  exact b5.1.trans (le_of_eq (by ring))

lemma lin5 {y0 y1 y2 y3 y4 s0 s1 s2 s3 s4 : ℝ} (y0' : 0 ≤ y0) (y1' : 0 ≤ y1) (y2' : 0 ≤ y2)
    (y3' : 0 ≤ y3) (y4' : 0 ≤ y4) (hs0 : 0 ≤ s0 ∧ s0 ≤ 1) (hs1 : 0 ≤ s1 ∧ s1 ≤ 1)
    (hs2 : 0 ≤ s2 ∧ s2 ≤ 1) (hs3 : 0 ≤ s3 ∧ s3 ≤ 1) (hs4 : 0 ≤ s4 ∧ s4 ≤ 1) :
    1 - (y0 * s0 + y1 * s1 + y2 * s2 + y3 * s3 + y4 * s4) +
      (y0 * s0 * (y1 * s1) + y2 * s2 * (y0 * s0 + y1 * s1) +
        y3 * s3 * (y0 * s0 + y1 * s1 + y2 * s2) +
        y4 * s4 * (y0 * s0 + y1 * s1 + y2 * s2 + y3 * s3)) ≤
    1 - (y0 * (1 - (y0 + y1 + y2 + y3 + y4 - y0) / 2) * s0 +
        y1 * (1 - (y0 + y1 + y2 + y3 + y4 - y1) / 2) * s1 +
        y2 * (1 - (y0 + y1 + y2 + y3 + y4 - y2) / 2) * s2 +
        y3 * (1 - (y0 + y1 + y2 + y3 + y4 - y3) / 2) * s3 +
        y4 * (1 - (y0 + y1 + y2 + y3 + y4 - y4) / 2) * s4) := by
  have q01 := pairb y0' y1' hs0 hs1; have q02 := pairb y0' y2' hs0 hs2
  have q03 := pairb y0' y3' hs0 hs3; have q04 := pairb y0' y4' hs0 hs4
  have q12 := pairb y1' y2' hs1 hs2; have q13 := pairb y1' y3' hs1 hs3
  have q14 := pairb y1' y4' hs1 hs4; have q23 := pairb y2' y3' hs2 hs3
  have q24 := pairb y2' y4' hs2 hs4; have q34 := pairb y3' y4' hs3 hs4
  linarith

lemma dbd {y s : ℝ} (hy : 0 ≤ y) (hz : y ≤ 1 / 69) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ y * s ∧ y * s ≤ 1 :=
  ⟨mul_nonneg hy hs.1, by
    calc y * s ≤ 1 * 1 := mul_le_mul (hz.trans (by norm_num)) hs.2 hs.1 zero_le_one
      _ = 1 := one_mul 1⟩

lemma mul5_le' {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (h₄ : a₄ ≤ b₄) (h₅ : a₅ ≤ b₅) (p₁ : 0 ≤ a₁) (p₂ : 0 ≤ a₂) (p₃ : 0 ≤ a₃) (p₄ : 0 ≤ a₄)
    (p₅ : 0 ≤ a₅) : a₁ * a₂ * a₃ * a₄ * a₅ ≤ b₁ * b₂ * b₃ * b₄ * b₅ := by
  have q₁ := p₁.trans h₁; have q₂ := p₂.trans h₂; have q₃ := p₃.trans h₃
  have q₄ := p₄.trans h₄
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ p₂ q₁) h₃ p₃ (mul_nonneg q₁ q₂))
    h₄ p₄ (by positivity)) h₅ p₅ (by positivity)

/-- `y = 1/(c+1)`. -/
def yv (c : ℕ) : ℝ := 1 / ((c : ℝ) + 1)

lemma yv_nonneg (c : ℕ) : 0 ≤ yv c := by unfold yv; positivity

lemma yv_le {c : ℕ} (hc : 68 ≤ c) : yv c ≤ 1 / 69 := by
  unfold yv
  have : (68 : ℝ) ≤ c := by exact_mod_cast hc
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The coefficient of `sᵢ`. -/
def av {k : ℕ} (c : Fin k → ℕ) (i : Fin k) : ℝ :=
  yv (c i) * (1 - (∑ j, yv (c j) - yv (c i)) / 2)

lemma av_bounds {k : ℕ} (hk : k ≤ 69) {c : Fin k → ℕ} (hc : ∀ i, 68 ≤ c i) (i : Fin k) :
    0 ≤ av c i ∧ av c i ≤ yv (c i) := by
  have hy := yv_nonneg (c i)
  have h1 : yv (c i) ≤ ∑ j, yv (c j) :=
    Finset.single_le_sum (fun j _ => yv_nonneg (c j)) (Finset.mem_univ i)
  have h2 : ∑ j, yv (c j) ≤ 1 := by
    calc ∑ j, yv (c j) ≤ ∑ _j : Fin k, (1 / 69 : ℝ) := Finset.sum_le_sum fun j _ => yv_le (hc j)
      _ = k / 69 := by simp; ring
      _ ≤ 1 := by
          have : (k : ℝ) ≤ 69 := by exact_mod_cast hk
          linarith
  unfold av
  constructor
  · exact mul_nonneg hy (by linarith)
  · calc yv (c i) * (1 - (∑ j, yv (c j) - yv (c i)) / 2) ≤ yv (c i) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hy
      _ = _ := mul_one _

lemma av_sum_le {k : ℕ} (hk : k ≤ 69) {c : Fin k → ℕ} (hc : ∀ i, 68 ≤ c i) :
    0 ≤ ∑ i, av c i ∧ ∑ i, av c i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (av_bounds hk hc i).1
  · calc ∑ i, av c i ≤ ∑ i, yv (c i) := Finset.sum_le_sum fun i _ => (av_bounds hk hc i).2
      _ ≤ ∑ _j : Fin k, (1 / 69 : ℝ) := Finset.sum_le_sum fun j _ => yv_le (hc j)
      _ = k / 69 := by simp; ring
      _ ≤ 1 := by
          have : (k : ℝ) ≤ 69 := by exact_mod_cast hk
          linarith

/-- Chord and Bonferroni for two factors. -/
lemma chord2 {c0 c1 : ℕ} {s0 s1 : ℝ} (h0 : 68 ≤ c0) (h1 : 68 ≤ c1)
    (hs0 : 0 ≤ s0 ∧ s0 ≤ 1) (hs1 : 0 ≤ s1 ∧ s1 ≤ 1) :
    1 / ((c0 : ℝ) + s0) * (1 / ((c1 : ℝ) + s1)) ≤ 1 / ((c0 : ℝ) * c1) *
      (1 - (yv c0 * (1 - (yv c0 + yv c1 - yv c0) / 2) * s0 +
        yv c1 * (1 - (yv c0 + yv c1 - yv c1) / 2) * s1)) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  have y0 := yv_nonneg c0; have y1 := yv_nonneg c1
  have z0 := yv_le h0; have z1 := yv_le h1
  have e0 := chord1 p0 hs0.1 hs0.2
  have e1 := chord1 p1 hs1.1 hs1.2
  have d0 := dbd y0 z0 hs0
  have d1 := dbd y1 z1 hs1
  have q1 : 0 ≤ 1 / (c1 : ℝ) * (1 - yv c1 * s1) := mul_nonneg (by positivity) (by linarith [d1.2])
  have r0 : 0 ≤ 1 / ((c0 : ℝ) + s0) := by have := hs0.1; positivity
  have r1 : 0 ≤ 1 / ((c1 : ℝ) + s1) := by have := hs1.1; positivity
  have hprod := mul_le_mul e0 e1 r1 (le_trans r0 e0)
  refine hprod.trans ?_
  have hb := pairb y0 y1 hs0 hs1
  have e : 1 / (c0 : ℝ) * (1 - 1 / ((c0 : ℝ) + 1) * s0) * (1 / (c1 : ℝ) *
      (1 - 1 / ((c1 : ℝ) + 1) * s1)) = 1 / ((c0 : ℝ) * c1) *
        ((1 - yv c0 * s0) * (1 - yv c1 * s1)) := by
    simp only [yv]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- Chord and Bonferroni for five factors. -/
lemma chord5 {c0 c1 c2 c3 c4 : ℕ} {s0 s1 s2 s3 s4 : ℝ} (h0 : 68 ≤ c0) (h1 : 68 ≤ c1)
    (h2 : 68 ≤ c2) (h3 : 68 ≤ c3) (h4 : 68 ≤ c4) (hs0 : 0 ≤ s0 ∧ s0 ≤ 1)
    (hs1 : 0 ≤ s1 ∧ s1 ≤ 1) (hs2 : 0 ≤ s2 ∧ s2 ≤ 1) (hs3 : 0 ≤ s3 ∧ s3 ≤ 1)
    (hs4 : 0 ≤ s4 ∧ s4 ≤ 1) :
    1 / ((c0 : ℝ) + s0) * (1 / ((c1 : ℝ) + s1)) * (1 / ((c2 : ℝ) + s2)) * (1 / ((c3 : ℝ) + s3)) *
        (1 / ((c4 : ℝ) + s4)) ≤ 1 / ((c0 : ℝ) * c1 * c2 * c3 * c4) *
      (1 - (yv c0 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c0) / 2) * s0 +
        yv c1 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c1) / 2) * s1 +
        yv c2 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c2) / 2) * s2 +
        yv c3 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c3) / 2) * s3 +
        yv c4 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c4) / 2) * s4)) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  have p2 : (0 : ℝ) < c2 := by exact_mod_cast (by omega : 0 < c2)
  have p3 : (0 : ℝ) < c3 := by exact_mod_cast (by omega : 0 < c3)
  have p4 : (0 : ℝ) < c4 := by exact_mod_cast (by omega : 0 < c4)
  have y0 := yv_nonneg c0; have y1 := yv_nonneg c1; have y2 := yv_nonneg c2
  have y3 := yv_nonneg c3; have y4 := yv_nonneg c4
  have z0 := yv_le h0; have z1 := yv_le h1; have z2 := yv_le h2
  have z3 := yv_le h3; have z4 := yv_le h4
  have e0 := chord1 p0 hs0.1 hs0.2
  have e1 := chord1 p1 hs1.1 hs1.2
  have e2 := chord1 p2 hs2.1 hs2.2
  have e3 := chord1 p3 hs3.1 hs3.2
  have e4 := chord1 p4 hs4.1 hs4.2
  have d0 := dbd y0 z0 hs0
  have d1 := dbd y1 z1 hs1
  have d2 := dbd y2 z2 hs2
  have d3 := dbd y3 z3 hs3
  have d4 := dbd y4 z4 hs4
  have r0 : 0 ≤ 1 / ((c0 : ℝ) + s0) := by have := hs0.1; positivity
  have r1 : 0 ≤ 1 / ((c1 : ℝ) + s1) := by have := hs1.1; positivity
  have r2 : 0 ≤ 1 / ((c2 : ℝ) + s2) := by have := hs2.1; positivity
  have r3 : 0 ≤ 1 / ((c3 : ℝ) + s3) := by have := hs3.1; positivity
  have r4 : 0 ≤ 1 / ((c4 : ℝ) + s4) := by have := hs4.1; positivity
  have hprod := mul5_le' e0 e1 e2 e3 e4 r0 r1 r2 r3 r4
  refine hprod.trans ?_
  have e : 1 / (c0 : ℝ) * (1 - 1 / ((c0 : ℝ) + 1) * s0) * (1 / (c1 : ℝ) *
      (1 - 1 / ((c1 : ℝ) + 1) * s1)) * (1 / (c2 : ℝ) * (1 - 1 / ((c2 : ℝ) + 1) * s2)) *
      (1 / (c3 : ℝ) * (1 - 1 / ((c3 : ℝ) + 1) * s3)) *
      (1 / (c4 : ℝ) * (1 - 1 / ((c4 : ℝ) + 1) * s4)) = 1 / ((c0 : ℝ) * c1 * c2 * c3 * c4) *
        ((1 - yv c0 * s0) * (1 - yv c1 * s1) * (1 - yv c2 * s2) * (1 - yv c3 * s3) *
          (1 - yv c4 * s4)) := by
    simp only [yv]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b := bonf5 d0 d1 d2 d3 d4
  exact b.trans (lin5 y0 y1 y2 y3 y4 hs0 hs1 hs2 hs3 hs4)

/-- The weight `1 - s`. -/
def idm (s : ℝ) : ℝ := 1 - idc s

lemma wt_idm : Wt idm :=
  ⟨measurable_const.sub wt_idc.1, fun s => ⟨by unfold idm; linarith [(wt_idc.2 s).2],
    by unfold idm; linarith [(wt_idc.2 s).1]⟩⟩

lemma idm_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : idm s = 1 - s := by
  unfold idm idc; rw [min_eq_left h1, max_eq_right h0]

lemma mg_idm {χ : ℝ → ℝ} (hχ : Bdm χ) (v : ℝ) : Mg idm χ v = Mg one χ v - Mg idc χ v := by
  unfold Mg
  rw [← intervalIntegral.integral_sub (mg_ii wt_one hχ v) (mg_ii wt_idc hχ v)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [idm, one]; ring

/-- Thin band in the cell coordinate: `s ≥ 1 - w(4)`. -/
def thq (X : ℕ) (s : ℝ) : ℝ := if 1 - wq X 4 ≤ s then 1 else 0

lemma wt_thq (X : ℕ) : Wt (thq X) :=
  ⟨Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const, fun s => by unfold thq; split_ifs <;> norm_num⟩

lemma thq_supp (X : ℕ) {s : ℝ} (hs : s < 1 - wq X 4) : thq X s = 0 := by
  unfold thq; rw [if_neg (not_le.mpr hs)]

/-- Thin bit of a real. -/
def thb (X : ℕ) (t : ℝ) : ℝ := if ds3Thin X t then 1 else 0

lemma thb_nonneg (X : ℕ) (t : ℝ) : 0 ≤ thb X t := by unfold thb; split_ifs <;> norm_num

lemma thb_le_thq {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) :
    thb X t ≤ thq X (wq X t - ds3CellX X t) := by
  unfold thb
  split_ifs with h
  · have hx0 : 0 < x X := by linarith
    have ht0 : 0 < t := by linarith
    unfold ds3Thin at h
    rw [Real.rpow_def_of_pos hx0] at h
    have h' : Ex X ((ds3CellX X t : ℝ) + 1) ≤ 4 * t := by
      unfold Ex
      rw [show Real.log (x X) * ((ds3CellX X t : ℝ) + 1) / 524 =
        Real.log (x X) * (((ds3CellX X t : ℝ) + 1) / 524) by ring]
      exact h
    have h2 := wq_mono hx (Ex_pos X _) h'
    unfold Ex at h2
    rw [wq_exp X hx, wq_mul (by norm_num) ht0] at h2
    unfold thq
    rw [if_pos (by linarith)]
  · unfold thq; split_ifs <;> norm_num

lemma measurable_thb (X : ℕ) : Measurable (thb X) := by
  unfold thb
  refine Measurable.ite ?_ measurable_const measurable_const
  unfold ds3Thin
  refine measurableSet_le ?_ (measurable_const.mul measurable_id)
  exact (Measurable.of_discrete (f := fun n : ℕ => x X ^ (((n : ℝ) + 1) / 524))).comp
    (measurable_cellQ X)

end Ds3Am

end

end Goldbach
