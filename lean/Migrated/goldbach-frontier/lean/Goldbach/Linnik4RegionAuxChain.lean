import Goldbach.Linnik4Defs
import Goldbach.LinnikDeviationAuxMean

/-!
# Module 4R, part 1: the alternating transfer chain (plan §2.8(a))

For a half-space `h` and a starting parity `s`, the density of one block of `n` consecutive
exponents is `D h s n y = ∏_{k<n} tilt_{φ_k} (2^k y)`, where `φ_k = (a₁, a₂)` if `k + s` is even
and `(a₃, a₄)` otherwise.

* `integral_mul_D_succ`: peeling the lowest exponent with the doubling change of variables,
  `∫₀¹ g · D h s (n+1) = ∫₀¹ (L_{φ_s} g) · D h (s+1) n`;
* `chain`: if `g ≤ c · fin s`, then `∫₀¹ g · D h s n ≤ c · ∏_{k<n} μ(s+k) · ∫₀¹ fin (s+n)`, where
  `fin s = f₂` for even `s` and `f₁` for odd `s` (the two inequalities of `CWCert`, alternately);
* `cw_integral`: `CWCert h` gives `∫₀¹ D h s n ≤ K · exp (b - rate·log 2)^n` for all `s, n`.
-/

namespace Goldbach.Linnik4.Region

open Finset MeasureTheory Linnik Linnik.Deviation

noncomputable section

/-- The tilt of an element of parity `t` (even: first component, `(a₁, a₂)`). -/
def tiltAt (h : HalfSpace) (t : ℕ) (x : ℝ) : ℝ :=
  if Even t then tilt h.a1 h.a2 x else tilt h.a3 h.a4 x

/-- Density of a block of `n` exponents whose `k`-th element has parity `k + s`. -/
def D (h : HalfSpace) (s n : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ range n, tiltAt h (k + s) ((2 : ℝ) ^ k * y)

/-- The transfer operator of the element of parity `s`. -/
def trans (h : HalfSpace) (s : ℕ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (tiltAt h s (y / 2) * g (y / 2) + tiltAt h s (y / 2 + 1 / 2) * g (y / 2 + 1 / 2)) / 2

lemma tilt_pos (a b x : ℝ) : 0 < tilt a b x := Real.exp_pos _

lemma tiltAt_pos (h : HalfSpace) (t : ℕ) (x : ℝ) : 0 < tiltAt h t x := by
  unfold tiltAt; split_ifs <;> exact tilt_pos _ _ _

lemma continuous_tilt (a b : ℝ) : Continuous (tilt a b) := by
  unfold tilt; fun_prop

lemma continuous_tiltAt (h : HalfSpace) (t : ℕ) : Continuous (tiltAt h t) := by
  unfold tiltAt; split_ifs <;> exact continuous_tilt _ _

lemma tilt_periodic (a b : ℝ) : Function.Periodic (tilt a b) 1 := by
  intro x
  unfold tilt
  have h1 : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma tiltAt_periodic (h : HalfSpace) (t : ℕ) : Function.Periodic (tiltAt h t) 1 := by
  unfold tiltAt; split_ifs <;> exact tilt_periodic _ _

lemma continuous_D (h : HalfSpace) (s n : ℕ) : Continuous (D h s n) := by
  unfold D
  exact continuous_finsetProd _ (fun k _ =>
    (continuous_tiltAt h _).comp (continuous_const.mul continuous_id))

lemma D_pos (h : HalfSpace) (s n : ℕ) (y : ℝ) : 0 < D h s n y :=
  prod_pos (fun _ _ => tiltAt_pos _ _ _)

lemma D_periodic (h : HalfSpace) (s n : ℕ) : Function.Periodic (D h s n) 1 := by
  intro y
  unfold D
  refine prod_congr rfl (fun k _ => ?_)
  have : (2 : ℝ) ^ k * (y + 1) = (2 : ℝ) ^ k * y + ((2 ^ k : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [this, ((tiltAt_periodic h _).nat_mul (2 ^ k)) ((2 : ℝ) ^ k * y)]

lemma D_zero (h : HalfSpace) (s : ℕ) (y : ℝ) : D h s 0 y = 1 := by
  simp [D]

lemma D_succ (h : HalfSpace) (s n : ℕ) (y : ℝ) :
    D h s (n + 1) y = tiltAt h s y * D h (s + 1) n (2 * y) := by
  unfold D
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl (fun k _ => ?_)
    rw [show k + 1 + s = k + (s + 1) by omega, pow_succ]
    ring_nf

lemma continuous_trans (h : HalfSpace) (s : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (trans h s g) := by
  unfold trans
  have h1 : Continuous fun y : ℝ => y / 2 := continuous_id.div_const 2
  have h2 : Continuous fun y : ℝ => y / 2 + 1 / 2 := h1.add continuous_const
  exact ((((continuous_tiltAt h s).comp h1).mul (hg.comp h1)).add
    (((continuous_tiltAt h s).comp h2).mul (hg.comp h2))).div_const 2

/-- Peeling the lowest exponent of a block. -/
lemma integral_mul_D_succ (h : HalfSpace) (s n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y in (0 : ℝ)..1, g y * D h s (n + 1) y =
      ∫ y in (0 : ℝ)..1, trans h s g y * D h (s + 1) n y := by
  have hf : Continuous fun y => g y * tiltAt h s y := hg.mul (continuous_tiltAt h s)
  have step : (fun y => g y * D h s (n + 1) y) =
      fun y => (g y * tiltAt h s y) * D h (s + 1) n (2 * y) := by
    funext y
    rw [D_succ]
    ring
  rw [step, integral_doubling hf (continuous_D h (s + 1) n) (D_periodic h (s + 1) n)]
  congr 1
  funext y
  unfold trans
  rw [show (y + 1) / 2 = y / 2 + 1 / 2 by ring]
  ring

/-- Monotonicity and homogeneity of the transfer operator. -/
lemma trans_le (h : HalfSpace) (s : ℕ) {g f : ℝ → ℝ} {c : ℝ} (hgf : ∀ y, g y ≤ c * f y)
    (y : ℝ) : trans h s g y ≤ c * trans h s f y := by
  unfold trans
  have t1 := tiltAt_pos h s (y / 2)
  have t2 := tiltAt_pos h s (y / 2 + 1 / 2)
  have e1 := mul_le_mul_of_nonneg_left (hgf (y / 2)) t1.le
  have e2 := mul_le_mul_of_nonneg_left (hgf (y / 2 + 1 / 2)) t2.le
  nlinarith

lemma trans_even (h : HalfSpace) {s : ℕ} (hs : Even s) (g : ℝ → ℝ) :
    trans h s g = transfer h.a1 h.a2 g := by
  funext y; simp [trans, transfer, tiltAt, hs]

lemma trans_odd (h : HalfSpace) {s : ℕ} (hs : ¬ Even s) (g : ℝ → ℝ) :
    trans h s g = transfer h.a3 h.a4 g := by
  funext y; simp [trans, transfer, tiltAt, hs]

section Chain

variable (h : HalfSpace) (f₁ f₂ : ℝ → ℝ) (μ₁ μ₂ : ℝ)

/-- The function the operator of parity `s` is applied to. -/
def fin (s : ℕ) : ℝ → ℝ := if Even s then f₂ else f₁
/-- The eigenvalue bound of the operator of parity `s`. -/
def mu (s : ℕ) : ℝ := if Even s then μ₁ else μ₂

lemma continuous_fin (h₁ : Continuous f₁) (h₂ : Continuous f₂) (s : ℕ) :
    Continuous (fin f₁ f₂ s) := by
  unfold fin; split_ifs <;> assumption

lemma mu_mul_succ (t : ℕ) : mu μ₁ μ₂ t * mu μ₁ μ₂ (t + 1) = μ₁ * μ₂ := by
  unfold mu
  by_cases ht : Even t
  · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [ht, this]
  · have : Even (t + 1) := (Nat.not_even_iff_odd.mp ht).add_one
    simp [ht, this, mul_comm]

lemma mu_pos (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) (t : ℕ) : 0 < mu μ₁ μ₂ t := by
  unfold mu; split_ifs <;> assumption

/-- The two certificate inequalities in the parity-indexed form. -/
lemma trans_fin (hT₁ : ∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y)
    (hT₂ : ∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) (s : ℕ) (y : ℝ) :
    trans h s (fin f₁ f₂ s) y ≤ mu μ₁ μ₂ s * fin f₁ f₂ (s + 1) y := by
  by_cases hs : Even s
  · have hs1 : ¬ Even (s + 1) := Nat.not_even_iff_odd.mpr hs.add_one
    rw [trans_even h hs]
    simpa [fin, mu, hs, hs1] using hT₁ y
  · have hs1 : Even (s + 1) := (Nat.not_even_iff_odd.mp hs).add_one
    rw [trans_odd h hs]
    simpa [fin, mu, hs, hs1] using hT₂ y

/-- The alternating chain of the two inequalities, for either starting parity. -/
lemma chain (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hT₁ : ∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y)
    (hT₂ : ∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ (n s : ℕ) (c : ℝ) (g : ℝ → ℝ), 0 ≤ c → Continuous g → (∀ y, g y ≤ c * fin f₁ f₂ s y) →
      ∫ y in (0 : ℝ)..1, g y * D h s n y ≤
        c * (∏ k ∈ range n, mu μ₁ μ₂ (s + k)) * ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := by
  intro n
  induction n with
  | zero =>
    intro s c g _ hg hgc
    simp only [D_zero, mul_one, range_zero, prod_empty, add_zero]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_fin f₁ f₂ h₁ h₂ s)).intervalIntegrable _ _)
      (fun y _ => hgc y)
  | succ n ih =>
    intro s c g hc hg hgc
    rw [integral_mul_D_succ h s n hg]
    have hle : ∀ y, trans h s g y ≤ (c * mu μ₁ μ₂ s) * fin f₁ f₂ (s + 1) y := by
      intro y
      have a := trans_le h s hgc y
      have b := trans_fin h f₁ f₂ μ₁ μ₂ hT₁ hT₂ s y
      have := mul_le_mul_of_nonneg_left b hc
      nlinarith
    have hrec := ih (s + 1) (c * mu μ₁ μ₂ s) (trans h s g)
      (mul_nonneg hc (mu_pos μ₁ μ₂ hμ₁ hμ₂ s).le) (continuous_trans h s hg) hle
    rw [show s + 1 + n = s + (n + 1) by omega] at hrec
    refine hrec.trans (le_of_eq ?_)
    rw [prod_range_succ']
    have : ∏ k ∈ range n, mu μ₁ μ₂ (s + 1 + k) = ∏ k ∈ range n, mu μ₁ μ₂ (s + (k + 1)) :=
      prod_congr rfl (fun k _ => by rw [show s + 1 + k = s + (k + 1) by omega])
    rw [this, add_zero]
    ring

/-- The alternating product of the two eigenvalue bounds grows like `√(μ₁μ₂)^n`. -/
lemma prod_mu_le (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = μ₁ * μ₂)
    (s : ℕ) : ∀ n : ℕ,
      ∏ k ∈ range n, mu μ₁ μ₂ (s + k) ≤ (1 + μ₁ / ρ + μ₂ / ρ) * ρ ^ n := by
  have hq1 : 0 < μ₁ / ρ := div_pos hμ₁ hρ
  have hq2 : 0 < μ₂ / ρ := div_pos hμ₂ hρ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp; linarith
    | 1, _ =>
      simp only [range_one, prod_singleton, add_zero, pow_one]
      have : mu μ₁ μ₂ s ≤ (μ₁ / ρ + μ₂ / ρ) * ρ := by
        rw [add_mul, div_mul_cancel₀ _ hρ.ne', div_mul_cancel₀ _ hρ.ne']
        unfold mu; split_ifs <;> linarith
      nlinarith
    | n + 2, ih =>
      rw [prod_range_succ, prod_range_succ, mul_assoc,
        show s + (n + 1) = s + n + 1 by omega, mu_mul_succ]
      have := ih n (by omega)
      rw [← hρ2, pow_add]
      have hρ2' : 0 ≤ ρ ^ 2 := by positivity
      nlinarith

end Chain

/-- A continuous, 1-periodic, positive function is bounded below by a positive constant. -/
lemma exists_pos_lower {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ x, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (zero_le_one' ℝ))
    hf.continuousOn
  refine ⟨f x₀, hpos x₀, fun x => ?_⟩
  obtain ⟨y, hy, hfy⟩ := hper.exists_mem_Ico₀ one_pos x
  rw [hfy]
  exact hmin (Set.Ico_subset_Icc_self hy)

/-- The block integral of a certified half-space. -/
theorem cw_integral (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ s n : ℕ,
    ∫ y in (0 : ℝ)..1, D h s n y ≤ K * Real.exp (h.b - rate * Real.log 2) ^ n := by
  obtain ⟨f₁, f₂, μ₁, μ₂, hc₁, hc₂, hp₁, hp₂, hf₁, hf₂, hμ₁, hμ₂, hT₁, hT₂, hb⟩ := hc
  obtain ⟨δ₁, hδ₁, hl₁⟩ := exists_pos_lower hc₁ hp₁ hf₁
  obtain ⟨δ₂, hδ₂, hl₂⟩ := exists_pos_lower hc₂ hp₂ hf₂
  set δ := min δ₁ δ₂ with hδ
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂
  set ρ := Real.exp (Real.log (μ₁ * μ₂) / 2) with hρ
  have hρpos : 0 < ρ := Real.exp_pos _
  have hρ2 : ρ ^ 2 = μ₁ * μ₂ := by
    rw [hρ, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (μ₁ * μ₂) / 2) = Real.log (μ₁ * μ₂) by ring,
      Real.exp_log (mul_pos hμ₁ hμ₂)]
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  have hρlam : ρ ≤ lam := Real.exp_le_exp.mpr (by linarith)
  set I := (∫ y in (0 : ℝ)..1, f₁ y) + ∫ y in (0 : ℝ)..1, f₂ y with hI
  have hI₁ : 0 ≤ ∫ y in (0 : ℝ)..1, f₁ y :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => (hf₁ y).le)
  have hI₂ : 0 ≤ ∫ y in (0 : ℝ)..1, f₂ y :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => (hf₂ y).le)
  set Km := 1 + μ₁ / ρ + μ₂ / ρ with hKm
  have hKm : 0 < Km := by
    have := div_pos hμ₁ hρpos; have := div_pos hμ₂ hρpos; linarith
  refine ⟨δ⁻¹ * Km * (I + 1), by positivity, fun s n => ?_⟩
  have hstart : ∀ y, (fun _ : ℝ => (1 : ℝ)) y ≤ δ⁻¹ * fin f₁ f₂ s y := by
    intro y
    have hlow : δ ≤ fin f₁ f₂ s y := by
      unfold fin
      split_ifs
      · exact (min_le_right _ _).trans (hl₂ y)
      · exact (min_le_left _ _).trans (hl₁ y)
    rw [le_inv_mul_iff₀ hδpos]
    simpa using hlow
  have hch := chain h f₁ f₂ μ₁ μ₂ hc₁ hc₂ hT₁ hT₂ hμ₁ hμ₂ n s δ⁻¹ (fun _ => 1)
    (inv_nonneg.mpr hδpos.le) continuous_const hstart
  simp only [one_mul] at hch
  have hfin : ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y ≤ I + 1 := by
    unfold fin; split_ifs <;> linarith
  have hfin0 : 0 ≤ ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := by
    unfold fin; split_ifs <;> assumption
  have hP := prod_mu_le μ₁ μ₂ hμ₁ hμ₂ ρ hρpos hρ2 s n
  have hP0 : 0 ≤ ∏ k ∈ range n, mu μ₁ μ₂ (s + k) :=
    prod_nonneg (fun k _ => (mu_pos μ₁ μ₂ hμ₁ hμ₂ _).le)
  have hρn : ρ ^ n ≤ lam ^ n := pow_le_pow_left₀ hρpos.le hρlam n
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδpos.le
  calc ∫ y in (0 : ℝ)..1, D h s n y
      ≤ δ⁻¹ * (∏ k ∈ range n, mu μ₁ μ₂ (s + k)) * ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := hch
    _ ≤ δ⁻¹ * (Km * lam ^ n) * (I + 1) := by
      apply mul_le_mul _ hfin hfin0 (by positivity)
      apply mul_le_mul_of_nonneg_left _ hδi
      exact hP.trans (mul_le_mul_of_nonneg_left hρn hKm.le)
    _ = δ⁻¹ * Km * (I + 1) * lam ^ n := by ring

end

end Goldbach.Linnik4.Region
