import Mathlib
import GRHCompact.Statements
import Goldbach.DoubleSieveTwistPerron
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.AnalyticAtDslope
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.DirichletLZerosInWindowFiniteAndPosOrder

/-!
# Double sieve, module T, stage 3: the residue identity on the shifted rectangle

In the variable `w = s + iτ` the rectangle is `1/4 ≤ Re w ≤ c`, `|Im w - τ| ≤ T`, and the integrand
is `integrand χ τ u w = -L'/L(w) · weight τ u w`, `weight τ u w = u^{w - iτ} / (w - iτ)`.

Poles inside (χ primitive mod `N`, GRH):
* the zeros `ρ` with `|Im ρ - τ| < T` (all on `Re ρ = 1/2`), residue `-ord(ρ) · weight τ u ρ`;
* `w = 1` if `N = 1` **and** `|τ| < T`, residue `weight τ u 1 = u^{1 - iτ} / (1 - iτ)`.
  For `N = 1` and `|τ| > T` the pole lies outside the rectangle and contributes nothing.
The factor `1 / (w - iτ)` has no pole in `Re w ≥ 1/4`; the trivial zeros lie in `Re w ≤ 0`.
-/

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory.Mem.An GlobalTheory.ExplicitRect

namespace Goldbach.DSTwist

/-- The weight `u^{w - iτ} / (w - iτ)`. -/
noncomputable def weight (τ u : ℝ) (w : ℂ) : ℂ := (u : ℂ) ^ (w - τ * I) / (w - τ * I)

theorem integrand_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ u : ℝ) (w : ℂ) :
    integrand χ τ u w = -(deriv (LFunction χ) w / LFunction χ w) * weight τ u w := by
  rw [integrand, weight, mul_div_assoc]

theorem sub_mul_I_ne_zero {w : ℂ} (τ : ℝ) (hw : 0 < w.re) : w - τ * I ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  simp at h2
  linarith

theorem analyticAt_weight {τ u : ℝ} (hu : 0 < u) {p : ℂ} (hp : p - τ * I ≠ 0) :
    AnalyticAt ℂ (weight τ u) p := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => s - τ * I) p := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun s : ℂ => (u : ℂ) ^ (s - τ * I)) p :=
    analyticAt_const.cpow h1 (Complex.ofReal_mem_slitPlane.2 hu)
  exact h2.div h1 hp

theorem differentiableAt_integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {τ u : ℝ}
    (hu : 0 < u) {w : ℂ} (hLa : AnalyticAt ℂ (LFunction χ) w) (hLw : LFunction χ w ≠ 0)
    (hw : w - τ * I ≠ 0) : DifferentiableAt ℂ (integrand χ τ u) w := by
  have h1 : DifferentiableAt ℂ (fun w => -(deriv (LFunction χ) w / LFunction χ w)) w :=
    (hLa.deriv.differentiableAt.div hLa.differentiableAt hLw).neg
  have h2 : DifferentiableAt ℂ (weight τ u) w := (analyticAt_weight hu hw).differentiableAt
  have h3 := h1.mul h2
  have e : integrand χ τ u =
      fun w => -(deriv (LFunction χ) w / LFunction χ w) * weight τ u w :=
    funext (integrand_eq χ τ u)
  rw [e]
  exact h3

/-- Simple pole of `φ` times an analytic weight. -/
theorem expand_weight {φ g W : ℂ → ℂ} {p k : ℂ} (hW : AnalyticAt ℂ W p) (hg : AnalyticAt ℂ g p)
    (hφ : ∀ᶠ s in 𝓝[≠] p, φ s = k / (s - p) + g s) :
    ∃ (a : ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G p ∧ ∀ᶠ s in 𝓝[≠] p,
      -(φ s) * W s = a / (s - p) ^ 2 + (-(k * W p)) / (s - p) + G s := by
  refine ⟨0, fun s => -(k * dslope W p s) - g s * W s,
    ((analyticAt_const.mul (analyticAt_dslope hW)).neg).sub (hg.mul hW), ?_⟩
  filter_upwards [hφ, self_mem_nhdsWithin] with s hs hsp
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hexp : W s = W p + (s - p) * dslope W p s := eq_add_dslope W p s
  rw [hs, hexp]
  field_simp
  ring

/-- The contour identity solved for the right vertical side. -/
theorem contour_rearrange (H₁ H₂ V W M S : ℂ)
    (hid : H₁ - H₂ + I * V - I * W = 2 * (Real.pi : ℂ) * I * (M - S)) :
    (1 / (2 * (Real.pi : ℂ))) * V - M + S =
      (1 / (2 * (Real.pi : ℂ))) * (W + I * (H₁ - H₂)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk : (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ)) = 1 := by field_simp
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (-I * (1 / (2 * (Real.pi : ℂ)))) * hid
    + ((1 / (2 * (Real.pi : ℂ))) * V - (1 / (2 * (Real.pi : ℂ))) * W
      - (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ)) * (M - S)) * hI
    + (M - S) * hk

theorem norm_inv_two_pi_mul_le (H₁ H₂ W : ℂ) :
    ‖(1 / (2 * (Real.pi : ℂ))) * (W + I * (H₁ - H₂))‖ ≤ ‖W‖ + ‖H₁‖ + ‖H₂‖ := by
  have h1 : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have h2 : ‖W + I * (H₁ - H₂)‖ ≤ ‖W‖ + ‖H₁‖ + ‖H₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith [norm_sub_le H₁ H₂]
  rw [norm_mul]
  have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  linarith

/-- Residue identity on the rectangle `1/4 ≤ Re w ≤ c`, `|Im w - τ| ≤ T`. -/
theorem residue_identity (hGRH : DirichletLZerosOnLine) (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (τ u c T : ℝ) (hu : 1 < u) (hc : 1 < c)
    (hT : 0 < T) (hτT : |τ| ≠ T)
    (hside : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ c → |s.im - τ| = T → LFunction χ s ≠ 0)
    (Z : Finset ℂ)
    (hZ : ∀ ρ, ρ ∈ Z ↔ (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ T ∧ LFunction χ ρ = 0)) :
    (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u ((x : ℂ) + ((-T + τ : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u ((x : ℂ) + ((T + τ : ℝ) : ℂ) * I))
      + I * (∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u ((c : ℂ) + (y : ℂ) * I))
      - I * (∫ y : ℝ in (-T + τ)..(T + τ),
          integrand χ τ u (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    = 2 * Real.pi * I * ((if N = 1 ∧ |τ| < T then weight τ u 1 else 0)
        - ∑ ρ ∈ Z, (zmult χ ρ : ℂ) * weight τ u ρ) := by
  classical
  have hu0 : (0 : ℝ) < u := by linarith
  have hZre : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    obtain ⟨h0, h1, _, hL⟩ := (hZ ρ).1 hρ
    exact hGRH N χ ρ h0 h1 hL
  have hZim : ∀ ρ ∈ Z, |ρ.im - τ| < T := fun ρ hρ => by
    obtain ⟨h0, h1, hT', hL⟩ := (hZ ρ).1 hρ
    refine lt_of_le_of_ne hT' fun h => ?_
    exact hside ρ (by rw [hZre ρ hρ]; norm_num) (by rw [hZre ρ hρ]; linarith) h hL
  have hZ1 : (1 : ℂ) ∉ Z := fun h => by
    have h2 := hZre 1 h
    norm_num at h2
  have hZins : ∀ ρ ∈ Z, (1 / 4 : ℝ) < ρ.re ∧ ρ.re < c ∧ -T + τ < ρ.im ∧ ρ.im < T + τ :=
    fun ρ hρ => by
      have h1 := hZre ρ hρ
      have h2 := abs_lt.mp (hZim ρ hρ)
      exact ⟨by rw [h1]; norm_num, by rw [h1]; linarith, by linarith [h2.1], by linarith [h2.2]⟩
  let r : ℂ → ℂ := fun p => if p = 1 then weight τ u 1
    else -((analyticOrderNatAt (LFunction χ) p : ℂ) * weight τ u p)
  have hrZ : ∑ p ∈ Z, r p = -∑ p ∈ Z, (zmult χ p : ℂ) * weight τ u p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p ≠ 1 := fun h => hZ1 (h ▸ hp)
    simp only [r, if_neg hp1]
    rfl
  have hr1 : r 1 = weight τ u 1 := by simp [r]
  have hexpZ : ∀ p ∈ Z, ∃ (a : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g p ∧
      ∀ᶠ s in nhdsWithin p {p}ᶜ,
        integrand χ τ u s = a / (s - p) ^ 2 + r p / (s - p) + g s := by
    intro p hp
    have hp1 : p ≠ 1 := fun h => hZ1 (h ▸ hp)
    have hpτ : p - τ * I ≠ 0 := sub_mul_I_ne_zero τ (by rw [hZre p hp]; norm_num)
    obtain ⟨g, hg, hφp⟩ := logDeriv_pole (analyticOff χ p hp1) (order_ne_top χ hp1)
    obtain ⟨a, G, hG, hfe⟩ := expand_weight
      (φ := fun s => deriv (LFunction χ) s / LFunction χ s) (analyticAt_weight hu0 hpτ) hg hφp
    have hr : r p = -((analyticOrderNatAt (LFunction χ) p : ℂ) * weight τ u p) := by
      simp only [r, if_neg hp1]
    refine ⟨a, G, hG, ?_⟩
    rw [hr]
    filter_upwards [hfe] with s hs
    rw [integrand_eq]
    exact hs
  have hexp1 : N = 1 → ∃ (a : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ,
        integrand χ τ u s = a / (s - 1) ^ 2 + r 1 / (s - 1) + g s := by
    intro hN
    have h1τ : (1 : ℂ) - τ * I ≠ 0 := sub_mul_I_ne_zero τ (by norm_num)
    obtain ⟨g1, hg1, hφ1⟩ := logDeriv_one hχ
    obtain ⟨a, G, hG, hfe⟩ := expand_weight
      (φ := fun s => deriv (LFunction χ) s / LFunction χ s) (analyticAt_weight hu0 h1τ) hg1 hφ1
    have hr : r 1 = -((if N = 1 then (-1 : ℂ) else 0) * weight τ u 1) := by
      rw [hr1, if_pos hN]
      ring
    refine ⟨a, G, hG, ?_⟩
    rw [hr]
    filter_upwards [hfe] with s hs
    rw [integrand_eq]
    exact hs
  have hdiffpt : ∀ s : ℂ, 1 / 4 ≤ s.re → -T + τ ≤ s.im → s.im ≤ T + τ → s ∉ Z →
      (s = 1 → N ≠ 1) → DifferentiableAt ℂ (integrand χ τ u) s := by
    intro s hre1 him1 him2 hsZ hs1
    have hsτ : s - τ * I ≠ 0 := sub_mul_I_ne_zero τ (by linarith)
    by_cases h1 : s = 1
    · have hN := hs1 h1
      have hχ1 : χ ≠ 1 := by
        intro h
        rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hχ
        exact hN hχ.symm
      rw [h1] at hsτ ⊢
      exact differentiableAt_integrand χ hu0 ((differentiable_LFunction hχ1).analyticAt 1)
        (LFunction_apply_one_ne_zero hχ1) hsτ
    · have hLs : LFunction χ s ≠ 0 := by
        intro hL
        by_cases h1' : 1 ≤ s.re
        · exact LFunction_ne_zero_of_one_le_re χ (.inr h1) h1' hL
        · have hI : |s.im - τ| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
          exact hsZ ((hZ s).2 ⟨by linarith, by linarith, hI, hL⟩)
      exact differentiableAt_integrand χ hu0 (analyticOff χ s h1) hLs hsτ
  have hrect1 : (1 / 4 : ℝ) < c := by linarith
  have hrect2 : -T + τ < T + τ := by linarith
  by_cases hP : N = 1 ∧ |τ| < T
  · obtain ⟨hN, hτ⟩ := hP
    have hτ' := abs_lt.mp hτ
    have hins : ∀ p ∈ insert (1 : ℂ) Z,
        (⟨1 / 4, -T + τ⟩ : ℂ).re < p.re ∧ p.re < (⟨c, T + τ⟩ : ℂ).re ∧
        (⟨1 / 4, -T + τ⟩ : ℂ).im < p.im ∧ p.im < (⟨c, T + τ⟩ : ℂ).im := by
      intro p hp
      show (1 / 4 : ℝ) < p.re ∧ p.re < c ∧ -T + τ < p.im ∧ p.im < T + τ
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · refine ⟨by norm_num, by rw [Complex.one_re]; exact hc, ?_, ?_⟩
        · rw [Complex.one_im]
          linarith [hτ'.2]
        · rw [Complex.one_im]
          linarith [hτ'.1]
      · exact hZins p hpZ
    have hdiff : DifferentiableOn ℂ (integrand χ τ u)
        ((Set.Icc (⟨1 / 4, -T + τ⟩ : ℂ).re (⟨c, T + τ⟩ : ℂ).re ×ℂ
          Set.Icc (⟨1 / 4, -T + τ⟩ : ℂ).im (⟨c, T + τ⟩ : ℂ).im) \
            ↑(insert (1 : ℂ) Z)) := by
      intro s hs
      obtain ⟨hsR, hsS⟩ := hs
      rw [Complex.mem_reProdIm] at hsR
      obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hsR
      have hs1 : s ≠ 1 := fun h' => hsS (by simp [h'])
      have hsZ : s ∉ Z := fun h' => hsS (by simp [h'])
      exact (hdiffpt s hre1 him1 him2 hsZ (fun h => absurd h hs1)).differentiableWithinAt
    have hexp : ∀ p ∈ insert (1 : ℂ) Z, ∃ (a : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g p ∧
        ∀ᶠ s in nhdsWithin p {p}ᶜ,
          integrand χ τ u s = a / (s - p) ^ 2 + r p / (s - p) + g s := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · exact hexp1 hN
      · exact hexpZ p hpZ
    have key : (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u (x + ((-T + τ : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u (x + ((T + τ : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u ((c : ℂ) + y * I)) -
        I * (∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u (((1 / 4 : ℝ) : ℂ) + y * I))
        = 2 * Real.pi * I * ∑ p ∈ insert (1 : ℂ) Z, r p :=
      GlobalTheory.ResRect.residue_rectangle (integrand χ τ u) ⟨1 / 4, -T + τ⟩ ⟨c, T + τ⟩
        (insert (1 : ℂ) Z) r hrect1 hrect2 hins hdiff hexp
    refine key.trans ?_
    rw [Finset.sum_insert hZ1, hrZ, if_pos ⟨hN, hτ⟩, hr1]
    ring
  · have hins : ∀ p ∈ Z,
        (⟨1 / 4, -T + τ⟩ : ℂ).re < p.re ∧ p.re < (⟨c, T + τ⟩ : ℂ).re ∧
        (⟨1 / 4, -T + τ⟩ : ℂ).im < p.im ∧ p.im < (⟨c, T + τ⟩ : ℂ).im := fun p hp => hZins p hp
    have hdiff : DifferentiableOn ℂ (integrand χ τ u)
        ((Set.Icc (⟨1 / 4, -T + τ⟩ : ℂ).re (⟨c, T + τ⟩ : ℂ).re ×ℂ
          Set.Icc (⟨1 / 4, -T + τ⟩ : ℂ).im (⟨c, T + τ⟩ : ℂ).im) \ ↑Z) := by
      intro s hs
      obtain ⟨hsR, hsS⟩ := hs
      rw [Complex.mem_reProdIm] at hsR
      obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hsR
      have hsZ : s ∉ Z := fun h' => hsS (Finset.mem_coe.mpr h')
      refine (hdiffpt s hre1 him1 him2 hsZ (fun h hN => hP ⟨hN, ?_⟩)).differentiableWithinAt
      change -T + τ ≤ s.im at him1
      change s.im ≤ T + τ at him2
      rw [h, Complex.one_im] at him1 him2
      exact lt_of_le_of_ne (abs_le.mpr ⟨by linarith, by linarith⟩) hτT
    have key : (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u (x + ((-T + τ : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u (x + ((T + τ : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u ((c : ℂ) + y * I)) -
        I * (∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u (((1 / 4 : ℝ) : ℂ) + y * I))
        = 2 * Real.pi * I * ∑ p ∈ Z, r p :=
      GlobalTheory.ResRect.residue_rectangle (integrand χ τ u) ⟨1 / 4, -T + τ⟩ ⟨c, T + τ⟩
        Z r hrect1 hrect2 hins hdiff hexpZ
    refine key.trans ?_
    rw [hrZ, if_neg hP]
    ring

end Goldbach.DSTwist
