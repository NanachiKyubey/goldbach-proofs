import Goldbach.DoubleSieve5ShortMoment
import Goldbach.DoubleSieve5TypeI2ShellMoments

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan
open scoped Classical ContDiff

noncomputable section

/-- Stage 2's proposed correction of the differentiability hypothesis of topFourth. -/
def TopFourthSmooth : Prop :=
  ∀ (r K ε : ℝ) (family : ℕ → Set TwoSmoothBox) (Derv : ℕ → ℝ),
    0 < r → r < 1 / 400 → 1 ≤ K → 0 < ε → HasMaskedTwists family →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero q]
        (W : ℕ → ℝ → ℝ → ℂ),
        b ∈ family X → FixedBox X b K → x X ^ (1 / 2 - r) < (q : ℝ) → q ≤ Q X →
        d₀ ∣ q → d₁ ∣ q → d₂ ∣ q → t₁ ∣ q / d₁ → t₂ ∣ q / d₂ →
        (d₀ * d₁ * d₂ * t₁ * t₂ : ℝ) < x X ^ r →
        b.left ≤ x X ^ (1 / 2 - 5 * r) → b.right ≤ x X ^ (1 / 2 - 5 * r) →
        x X ^ (20 * r) ≤ min b.left b.right →
        (∀ n, ContDiff ℝ ∞ (fun uv : ℝ × ℝ => W n uv.1 uv.2)) →
        (∀ n (u v : ℝ), (u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3) → W n u v = 0) →
        (∀ n j (uv : ℝ × ℝ), ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => W n z.1 z.2) uv‖ ≤
          Derv j * x X ^ (11 * r * j) * L X ^ 2) →
        (∑ a : (ZMod q)ˣ, ‖project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) a‖ ^ 4) ≤
          C * q * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X))

/-- The full-unit moment pays for all unit numerators after inversion, multiplication
by a fixed unit, pullback to the original modulus and centering. -/
theorem project_fraction_fourth (ε K₀ : ℝ) (hε : 0 < ε) (hK₀ : 1 ≤ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q h : ℕ) [NeZero q] [NeZero h]
      (hq : h ∣ q) (F : ℝ) (J : ℕ) (c : ℕ → ℤ → ℂ) (P U : ℝ) (z : (ZMod h)ˣ),
      2 ≤ X → 2 ≤ h → (h : ℝ) ≤ x X ^ K₀ → 1 / 2 ≤ F → F ≤ x X ^ K₀ →
      1 ≤ J → (J : ℝ) ≤ x X ^ K₀ → 0 ≤ P → 0 ≤ U → (∀ n k, ‖c n k‖ ≤ U) →
      (∑ a : (ZMod q)ˣ, ‖project (fun v =>
        (P : ℂ) * shortFractionSum F J c ((z * (ZMod.unitsMap hq v)⁻¹ : (ZMod h)ˣ) : ZMod h)) a‖ ^ 4) ≤
        C * ((q.totient : ℝ) / h.totient) * (h : ℝ) * (P * F) ^ 4 *
          (1 + 2 * J / F) ^ 5 * (1 + F ^ 4 / h) * U ^ 4 * x X ^ ε := by
  obtain ⟨C, hC, hmoment⟩ := ds5_short_fourth_moment_units ε K₀ hε hK₀
  refine ⟨16 * C, by positivity, fun X q h _ _ hq F J c P U z hX hh hhX hF hFX hJ hJX hP hU hc => ?_⟩
  let f (v : ZMod h) := shortFractionSum F J c v
  let g (a : (ZMod h)ˣ) := (P : ℂ) * f ((z * a⁻¹ : (ZMod h)ˣ) : ZMod h)
  let E : (ZMod h)ˣ ≃ (ZMod h)ˣ := (Equiv.inv _).trans (Equiv.mulLeft z)
  have hLift := project_fourth_unitsMap hq g
  have hperm :
      (∑ a : (ZMod h)ˣ, ‖f ((z * a⁻¹ : (ZMod h)ˣ) : ZMod h)‖ ^ 4) =
        ∑ a : (ZMod h)ˣ, ‖f (a : ZMod h)‖ ^ 4 :=
    E.sum_comp (fun a : (ZMod h)ˣ => ‖f (a : ZMod h)‖ ^ 4)
  have hg : (∑ a : (ZMod h)ˣ, ‖g a‖ ^ 4) ≤
      P ^ 4 * (C * h * F ^ 4 * (1 + 2 * J / F) ^ 5 * (1 + F ^ 4 / h) * U ^ 4 * x X ^ ε) := calc
    _ = P ^ 4 * ∑ a : (ZMod h)ˣ, ‖f ((z * a⁻¹ : (ZMod h)ˣ) : ZMod h)‖ ^ 4 := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP, mul_pow, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hperm.le.trans (hmoment X h F J c U hX hh hhX hF hFX hJ hJX hU hc)
  calc
    _ ≤ 16 * ((q.totient : ℝ) / h.totient) * ∑ a : (ZMod h)ˣ, ‖g a‖ ^ 4 := hLift
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by rw [mul_pow]; ring)

end

end Goldbach.DoubleSieve5TypeI2Shell
