import Goldbach.Kloosterman
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Classical-sum formulation of the instance of Pascadi (5.20) used in X1. -/

namespace Goldbach.DS7

open scoped BigOperators

noncomputable section

def determinantDyad (J : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊J⌋₊ ⌊2 * J⌋₊

def modulusPhase (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- The summation index `i` enumerates the positive classical moduli `i + 1`. -/
def classicalModulusAverage (R m : ℕ) (H J : ℝ) (s : ℤ) (γ : ℕ → ℂ)
    (ω : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∑ j ∈ determinantDyad J, γ j *
    ∑ i ∈ Finset.range ⌈(5 / 2 : ℝ) * H⌉₊,
      if (i + 1).Coprime R then
        let u := ((i + 1 : ℕ) : ℝ) / H
        ω u * modulusPhase (τ * u) *
          Goldbach.Kloosterman.sum (m : ZMod (i + 1))
            ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) * (R : ZMod (i + 1))⁻¹)
      else 0

/-- The `Γ₀(R)` instance of Pascadi Corollary 5.5 at the cusps `∞, 1`,
with `Z = Y_J = 1`, arbitrary `γ`, and exceptional exponent `α`.
`τ` allows the modulus weight to vary with the Fourier mode at the indicated cost. -/
def PublishedKloostermanBoundWith (α : ℝ) : Prop :=
  ∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω →
    Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
        0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) →
        let C : ℝ := H * Real.sqrt R
        let g : ℝ := Nat.gcd R m
        let d : ℝ := g * m
        let M : ℝ := (m : ℝ) * J
        let T : ℝ := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) *
          Real.sqrt (max J (R : ℝ)))
        let A : ℝ := Real.sqrt (∑ j ∈ determinantDyad J, ‖γ j‖ ^ 2)
        ‖classicalModulusAverage R m H J s γ ω τ‖ ≤
          K * (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε *
            (1 + T) ^ α * (C ^ 2 * A / (C + Real.sqrt M)) *
            Real.sqrt (1 + M / C ^ 2 + Real.sqrt d / (R : ℝ)) *
            Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))

/-- DS7 uses the instance with Selberg's exponent `1/2`. -/
abbrev PublishedKloostermanBound : Prop := PublishedKloostermanBoundWith (1 / 2)

theorem publishedKloostermanBound_mono {α β : ℝ} (hab : α ≤ β)
    (hP : PublishedKloostermanBoundWith α) : PublishedKloostermanBoundWith β := by
  intro ω hω hs ε hε
  obtain ⟨K, hK, hbound⟩ := hP ω hω hs ε hε
  refine ⟨K, hK, ?_⟩
  intro R m H J τ s γ hR hm hH hJ hsign
  have hH₀ : 0 < H := by linarith
  have hJ₀ : 0 < J := by linarith
  let C := H * Real.sqrt (R : ℝ)
  let g := (R.gcd m : ℝ)
  let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) * Real.sqrt (max J (R : ℝ)))
  have hT : 0 ≤ T := by dsimp [T, C]; positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + T) hab
  exact (hbound R m H J τ s γ hR hm hH hJ hsign).trans (by gcongr)

theorem publishedKloostermanBound_sevenOver32_to_half
    (hP : PublishedKloostermanBoundWith (7 / 32)) : PublishedKloostermanBoundWith (1 / 2) :=
  publishedKloostermanBound_mono (by norm_num) hP

end

end Goldbach.DS7
