import Goldbach.DoubleSieve7ModulusFourier
import Goldbach.DoubleSieve7SpectralEstimateFactors

namespace Goldbach.DS7

open Finset Function
open scoped ContDiff

noncomputable section

private def modulusKernel (R m : ℕ) (H : ℝ) (s : ℤ) (weight : ℝ → ℂ) (j i : ℕ) : ℂ :=
  if (i + 1).Coprime R then
    weight (((i + 1 : ℕ) : ℝ) / H) *
      Kloosterman.sum (m : ZMod (i + 1))
        ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) * (R : ZMod (i + 1))⁻¹)
  else 0

/-- The modulus average with a coefficient depending on the normalized
modulus. The independent parameter `j` remains on its original dyad. -/
def varyingModulusAverage (R m : ℕ) (H J : ℝ) (s : ℤ) (γ : ℕ → ℝ → ℂ) (weight : ℝ → ℂ) : ℂ :=
  ∑ j ∈ determinantDyad J, ∑ i ∈ range ⌈(5 / 2 : ℝ) * H⌉₊,
    γ j (((i + 1 : ℕ) : ℝ) / H) * modulusKernel R m H s weight j i

private theorem varyingModulusAverage_eq_tsum {R m : ℕ} {H J : ℝ} {s : ℤ} {γ : ℕ → ℝ → ℂ}
    {weight : ℝ → ℂ} {Γ : ℤ → ℕ → ℂ} (hsupport : support weight ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2))
    (hΓ : ∀ j ∈ determinantDyad J, ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
      HasSum (fun l : ℤ => Γ l j * modulusPhase (((l : ℝ) / 4) * u)) (γ j u)) :
    (∑' l : ℤ, classicalModulusAverage R m H J s (Γ l) weight ((l : ℝ) / 4)) =
      varyingModulusAverage R m H J s γ weight := by
  let I := range ⌈(5 / 2 : ℝ) * H⌉₊
  let u (i : ℕ) := ((i + 1 : ℕ) : ℝ) / H
  let A (j i : ℕ) := modulusKernel R m H s weight j i
  let F (j i : ℕ) (l : ℤ) := Γ l j * modulusPhase (((l : ℝ) / 4) * u i) * A j i
  have hF (j : ℕ) (hj : j ∈ determinantDyad J) (i : ℕ) : HasSum (F j i) (γ j (u i) * A j i) := by
    by_cases hu : u i ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · exact (hΓ j hj (u i) hu).mul_right (A j i)
    · have h0 : weight (u i) = 0 := notMem_support.mp (fun h => hu (hsupport h))
      have hA : A j i = 0 := by
        unfold A modulusKernel
        split_ifs
        · change weight (u i) * _ = 0
          simp [h0]
        · rfl
      simp [F, hA]
  have hmode (l : ℤ) : classicalModulusAverage R m H J s (Γ l) weight ((l : ℝ) / 4) =
      ∑ j ∈ determinantDyad J, ∑ i ∈ I, F j i l := by
    unfold classicalModulusAverage
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (i + 1).Coprime R
    · simp only [F, A, modulusKernel, if_pos hi, u]
      ring
    · simp [F, A, modulusKernel, hi]
  calc
    _ = ∑' l : ℤ, ∑ j ∈ determinantDyad J, ∑ i ∈ I, F j i l := tsum_congr hmode
    _ = ∑ j ∈ determinantDyad J, ∑' l : ℤ, ∑ i ∈ I, F j i l :=
      Summable.tsum_finsetSum (fun j hj => (hasSum_sum (fun i _ => hF j hj i)).summable)
    _ = ∑ j ∈ determinantDyad J, ∑ i ∈ I, γ j (u i) * A j i := by
      refine sum_congr rfl fun j hj => ?_
      rw [Summable.tsum_finsetSum (fun i _ => (hF j hj i).summable)]
      exact sum_congr rfl fun i _ => (hF j hj i).tsum_eq
    _ = _ := rfl

/-- Sum the individual period-four mode estimates. -/
theorem varying_modulus_bound_of_modes {R m : ℕ} {H J B : ℝ} {s : ℤ} {γ : ℕ → ℝ → ℂ}
    {weight : ℝ → ℂ} {Γ : ℤ → ℕ → ℂ} (hB : 0 ≤ B)
    (hsupport : support weight ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2))
    (hΓ : ∀ j ∈ determinantDyad J, ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
      HasSum (fun l : ℤ => Γ l j * modulusPhase (((l : ℝ) / 4) * u)) (γ j u))
    (hmode : ∀ l : ℤ, ‖classicalModulusAverage R m H J s (Γ l) weight ((l : ℝ) / 4)‖ ≤
      B * ((1 + |(l : ℝ) / 4|) ^ (7 : ℕ) * modulusModeDecay l)) :
    ‖varyingModulusAverage R m H J s γ weight‖ ≤ B * ∑' l : ℤ, ((1 + |(l : ℝ)|) ^ 2)⁻¹ := by
  let w (l : ℤ) : ℝ := ((1 + |(l : ℝ)|) ^ 2)⁻¹
  have hw : Summable w := DoubleSieve5Poisson.summable_int_weight
  let M (l : ℤ) := classicalModulusAverage R m H J s (Γ l) weight ((l : ℝ) / 4)
  have hNorm (l : ℤ) : ‖M l‖ ≤ B * w l :=
    (hmode l).trans (mul_le_mul_of_nonneg_left (modulusModeDecay_weighted_le l) hB)
  have hwM := hw.mul_left B
  have hMs : Summable (fun l => ‖M l‖) := hwM.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
  rw [← varyingModulusAverage_eq_tsum hsupport hΓ]
  calc
    _ ≤ ∑' l, ‖M l‖ := norm_tsum_le_tsum_norm hMs
    _ ≤ ∑' l, B * w l := hMs.tsum_le_tsum hNorm hwM
    _ = _ := tsum_mul_left

/-- Apply the smooth classical bound to every period-four coefficient
and sum the resulting estimates. The constant depends on the fixed
weight and epsilon. -/
theorem published_varying_modulus_bound (hP : PublishedKloostermanBoundWith (1 / 2))
    (weight : ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ weight)
    (hsupport : support weight ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R m : ℕ) (H J : ℝ) (s : ℤ) (γ : ℕ → ℝ → ℂ) (Γ : ℤ → ℕ → ℂ) (B : ℝ),
      0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) → 0 ≤ B →
      (∀ j ∈ determinantDyad J, ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
        HasSum (fun l : ℤ => Γ l j * modulusPhase (((l : ℝ) / 4) * u)) (γ j u)) →
      (∀ l, Real.sqrt (∑ j ∈ determinantDyad J, ‖Γ l j‖ ^ 2) ≤ B * modulusModeDecay l) →
      ‖varyingModulusAverage R m H J s γ weight‖ ≤ C * publishedScaleFactor R m H J ε * B := by
  obtain ⟨K, hK, hbound⟩ := published_classical_bound hP weight hsmooth hsupport ε hε
  let S : ℝ := ∑' l : ℤ, ((1 + |(l : ℝ)|) ^ 2)⁻¹
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  refine ⟨K * (1 + S), by positivity, ?_⟩
  intro R m H J s γ Γ B hR hm hH hJ hs hB hΓ hnorm
  let L := publishedScaleFactor R m H J ε
  have hL : 0 ≤ L := publishedScaleFactor_nonneg R m (by linarith) (by linarith) ε
  have hmode (l : ℤ) :
      ‖classicalModulusAverage R m H J s (Γ l) weight ((l : ℝ) / 4)‖ ≤
        (K * L * B) * ((1 + |(l : ℝ) / 4|) ^ (7 : ℕ) * modulusModeDecay l) := by
    calc
      _ ≤ K * L * ((1 + |(l : ℝ) / 4|) ^ (7 : ℕ) * Real.sqrt (∑ j ∈ determinantDyad J, ‖Γ l j‖ ^ 2)) :=
        hbound R m H J ((l : ℝ) / 4) s (Γ l) hR hm hH hJ hs
      _ ≤ K * L * ((1 + |(l : ℝ) / 4|) ^ (7 : ℕ) * (B * modulusModeDecay l)) := by gcongr; exact hnorm l
      _ = _ := by ring
  calc
    _ ≤ (K * L * B) * S := varying_modulus_bound_of_modes (by positivity) hsupport hΓ hmode
    _ ≤ (K * L * B) * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp [L]; ring

end

end Goldbach.DS7
