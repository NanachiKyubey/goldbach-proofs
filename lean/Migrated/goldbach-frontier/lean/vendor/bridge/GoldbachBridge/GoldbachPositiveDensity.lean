import GoldbachBridge.TargetScaleDensity
import GoldbachBridge.CentralPrimePairMean

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Explicit fractions for the ordered central prime-pair count at each
qualifying target and for the number of qualifying targets in the interval. -/
theorem central_prime_pair_density_explicit :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (X:ℝ)/364831153309351936 ≤
        ((scaleRichTargets 8 X (fun Y => reflectedSum Y primeIndicator primeIndicator)
          (1/1024)).card:ℝ) := by
  obtain ⟨T,hT⟩ := goldbach_scale_density_bound (A := 8) (B := 1179712) (D := 2) (L₀ := 128)
    (fun Y => reflectedSum Y primeIndicator primeIndicator) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hl he => central_goldbach_count_uniform_upper hl he) central_prime_pair_mean_two
  refine ⟨T,?_⟩
  intro X hX
  convert hT X hX using 1 <;> norm_num
  all_goals ring

/-- In every sufficiently large scale interval, a fixed positive proportion
of even targets have at least a fixed fraction of their central Goldbach scale
in genuine ordered pairs of primes. -/
theorem central_prime_pair_target_density :
    ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((scaleRichTargets 8 X (fun Y => reflectedSum Y primeIndicator primeIndicator) θ).card:ℝ) := by
  obtain ⟨T,hT⟩ := central_prime_pair_density_explicit
  refine ⟨1/1024,by norm_num,1/364831153309351936,by norm_num,T,fun X hX => ?_⟩
  simpa only [one_div_mul_eq_div] using hT X hX

end GoldbachBridge.RoughReflection
