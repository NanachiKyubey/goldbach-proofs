import GoldbachBridge.JointDivisor

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- Complementing one divisor reflects its logarithm about half the parent's logarithm. -/
theorem divisor_functional_reflection {n : ℕ} (hs : Squarefree n) (f : ℝ → ℝ) :
    divisorFunctional n (fun x => f (Real.log n - x)) = muReal n * divisorFunctional n f := by
  let A (d : ℕ) := muReal d * f (Real.log n - Real.log d)
  change (∑ d ∈ n.divisors, A d) = _
  rw [← Nat.sum_div_divisors n A]
  unfold divisorFunctional
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  have hm : muReal (n/d) = muReal n * muReal d := by
    unfold muReal
    exact_mod_cast moebius_complement hs (Nat.dvd_of_mem_divisors hd)
  dsimp only [A]
  rw [hm, log_divisor_complement hd]
  ring_nf

/-- The complementary relation can be imposed on a smooth transition, at every width. -/
theorem odd_divisor_fold {n : ℕ} (hs : Squarefree n) (hodd : muReal n = -1)
    (f g : ℝ → ℝ) (hfg : ∀ x, f x - f (Real.log n - x) = g x) :
    2 * divisorFunctional n f = divisorFunctional n g := by
  have h := divisor_functional_reflection hs f
  rw [hodd, neg_one_mul] at h
  have hsub : divisorFunctional n g =
      divisorFunctional n f - divisorFunctional n (fun x => f (Real.log n-x)) := by
    unfold divisorFunctional
    simp_rw [← hfg, mul_sub, sum_sub_distrib]
  rw [hsub, h]
  ring

/-- Every normalized smooth fold of the linear hinge agrees with the prime
indicator on the odd squarefree integers greater than one. -/
theorem odd_affine_fold_prime {n : ℕ} (hn : 1 < n) (hs : Squarefree n)
    (hodd : muReal n = -1) (f : ℝ → ℝ)
    (hf : ∀ x, f x - f (1-x) = 1-2*x) :
    divisorFunctional n (fun x => f (x / Real.log n)) = primeIndicator n := by
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hfold := odd_divisor_fold hs hodd (fun x => f (x / Real.log n))
    (fun x => 1 - (2 / Real.log n) * x) (fun x => by
      rw [show (Real.log n - x) / Real.log n = 1 - x / Real.log n by field_simp]
      rw [hf]
      ring)
  have haff : divisorFunctional n (fun x => 1 - (2 / Real.log n) * x) =
      (2 / Real.log n) * vonMangoldt n := by
    unfold divisorFunctional
    simp_rw [mul_sub, mul_one, mul_left_comm (muReal _) (2 / Real.log n)]
    rw [sum_sub_distrib, divisor_mu_zero hn, ← mul_sum, divisor_mu_log]
    ring
  rw [haff] at hfold
  rw [← normalized_mangoldt hn hs]
  linear_combination hfold / 2

/-- On the odd squarefree inputs, a folded cubic on three prime factors
has the universal product coefficient in the physical coordinates. -/
theorem three_step_folded_cubic {a b c : ℝ} (hs : a+b+c=1)
    (f : ℝ → ℝ) (hf : ∀ x, f x - f (1-x) = (1-2*x)^3) :
    iterDiff [a,b,c] f 0 = 24*a*b*c := by
  have h₀ := hf 0
  have ha := hf a
  have hb := hf b
  have hc := hf c
  rw [show 1-(0:ℝ) = c+b+a by linarith] at h₀
  rw [show 1-a = c+b by linarith] at ha
  rw [show 1-b = c+a by linarith] at hb
  rw [show 1-c = b+a by linarith] at hc
  simp only [iterDiff, stepDiff, zero_add]
  calc
    _ = (1-2*(0:ℝ))^3 - (1-2*a)^3 - (1-2*b)^3 - (1-2*c)^3 := by
      linear_combination h₀-ha-hb-hc
    _ = _ := by rw [show c=1-a-b by linarith]; ring

/-- If the centered difference in the first two steps is even and
decreases with distance from its center, the fourth difference is nonpositive. -/
theorem four_step_symmetric_decreasing {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (f k : ℝ → ℝ)
    (hk : ∀ x, iterDiff [a,b] f x = k (x - (c+d)/2))
    (he : ∀ x, k (-x) = k x) (hm : ∀ x y, |x| ≤ |y| → k y ≤ k x) :
    iterDiff [a,b,c,d] f 0 ≤ 0 := by
  change iterDiff [c,d] (iterDiff [a,b] f) 0 ≤ 0
  rw [show iterDiff [a,b] f = (fun x => k (x-(c+d)/2)) from funext hk]
  simp only [iterDiff, stepDiff, zero_add]
  have h₁ : 0 - (c+d)/2 = -((c+d)/2) := by ring
  have h₂ : d+c-(c+d)/2 = (c+d)/2 := by ring
  have h₃ : c-(c+d)/2 = -(d-(c+d)/2) := by ring
  have hb : |d-(c+d)/2| ≤ |(c+d)/2| := by
    rw [abs_of_nonneg (show 0 ≤ (c+d)/2 by linarith)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [h₁, h₂, h₃, he, he]
  linarith [hm _ _ hb]

end GoldbachBridge.RoughReflection
