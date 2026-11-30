import GBLinnikOuterActual
import GBLinnikWeightedCorrelation

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikWeightedEnergyCharges
open GBLinnikOuterActual GBLinnikOddCirclePeriod GBLinnikSlabs
open GBLinnikWeightedCorrelation GBLinnikCircle
open GBLinnikMajorAnalyticCompactOddFrozen GBLinnikMajorAnalyticCompactPrimePower

def rowSum (N K : ℕ) (A : ℕ → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K,
    (GBLinnikWeights.weight K i*GBLinnikWeights.weight K j) *
      A (max (freq i) (freq j) - min (freq i) (freq j))

theorem rowSum_mono (N K : ℕ) {A B : ℕ → ℝ}
    (h : ∀ i j : Fin K, A (max (freq i) (freq j) - min (freq i) (freq j)) ≤
      B (max (freq i) (freq j) - min (freq i) (freq j))) :
    rowSum N K A ≤ rowSum N K B := by
  unfold rowSum
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j)
      (mul_nonneg (GBLinnikWeights.weight_nonneg K i) (GBLinnikWeights.weight_nonneg K j))

theorem actual_energy_eq (N : ℕ) (L : ℝ) :
    E N (Ioc (-L) (1-L)) = rowSum N (slab N) (corr N) := by
  let F := fun t : ℝ => ‖oddPrime N t‖^2*‖shiftSpectrum (slab N) t‖^2
  have hPrime : Function.Periodic (oddPrime N) 1 := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog by exact funext (oddPrime_spectrum N)]
    exact general_spectrum_period _ _ _
  have hShift : Function.Periodic (shiftSpectrum (slab N)) 1 := general_spectrum_period _ _ _
  have hF : Function.Periodic F 1 := by
    intro t
    change ‖oddPrime N (t+1)‖^2*‖shiftSpectrum (slab N) (t+1)‖^2 =
      ‖oddPrime N t‖^2*‖shiftSpectrum (slab N) t‖^2
    rw [hPrime,hShift]
  have hL : -L ≤ 1-L := by linarith
  calc
    _ = ∫ t in Ioc (-L) (1-L), F t := by unfold E G F; simp_rw [mul_comm]
    _ = ∫ t in -L..1-L, F t := (intervalIntegral.integral_of_le hL).symm
    _ = ∫ t in (0:ℝ)..1, F t := by
      rw [show (1-L:ℝ)=(-L)+1 by ring]
      simpa only [zero_add] using hF.intervalIntegral_add_eq (-L) 0
    _ = _ := exact_weighted_corr N (slab N)

theorem freq_eq_iff {K : ℕ} (i j : Fin K) : freq i = freq j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    unfold freq at h
    have hm : StrictMono (fun x : ℕ => (2:ℕ)^x) := pow_right_strictMono₀ (by decide)
    have he := hm.injective h
    omega
  · intro h
    rw [h]

theorem sep_ne_zero {K : ℕ} {i j : Fin K} (h : i≠j) :
    max (freq i) (freq j) - min (freq i) (freq j) ≠ 0 := by
  have hn := (freq_eq_iff i j).not.mpr h
  omega

theorem diagonal_upper {N : ℕ} {D X : ℝ} (hD : corr N 0 ≤ D) (hN : 0<(N:ℝ))
    (L radius : ℝ) (Q : ℕ) {C F : ℕ→ℝ}
    (hC : ∀ i j : Fin (slab N), i ≠ j →
      corr N (max (freq i) (freq j)-min (freq i) (freq j)) ≤
        C (max (freq i) (freq j)-min (freq i) (freq j)))
    (hF₀ : F 0 = D)
    (hF : ∀ h : ℕ, h ≠ 0 → F h = C h)
    (hX : rowSum N (slab N) F - X ≤ (3/4:ℝ)*N*radius)
    {B : Set ℝ} (hM : X ≤ Menergy N Q L B) :
    (E N (Ioc (-L) (1-L)) - Menergy N Q L B)/((3/4:ℝ)*N) ≤ radius := by
  have hb := rowSum_mono N (slab N) (A:=corr N) (B:=F) (by
    intro i j
    by_cases h : i=j
    · subst j
      simpa [hF₀] using hD
    · rw [hF _ (sep_ne_zero h)]
      exact hC _ _ h)
  rw [actual_energy_eq]
  exact (div_le_iff₀ (by positivity)).2 (by linarith only [hb,hX,hM])

#print axioms diagonal_upper
end GBLinnikWeightedEnergyCharges
