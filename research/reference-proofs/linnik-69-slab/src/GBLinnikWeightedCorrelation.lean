import GBLinnikWeightedEnergyIdentity

open Finset Real
open scoped BigOperators
noncomputable section
namespace GBLinnikWeightedCorrelation
open GBLinnikWeightedEnergyIdentity GBLinnikWeights GBLinnikCircle
open GBLinnikMajorAnalyticCompactOddFrozen GBLinnikMajorAnalyticCompactPrimePower

def coeff (N n : ℕ) : ℝ := oddPrimeLog n * Real.sin (π*(n:ℝ)/N)^2
def support (N : ℕ) : Finset ℕ := Ico 1 (N+1)
def freq {L : ℕ} (i : Fin L) : ℕ := 2^(i.val+1)

def corr (N h : ℕ) : ℝ :=
  ∑ m ∈ support N, if m+h ∈ support N then coeff N (m+h)*coeff N m else 0

theorem marginal (s : Finset ℕ) (a : ℕ→ℝ) {u v : ℕ} (h : u≤v) :
    (∑ n ∈ s, ∑ m ∈ s, if n+u=m+v then a n*a m else 0) =
      ∑ m ∈ s, if m+(v-u) ∈ s then a (m+(v-u))*a m else 0 := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m hm
  have he (n : ℕ) : n+u=m+v ↔ n=m+(v-u) := by omega
  simp_rw [he]
  exact Finset.sum_ite_eq' s (m+(v-u)) (fun n => a n*a m)

theorem correlation_eq_abs (N u v : ℕ) :
    (∑ n ∈ support N, ∑ m ∈ support N, if n+u=m+v then coeff N n*coeff N m else 0) =
      corr N (max u v-min u v) := by
  by_cases h : u≤v
  · rw [max_eq_right h,min_eq_left h,corr]
    exact marginal (support N) (coeff N) h
  · have h' := le_of_not_ge h
    rw [max_eq_left h',min_eq_right h',corr,Finset.sum_comm]
    have hh := marginal (support N) (coeff N) h'
    simpa only [eq_comm,mul_comm] using hh

theorem exact_weighted_corr (N L : ℕ) :
    (∫ t in (0:ℝ)..1, ‖oddPrime N t‖^2*‖shiftSpectrum L t‖^2) =
      ∑ i : Fin L, ∑ j : Fin L,
        (GBLinnikWeights.weight L i*GBLinnikWeights.weight L j) *
        corr N (max (freq i) (freq j) - min (freq i) (freq j)) := by
  rw [weighted_energy,sum_filter]
  unfold pairSet
  rw [sum_product]
  simp_rw [sum_product]
  change (∑ n ∈ support N, ∑ i : Fin L, ∑ m ∈ support N, ∑ j : Fin L,
    if pairFreq (n,i)=pairFreq (m,j) then pairCoef N L (n,i)*pairCoef N L (m,j) else 0) = _
  have he (n m : ℕ) (i j : Fin L) :
      pairFreq (n,i)=pairFreq (m,j) ↔ n+freq i=m+freq j := by
    unfold pairFreq freq
    exact_mod_cast Iff.rfl
  simp_rw [he]
  have hp (n m : ℕ) (i j : Fin L) :
      pairCoef N L (n,i)*pairCoef N L (m,j) =
      (GBLinnikWeights.weight L i*GBLinnikWeights.weight L j) *
      (coeff N n * coeff N m) := by
    unfold pairCoef coeff
    ring
  have hh (n m : ℕ) (i j : Fin L) :
      (if n+freq i=m+freq j then pairCoef N L (n,i)*pairCoef N L (m,j) else 0) =
       (GBLinnikWeights.weight L i*GBLinnikWeights.weight L j) *
         (if n+freq i=m+freq j then coeff N n*coeff N m else 0) := by
    by_cases he : n+freq i=m+freq j
    · simp [he,hp]
    · simp [he]
  simp_rw [hh]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  have swap (n : ℕ) :
       (∑ m ∈ support N, ∑ j : Fin L,
        (GBLinnikWeights.weight L i*GBLinnikWeights.weight L j) *
        (if n+freq i=m+freq j then coeff N n*coeff N m else 0)) =
       ∑ j : Fin L, ∑ m ∈ support N,
        (GBLinnikWeights.weight L i*GBLinnikWeights.weight L j) *
        (if n+freq i=m+freq j then coeff N n*coeff N m else 0) :=
    Finset.sum_comm
  simp_rw [swap,← Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,correlation_eq_abs]

#print axioms exact_weighted_corr
end GBLinnikWeightedCorrelation
