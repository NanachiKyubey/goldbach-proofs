import GBLinnikMajorAnalyticCompactGeometryFull

open MeasureTheory Set
noncomputable section
namespace GBLinnikMajorAbsolute
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactWeightedTail GBLinnikMajorAnalyticCompletedZeros
open LinnikMajorIndex GBLinnikMajorAnalyticCompactTwins
open scoped ComplexConjugate BigOperators

def multiplier (z : ℂ) : ℂ := conj z/(‖z‖:ℂ)

theorem multiplier_norm (z : ℂ) : ‖multiplier z‖≤1 := by
  by_cases hz : z=0
  · simp [multiplier,hz]
  · unfold multiplier
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem multiplier_mul (z : ℂ) : multiplier z*z = (‖z‖:ℂ) := by
  by_cases hz : z=0
  · simp [multiplier,hz]
  · unfold multiplier
    rw [div_mul_eq_mul_div,mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    push_cast
    field_simp

theorem recover (X : ℝ → ℂ) (B : Set ℝ) :
    ‖∫ t in B, multiplier (X t)*X t‖ = ∫ t in B, ‖X t‖ := by
  simp_rw [multiplier_mul]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg]
  exact integral_nonneg fun _ => norm_nonneg _

theorem major_absolute (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo ≤ N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing) :
    let L := exactDelta i N/(N:ℝ)
    let q := exactQ i N
    let B := major q L
    let M := model N q L
    let T := 2*(∑ j : Fin ((q+1)/2), tailModel (N:=N) (exactDelta i N) (reduced (2*j.val+1)))
    (∫ β in B, ‖(oddPrime N β)^2-(M β)^2‖)/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.1:ℝ) := by
  intro L q B M T
  let X := fun β => (oddPrime N β)^2-(M β)^2
  have he := actual_major_with_tail i hi hN hHi hGRH
    (fun β => multiplier (X β)) (fun β => multiplier_norm (X β))
  change ‖∫ β in B, multiplier (X β)*X β‖/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.1:ℝ) at he
  rw [recover] at he
  exact he

theorem core_absolute (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo ≤ N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing) :
    let L := exactDelta i N/(N:ℝ)
    let B := major 1 L
    let M := model N 1 L
    let T := 2*tailModel (N:=N) (exactDelta i N) (reduced 1)
    (∫ β in B, ‖(oddPrime N β)^2-(M β)^2‖)/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.2:ℝ) := by
  intro L B M T
  let X := fun β => (oddPrime N β)^2-(M β)^2
  have he := actual_one_with_tail i hi hN hHi hGRH
    (fun β => multiplier (X β)) (fun β => multiplier_norm (X β))
  change ‖∫ β in B, multiplier (X β)*X β‖/((3/4:ℝ)*N) +
      T/((3/4:ℝ)*N) ≤ (i.2.2.2.2:ℝ) at he
  rw [recover] at he
  exact he

#print axioms major_absolute
#print axioms core_absolute
end GBLinnikMajorAbsolute
