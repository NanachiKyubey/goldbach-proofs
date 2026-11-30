import GBLinnikOddRamanujanEuler

open Finset Filter Topology
namespace GBLinnikMajorAnalyticCompactGeometryPull

noncomputable section

def fullShiftEuler (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter Odd, (1+1/((p:ℝ)-2))

def twinPrimeConstant : ℝ := oddRamSeries 1

private theorem local_one {p : ℕ} (hp : p.Prime) :
    1 + primeRamCoeff 1 p = 1 - 1/((p:ℝ)-1)^2 := by
  have hnd : ¬p∣1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  simp [primeRamCoeff,hnd,sub_eq_add_neg]

/-- This identifies the normalization with the usual twin prime Euler
product, as the limit of its ordinary finite prime cutoffs. -/
theorem twinPrime_euler_tendsto :
    Tendsto (fun X : ℕ => ∏ p ∈ oddPrimeSet X, (1-1/((p:ℝ)-1)^2)) atTop (𝓝 twinPrimeConstant) := by
  apply (oddRam_euler_tendsto (h:=1) (by decide)).congr'
  filter_upwards with X
  apply prod_congr rfl
  intro p hp
  have hpp : p.Prime := by
    unfold oddPrimeSet at hp
    exact (mem_filter.mp hp).2.1
  exact local_one hpp

private theorem local_factor {p h : ℕ} (hp : p.Prime) (ho : Odd p) :
    (1+primeRamCoeff h p) = (1+primeRamCoeff 1 p) *
      (if p∣h then (1+1/((p:ℝ)-2)) else 1) := by
  by_cases hd : p ∣ h
  · have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (by decide : Even (2:ℕ))
    have hp3n : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hp3 : (2:ℝ)<p := by exact_mod_cast hp3n
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    rw [ite_eq_left hd, local_one hp]
    simp only [primeRamCoeff,ite_eq_left hd]
    field_simp
    ring
  · have hnd : ¬p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
    simp [primeRamCoeff, hd, hnd]

theorem finite_shift_factor {h X : ℕ} (hh : 0<h) (hX : h ≤ X) :
    (∏ p ∈ oddPrimeSet X, (1+primeRamCoeff h p)) =
      (∏ p ∈ oddPrimeSet X, (1+primeRamCoeff 1 p)) * fullShiftEuler h := by
  classical
  have heq : (oddPrimeSet X).filter (fun p => p∣h) = h.primeFactors.filter Odd := by
    ext p
    unfold oddPrimeSet
    simp only [mem_filter,mem_Icc,Nat.mem_primeFactors_of_ne_zero hh.ne']
    constructor
    · rintro ⟨⟨hpx,hpr,ho⟩,hd⟩
      exact ⟨⟨hpr,hd⟩,ho⟩
    · rintro ⟨⟨hpr,hd⟩,ho⟩
      exact ⟨⟨⟨hpr.one_le,(Nat.le_of_dvd hh hd).trans hX⟩,hpr,ho⟩,hd⟩
  unfold fullShiftEuler
  rw [← heq, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' := (mem_filter.mp hp).2
  simpa only [ite_eq_right, ite_eq_left] using local_factor (h:=h) hp'.1 hp'.2

/-- The infinite signed sum factors exactly into C₂ and the full shift
correction. Only positivity of the shift is required. -/
theorem oddRamSeries_shift_factor {h : ℕ} (hh : 0<h) :
    oddRamSeries h = twinPrimeConstant * fullShiftEuler h := by
  have hbase := (oddRam_euler_tendsto (h:=1) (by decide)).mul_const (fullShiftEuler h)
  have hmove : Tendsto (fun X : ℕ => ∏ p ∈ oddPrimeSet X, (1+primeRamCoeff h p))
      atTop (𝓝 (twinPrimeConstant*fullShiftEuler h)) := by
    apply hbase.congr'
    filter_upwards [eventually_ge_atTop h] with X hX
    exact (finite_shift_factor hh hX).symm
  exact tendsto_nhds_unique (oddRam_euler_tendsto hh) hmove

/-- Every finite twin-prime factor is nonnegative, hence so is its limit. -/
theorem twinPrimeConstant_nonneg : 0 ≤ twinPrimeConstant := by
  apply ge_of_tendsto twinPrime_euler_tendsto
  filter_upwards with X
  apply prod_nonneg
  intro p hp
  have hp' : p.Prime := (mem_filter.mp hp).2.1
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hq : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hpw : 0 < ((p:ℝ)-1)^2 := by linarith
  exact sub_nonneg.mpr (by rw [div_le_one hpw]; exact hq)

end
end GBLinnikMajorAnalyticCompactGeometryPull

#print axioms GBLinnikMajorAnalyticCompactGeometryPull.oddRamSeries_shift_factor
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.twinPrimeConstant_nonneg
