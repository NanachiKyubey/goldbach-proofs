import GBLinnikOddRamanujanFactor
import GBLinnikTwinPrefixNumeralBlock0000
import GBLinnikTwinPrefixNumeralBlock0100
import GBLinnikTwinPrefixNumeralBlock0200

open Finset Filter Topology
namespace GBLinnikMajorAnalyticCompactGeometryPull
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def upperLocal (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)^2
private def upperPrefix (X : ℕ) : ℝ := ∏ p∈oddPrimeSet X, upperLocal p

private theorem upperLocal_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ upperLocal p := by
  have hR : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hw : 0 < ((p:ℝ)-1)^2 := by positivity
  have hm : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  unfold upperLocal
  exact sub_nonneg.mpr ((div_le_one hw).mpr hm)

private theorem upperPrefix_div (X : ℕ) :
    upperPrefix X =
      (GBLinnikTwinPrefixNumeral.numer X:ℝ) / (GBLinnikTwinPrefixNumeral.denom X:ℝ) := by
  unfold upperPrefix GBLinnikTwinPrefixNumeral.numer GBLinnikTwinPrefixNumeral.denom
  rw [Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hpr := (mem_filter.mp hp).2.1
  have hp1 : 1 ≤ p-1 := by have := hpr.two_le; omega
  have hsq : 1 ≤ (p-1)^2 := by simpa using Nat.pow_le_pow_left hp1 2
  have hR0 : (0:ℝ) < (p:ℝ)-1 := by
    have hR : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
    linarith
  unfold upperLocal
  rw [Nat.cast_sub hsq,Nat.cast_pow,Nat.cast_sub hpr.one_le,Nat.cast_one]
  push_cast
  field_simp [hR0.ne']

private theorem positive_prefix_denom (X : ℕ) : 0 < (GBLinnikTwinPrefixNumeral.denom X:ℝ) := by
  unfold GBLinnikTwinPrefixNumeral.denom
  rw [Nat.cast_prod]
  apply prod_pos
  intro p hp
  have hpr : p.Prime := (mem_filter.mp hp).2.1
  have hR : 0 < p-1 := by have := hpr.two_le; omega
  exact_mod_cast (Nat.pow_pos (n:=2) hR)

private theorem small_prefix : upperPrefix 300 ≤ (1321:ℝ)/2000 := by
  have hc : 2000 * GBLinnikTwinPrefixNumeral.numer 300 ≤
      1321 * GBLinnikTwinPrefixNumeral.denom 300 := by
    open GBLinnikTwinPrefixNumeral in
    rw [←numer_zero,←denom_zero,←segNumer_join (b:=200) (by decide) (by decide),
      ←segDenom_join (b:=200) (by decide) (by decide),
      ←segNumer_join (b:=100) (by decide) (by decide),
      ←segDenom_join (b:=100) (by decide) (by decide),
      blockN0,blockN100,blockN200,blockD0,blockD100,blockD200]
    decide +kernel
  rw [upperPrefix_div]
  apply (div_le_div_iff₀ (positive_prefix_denom 300) (by norm_num : (0:ℝ)<2000)).2
  rw [mul_comm _ (2000:ℝ)]
  exact_mod_cast hc

/-- A finite prefix is an upper bound because each remaining factor is in [0,1]. -/
theorem twinPrimeConstant_upper : twinPrimeConstant ≤ (1321:ℝ)/2000 := by
  have hlim : Tendsto upperPrefix atTop (𝓝 twinPrimeConstant) := twinPrime_euler_tendsto
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (300:ℕ)] with X hX
  refine le_trans ?_ small_prefix
  have hsub : oddPrimeSet 300 ⊆ oddPrimeSet X := by
    intro p hp
    simp only [oddPrimeSet,mem_filter,mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans hX⟩,hp.2⟩
  have hp0 : 0 ≤ upperPrefix 300 := prod_nonneg (fun p hp => upperLocal_nonneg (mem_filter.mp hp).2.1)
  have ht : ∏ p∈oddPrimeSet X \ oddPrimeSet 300, upperLocal p ≤ 1 := by
    exact prod_le_one₀ (fun _ hp => upperLocal_nonneg (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1) (fun p _ => by unfold upperLocal; exact sub_le_self _ (by positivity))
  unfold upperPrefix at hp0 ⊢
  rw [←prod_sdiff (f:=upperLocal) hsub]
  exact (mul_le_mul_of_nonneg_right ht hp0).trans_eq (one_mul _)

#print axioms twinPrimeConstant_upper
end
end GBLinnikMajorAnalyticCompactGeometryPull
