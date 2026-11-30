import GBLinnikOddRamanujanFactor
import Mathlib.Analysis.PSeries
import GBLinnikTwinPrefixNumeral900

open Finset Filter Topology
namespace GBLinnikMajorAnalyticCompactGeometryPull
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def twinLocal (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)^2

def twinPrefix (X : ℕ) : ℝ := ∏ p ∈ oddPrimeSet X, twinLocal p

private theorem twinLocal_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ twinLocal p := by
  have hR : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hw : 0 < ((p:ℝ)-1)^2 := by positivity
  have hm : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  unfold twinLocal
  exact sub_nonneg.mpr ((div_le_one hw).mpr hm)

private theorem prod_one_sub_sum {S : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ p∈S, 0≤f p ∧ f p≤1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have hp0 := h p (mem_insert_self _ _)
    have hrest (i : ℕ) (hi : i∈T) := h i (mem_insert_of_mem hi)
    have hm : 0 ≤ ∑ i∈T, f i := sum_nonneg fun i hi => (hrest i hi).1
    calc
      _ ≤ (1-f p)*(1 - ∑ i ∈ T, f i) := by nlinarith [mul_nonneg hp0.1 hm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hp0.2)

private theorem prime_set_mem {p X : ℕ} :
    p ∈ oddPrimeSet X ↔ p ≤ X ∧ p.Prime ∧ Odd p := by
  simp only [oddPrimeSet,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨_,hx⟩,hp,ho⟩; exact ⟨hx,hp,ho⟩
  · rintro ⟨hx,hp,ho⟩; exact ⟨⟨hp.one_le,hx⟩,hp,ho⟩

private theorem tail_sq_bound {X : ℕ} (hX : 900 ≤ X) :
    (∑ p ∈ oddPrimeSet X \ oddPrimeSet 900, 1/((p:ℝ)-1)^2) ≤ 1/(1796:ℝ) := by
  let D := oddPrimeSet X \ oddPrimeSet 900
  let im := D.image (fun p => (p-1)/2)
  have hD (p : ℕ) (hp : p∈D) : 900<p ∧ p≤X ∧ Odd p := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hpX,hpr,ho⟩ := prime_set_mem.mp ha
    exact ⟨lt_of_not_ge fun h => hb (prime_set_mem.mpr ⟨h,hpr,ho⟩),hpX,ho⟩
  have hod (p : ℕ) (hp : p∈D) : p = 2*((p-1)/2)+1 := by
    obtain ⟨k,hk⟩ := (hD p hp).2.2
    omega
  have hsub : im ⊆ Ioc 449 X := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hr,_⟩ := hD p hp
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => (p-1)/2) (↑D : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hod a ha
    have hb' := hod b hb
    change (a-1)/2=(b-1)/2 at hab
    omega
  calc
    _ = (1/4:ℝ) * ∑ n ∈ im, ((n:ℝ)^2)⁻¹ := by
      unfold im
      rw [sum_image hinj,mul_sum]
      apply sum_congr rfl
      intro p hp
      have hn := congrArg (fun k : ℕ => (k:ℝ)) (hod p hp)
      push_cast at hn
      have he : (p:ℝ)-1 = 2 * (((p-1)/2:ℕ):ℝ) := by linarith
      have hp0 : (0:ℝ) < (((p-1)/2:ℕ):ℝ) := by
        exact_mod_cast (show 0<(p-1)/2 by have := (hD p hp).1; omega)
      rw [he]
      field_simp; ring
    _ ≤ (1/4:ℝ) * ∑ n∈Ioc 449 X, ((n:ℝ)^2)⁻¹ :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
    _ ≤ (1/4:ℝ) * ((449:ℝ)⁻¹ - (X:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by decide) (by omega)) (by norm_num)
    _ ≤ _ := by nlinarith [inv_nonneg.mpr (show 0≤(X:ℝ) by positivity)]

theorem twinPrefix_lower {X : ℕ} (hX : 900 ≤ X) :
    twinPrefix 900 * (1795/1796) ≤ twinPrefix X := by
  have hsub : oddPrimeSet 900 ⊆ oddPrimeSet X := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := prime_set_mem.mp hp
    exact prime_set_mem.mpr ⟨ha.trans hX,hb,hc⟩
  have hp0 : 0 ≤ twinPrefix 900 := prod_nonneg (fun _ hp => twinLocal_nonneg (prime_set_mem.mp hp).2.1)
  have he : 1795/1796 ≤ ∏ p ∈ oddPrimeSet X \ oddPrimeSet 900, twinLocal p := by
    refine (?_ : (1795:ℝ)/1796 ≤ 1 - ∑ p ∈ oddPrimeSet X \ oddPrimeSet 900, 1/((p:ℝ)-1)^2).trans ?_
    · have ht := tail_sq_bound hX
      linarith
    · apply prod_one_sub_sum
      intro p hp
      have hpp := (prime_set_mem.mp (mem_sdiff.mp hp).1).2.1
      exact ⟨by positivity,sub_nonneg.mp (twinLocal_nonneg hpp)⟩
  unfold twinPrefix
  rw [← prod_sdiff (f := twinLocal) hsub]
  exact (mul_le_mul_of_nonneg_left he hp0).trans_eq (mul_comm _ _)

private theorem twinPrefix_div (X : ℕ) :
    twinPrefix X =
      (GBLinnikTwinPrefixNumeral.numer X:ℝ) / (GBLinnikTwinPrefixNumeral.denom X:ℝ) := by
  unfold twinPrefix GBLinnikTwinPrefixNumeral.numer GBLinnikTwinPrefixNumeral.denom
  rw [Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hpr := (prime_set_mem.mp hp).2.1
  have hp1 : 1 ≤ p-1 := by have := hpr.two_le; omega
  have hsq : 1 ≤ (p-1)^2 := by simpa using Nat.pow_le_pow_left hp1 2
  have hR0 : (0:ℝ) < (p:ℝ)-1 := by
    have hR : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
    linarith
  unfold twinLocal
  rw [Nat.cast_sub hsq,Nat.cast_pow,Nat.cast_sub hpr.one_le,Nat.cast_one]
  field_simp [hR0.ne']

private theorem positive_prefix_denom (X : ℕ) : 0 < (GBLinnikTwinPrefixNumeral.denom X:ℝ) := by
  unfold GBLinnikTwinPrefixNumeral.denom
  rw [Nat.cast_prod]
  apply prod_pos
  intro p hp
  have hpr : p.Prime := (mem_filter.mp hp).2.1
  have hR : 0 < p-1 := by have := hpr.two_le; omega
  exact_mod_cast (show 0 < (p-1)^2 from Nat.pow_pos hR)

private theorem exact_trimmed_prefix :
    (1.31973980:ℝ) ≤ 2 * twinPrefix 900 * (1795/1796) := by
  let A : ℝ := GBLinnikTwinPrefixNumeral.numer 900
  let D : ℝ := GBLinnikTwinPrefixNumeral.denom 900
  have hD : 0 < D := positive_prefix_denom 900
  have h : (131973980:ℝ)*(1796*D) ≤ (2*1795*A)*100000000 := by
    dsimp only [A,D]
    exact_mod_cast GBLinnikTwinPrefixNumeral.trimmed_prefix_cross900
  have hh := (div_le_div_iff₀ (by norm_num : (0:ℝ)<100000000)
      (by positivity : (0:ℝ)<1796*D)).mpr h
  have he : (2*1795*A)/(1796*D) = 2*twinPrefix 900*(1795/1796) := by
    rw [twinPrefix_div]
    change (2*1795*A)/(1796*D) = 2*(A/D)*(1795/1796)
    field_simp
  rw [he] at hh
  convert hh using 1 <;> norm_num

/-- Exact directed lower bound used by the Selberg cell computation. -/
theorem two_twinPrimeConstant_lower :
    (1.31973980:ℝ) ≤ 2*twinPrimeConstant := by
  have hlim : Tendsto (fun X => twinPrefix X) atTop (𝓝 twinPrimeConstant) :=
    twinPrime_euler_tendsto
  have hb : twinPrefix 900 * (1795/1796) ≤ twinPrimeConstant := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (900:ℕ)] with X hX
    exact twinPrefix_lower hX
  nlinarith only [exact_trimmed_prefix,hb]


end
end GBLinnikMajorAnalyticCompactGeometryPull

#print axioms GBLinnikMajorAnalyticCompactGeometryPull.two_twinPrimeConstant_lower

