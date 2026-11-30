import GBLinnikMajorAnalyticCompactRowsCharge
import GBLinnikMajorAnalyticCompactRowsGeometryScales

namespace GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowScale

/-- The manuscript cutoff in additive frequency; the variable high range
uses the exact real twelfth root, not a rounded rational radius. -/
noncomputable def exactDelta (i : Item) (N : ℕ) : ℝ :=
  if i.1 < 96 then (i.2.1.delta:ℝ) else 150*(N:ℝ)^(1/12:ℝ)

theorem exact_delta_bounds (i : Item) (hi : i ∈ certifiedItems)
    {N : ℕ} (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) :
    1<(i.2.2.1.deltaLo:ℝ) ∧ (i.2.2.1.deltaLo:ℝ)≤exactDelta i N ∧
    exactDelta i N≤(i.2.1.delta:ℝ) := by
  have h := geometry_caps i hi
  have hFit : (i.1,i.2.1)∈rows := by
    rw [← fitted_items]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨hGood,hPreset⟩ := all_checked _ hFit
  obtain ⟨hn,_,_,_,hd,_,_,_,_,_⟩ := hGood
  change 10^20 ≤ i.2.1.lo at hn
  obtain ⟨hCert,_,_⟩ := numeric_caps i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLo,_,_,_⟩ := hCert
  have hL : (1:ℝ) < i.2.2.1.deltaLo := by exact_mod_cast hLo
  refine ⟨hL,?_⟩
  by_cases hE : i.1<96
  · rw [exactDelta,if_pos hE]
    rw [h.2.2 hE]
    exact ⟨le_rfl,le_rfl⟩
  · rw [exactDelta,if_neg hE]
    have h96 : 96 ≤ i.1 := Nat.le_of_not_gt hE
    have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hh : (150*(N:ℝ)^(1/12:ℝ))^12=150^12*N := by
      rw [mul_pow, ← Real.rpow_natCast ((N:ℝ)^(1/12:ℝ)),← Real.rpow_mul hp.le]
      norm_num
    have hN' : (i.2.1.lo:ℝ)≤N := by exact_mod_cast hN
    have hHi' : (N:ℝ) ≤ i.2.1.hi := by exact_mod_cast hHi
    have hd' : (0:ℝ) ≤ i.2.1.delta := by exact_mod_cast hd
    have hE0 : 0≤150*(N:ℝ)^(1/12:ℝ) := by positivity
    have hpw (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : a^12≤b^12 → a≤b :=
      (pow_le_pow_iff_left₀ ha hb (by decide : (12:ℕ)≠0)).mp
    constructor
    · apply hpw _ _ (by linarith) hE0
      rw [hh]
      have hc := (Rat.cast_le (K:=ℝ)).mpr (h.2.1 h96)
      push_cast at hc
      exact hc.trans (mul_le_mul_of_nonneg_left hN' (by positivity))
    · apply hpw _ _ hE0 hd'
      rw [hh]
      have hc := (Rat.cast_le (K:=ℝ)).mpr ((hPreset.1 h96).2)
      push_cast at hc
      exact (mul_le_mul_of_nonneg_left hHi' (by positivity)).trans hc

theorem exact_radius_scales (i : Item) (hi : i ∈ certifiedItems)
    {N : ℕ} (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) :
    let L := exactDelta i N/(N:ℝ)
    0≤L ∧ L≤(i.2.1.delta:ℝ)/(N:ℝ) ∧ L≤1/10 ∧
    8*L*(i.2.1.Q:ℝ)^2<1 := by
  intro L
  obtain ⟨hL,hLow,hHigh⟩ := exact_delta_bounds i hi hN hHi
  have ⟨hn,_,hq,_,_⟩ := item_good i hi
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlo : (i.2.1.lo:ℝ)≤N := by exact_mod_cast hN
  have hQ : (1:ℝ) ≤ i.2.1.Q := by exact_mod_cast hq
  have hQ2 : (1:ℝ)≤(i.2.1.Q:ℝ)^2 := by
    exact (show (1:ℝ)≤1^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 2)
  have hD : 0≤exactDelta i N := by linarith
  have hM := (Rat.cast_lt (K:=ℝ)).mpr (geometry_caps i hi).1
  push_cast at hM
  have hB : 16*exactDelta i N*(i.2.1.Q:ℝ)^2<(N:ℝ) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHigh (by norm_num))
      (sq_nonneg _)).trans_lt hM).trans_le hlo
  have hA : 16*exactDelta i N≤16*exactDelta i N*(i.2.1.Q:ℝ)^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ2 (by positivity : 0≤16*exactDelta i N)
  have hC : 16*exactDelta i N<(N:ℝ) := hA.trans_lt hB
  refine ⟨div_nonneg hD hn'.le,div_le_div_of_nonneg_right hHigh hn'.le,?_,?_⟩
  · unfold L
    apply (div_le_iff₀ hn').2
    linarith only [hC,hD]
  · unfold L
    rw [show 8*(exactDelta i N/(N:ℝ))*(i.2.1.Q:ℝ)^2 =
      (8*exactDelta i N*(i.2.1.Q:ℝ)^2)/(N:ℝ) by ring]
    apply (div_lt_one hn').2
    nlinarith only [hB,mul_nonneg hD (sq_nonneg (i.2.1.Q:ℝ))]
end GBLinnikMajorAnalyticCompactRowsCharge
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.exact_delta_bounds
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.exact_radius_scales
