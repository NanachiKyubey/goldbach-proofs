import GBLinnikSigned

namespace GBLinnikWeightedAssembly
open GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikSigned GBLinnikNormalize

theorem correction_budget {N d : ℕ} (hN : baseN < N) (hs : slab N ≤ 139) (hd : d ≤ 10) :
    |weighted N d ArithmeticFunction.vonMangoldt - W N d| ≤ (N : ℝ)/1000000 := by
  have hn : (10:ℕ)^22 ≤ N := (by decide : (10:ℕ)^22 ≤ baseN).trans hN.le
  have hnR : (10:ℝ)^22 ≤ (N:ℝ) := by exact_mod_cast hn
  have hsr : (10:ℝ)^11 ≤ Real.sqrt N := by
    have hh : ((10:ℝ)^11)^2 ≤ (N:ℝ) := by norm_num at hnR ⊢; exact hnR
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (10:ℝ)^11)] using Real.sqrt_le_sqrt hh
  have hsl : (((slab N-2 : ℕ) : ℝ)) ≤ 137 := by exact_mod_cast (show slab N-2 ≤ 137 by omega)
  have hlog : Real.log N ≤ 137 := (log_le_effective hN rfl).trans hsl
  have hprod : 232*Real.log N*Real.sqrt N ≤ (232*137:ℝ)*Real.sqrt N := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith
  have hprod2 : (232*137:ℝ)*Real.sqrt N ≤ ((10:ℝ)^11/1000000)*Real.sqrt N :=
    mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hprod3 : ((10:ℝ)^11/1000000)*Real.sqrt N ≤ (N:ℝ)/1000000 := by
    have hk := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg (N:ℝ))
    rw [← pow_two,Real.sq_sqrt (by positivity : (0:ℝ) ≤ N)] at hk
    linarith
  exact (weighted_diff hN hs hd).trans (hprod.trans (hprod2.trans hprod3))

theorem frozen_from_explicit_circle
    (h : printedGRH → ∀ N : ℕ, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → ∃ d, 7 ≤ d ∧ d ≤ 10 ∧
      (N : ℝ)/9000 < weighted N d ArithmeticFunction.vonMangoldt) :
    frozen := by
  apply frozen_from_lower
  intro hG N hN he hsl
  obtain ⟨d,hd,hD,hW⟩ := h hG N hN he hsl
  have hB := correction_budget hN (Finset.mem_Icc.mp hsl).2 hD
  have hb := (abs_le.mp hB).2
  have hn : (0:ℝ) ≤ N := by positivity
  exact ⟨d,hd,hD,by linarith only [hW,hb,hn]⟩

end GBLinnikWeightedAssembly
#print axioms GBLinnikWeightedAssembly.frozen_from_explicit_circle
