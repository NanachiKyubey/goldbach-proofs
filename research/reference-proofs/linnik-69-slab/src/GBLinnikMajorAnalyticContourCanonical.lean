import GBLinnikMajorAnalyticGammaLaplace
import GBLinnikMajorAnalyticRowsRepeated

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticContourCanonical
open GBLinnikMajorAnalyticGlobalRow

/-- Polynomial control of a genus-one family away from its zeros. No zero
truncation constant or additional asymptotic estimate is needed. -/
theorem canonical_bound {ι : Type*} (F : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ)
    (hF : canonicalLogDeriv F ρ m)
    (hm : Summable fun i => (m i:ℝ)/‖ρ i‖^2)
    (hρ : ∀ i, ρ i ≠ 0) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ s : ℂ, F s ≠ 0 → ∀ d : ℝ, 0<d →
      (∀ i, d≤‖s-ρ i‖) →
      ‖logDeriv F s‖ ≤ A+B*(‖s‖*(1+‖s‖/d)) := by
  obtain ⟨C,hC⟩ := hF
  let B := ∑' i, (m i:ℝ)/‖ρ i‖^2
  refine ⟨‖C‖,B,norm_nonneg _,tsum_nonneg (fun _ => by positivity),?_⟩
  intro s hs d hd hdist
  let V := ‖s‖*(1+‖s‖/d)
  have hV : 0≤V := by unfold V; positivity
  have hterm (i : ι) :
      ‖(m i:ℂ)*term (ρ i) s‖ ≤ V * ((m i:ℝ)/‖ρ i‖^2) := by
    have hp : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρ i)
    have hu : 0 < ‖s-ρ i‖ := hd.trans_le (hdist i)
    have hu' : s-ρ i ≠ 0 := norm_pos_iff.mp hu
    have he : term (ρ i) s = s/((s-ρ i)*ρ i) := by
      unfold term
      field_simp [hu',hρ i]
      ring
    rw [he,norm_mul,norm_div,norm_mul,Complex.norm_natCast]
    have ht : ‖ρ i‖ ≤ ‖s-ρ i‖+‖s‖ := by
      simpa [norm_sub_rev,add_comm] using norm_sub_le s (s-ρ i)
    have hratio : ‖ρ i‖/‖s-ρ i‖ ≤ 1+‖s‖/d := by
      calc
        _ ≤ (‖s-ρ i‖+‖s‖)/‖s-ρ i‖ := div_le_div_of_nonneg_right ht hu.le
        _ = 1+‖s‖/‖s-ρ i‖ := by rw [add_div,div_self hu.ne']
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (norm_nonneg _) hd (hdist i))
    calc
      _ = ‖s‖*(‖ρ i‖/‖s-ρ i‖)*((m i:ℝ)/‖ρ i‖^2) := by
        field_simp [hp.ne',hu.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (norm_nonneg _)) (by positivity)
  have hsn : Summable (fun i => ‖(m i:ℂ)*term (ρ i) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hm.mul_left V)
  rw [(hC s hs).2]
  calc
    _ ≤ ‖C‖ + ‖∑' i, (m i:ℂ)*term (ρ i) s‖ := norm_add_le _ _
    _ ≤ ‖C‖ + ∑' i, ‖(m i:ℂ)*term (ρ i) s‖ :=
      add_le_add le_rfl (norm_tsum_le_tsum_norm hsn)
    _ ≤ ‖C‖ + ∑' i, V*((m i:ℝ)/‖ρ i‖^2) := add_le_add le_rfl
      (hsn.tsum_le_tsum hterm (hm.mul_left V))
    _ = _ := by rw [tsum_mul_left]; unfold B V; ring

end GBLinnikMajorAnalyticContourCanonical
#print axioms GBLinnikMajorAnalyticContourCanonical.canonical_bound
