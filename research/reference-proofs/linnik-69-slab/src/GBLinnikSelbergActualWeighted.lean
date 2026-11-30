import GBLinnikSelbergAssemblyRatio
import GBLinnikSelbergAPFrozen

open Finset
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikSelbergActualWeighted
open GBLinnikSelbergWeighted GBLinnikSelbergAPExplicit
open GBLinnikSelbergAPCutoffCaps GBLinnikSelbergFiniteMellin
open GBLinnikSelbergMainMass GBLinnikMajorAnalyticCompletedZeros

theorem row_z_range {r : Row} (hr : r∈rows) : 2≤r.z ∧ r.z≤220000 := by
  have h : ∀ r∈rows, 2≤r.z ∧ r.z≤220000 := by decide +kernel
  exact h r hr

theorem row_cap_pos {r : Row} (hr : r∈rows) : 0<(r.cap:ℝ) := by
  have h : ∀ r∈rows, (0:ℚ)<r.cap := by decide +kernel
  exact_mod_cast h r hr

/-- Optimized Selberg L¹ real inequality using only the directed finite vector as
an analytic-library-external input. GRH supplies the actual AP remainder. -/
theorem weighted_pairs_at_cutoff {r : Row} (hr : r∈rows)
    {N h scale : ℕ} (hGRH : rightNonvanishing)
    (hN : 10^22≤N) (hh₀ : 0<h) (hh : h≤N) (hhmax : h≤2^144)
    (hδ : shift N h≤101/800) (hscale : 0<scale) (hrow : RatioRows scale r.z)
    {C : ℝ} (hC : 0<C) :
    (∑ n ∈ support N h, Λ n * weightNat N h n * Λ (n+h)) /
        (C * shiftEuler r.z h * mainMass N h) ≤
      (Real.log N / (C*Gexact r.z)) *
        (1+((851/1000:ℝ)*((phiStarSet r.z).card:ℝ)^2*((r.cap:ℝ)*Real.sqrt N) +
          (r.z:ℝ)*Real.log N*Gexact r.z)/mainMass N h) := by
  have hNpos : 0<N := by omega
  have hNreal : (0:ℝ)<N := by exact_mod_cast hNpos
  have hd0 : 0≤shift N h := by unfold shift; positivity
  have hE : 0<mainMass N h := by
    unfold mainMass
    rw [← mellin_one_re]
    exact effective_mellin_main_pos hd0 hδ hNreal
  have hW₀ (n : ℕ) : 0≤weightNat N h n := by unfold weightNat; exact taper_nonneg _ _
  have hW₁ (n : ℕ) : weightNat N h n≤1 := by unfold weightNat; exact taper_le_one _ _
  have hI : ∀ n∈support N h, n+h≤N := by
    intro n hn
    unfold support at hn
    have hn' := (mem_Ico.mp hn).2
    omega
  obtain ⟨hz, hz'⟩ := row_z_range hr
  have hR : 0≤(r.cap:ℝ)*Real.sqrt N := mul_nonneg (row_cap_pos hr).le (Real.sqrt_nonneg _)
  apply weighted_shifted_ratio (support N h) (weightNat N h) scale hz hh₀ hhmax hNpos hI hW₀ hW₁
    hscale hrow hE hR hC
  intro d hd hc hdz
  have hprod : cutoffProduct r.z≠0 := by
    unfold cutoffProduct
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => ((mem_filter.mp hp).2.1).ne_zero)
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero hprod hd⟩
  have hd' : d≤r.z^2 := by
    rw [pow_two]
    exact hdz.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  have hdN : d≤N := by
    apply hd'.trans
    calc
      r.z^2≤220000^2 := Nat.pow_le_pow_left hz' _
      _≤10^22 := by decide
      _≤N := hN
  exact GBLinnikSelbergAPFrozen.shifted_AP_at_cutoff hr hc.symm hGRH hN hdN hd' hh hδ

end GBLinnikSelbergActualWeighted
#print axioms GBLinnikSelbergActualWeighted.weighted_pairs_at_cutoff
