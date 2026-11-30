import GBLinnikSelbergCellScalar
import GBLinnikSelbergOddCorrelation

open Finset
noncomputable section
namespace GBLinnikSelbergCellActual
open GBLinnikSelbergCellData GBLinnikSelbergCellScalar
open GBLinnikSelbergAPCutoffCaps GBLinnikSelbergAPExplicit GBLinnikSelbergFiniteMellin
open GBLinnikSelbergWeighted GBLinnikMajorAnalyticCompletedZeros

theorem cap_gt_one {r : Cell} (hr : r∈cells) : 1<(r.cap:ℝ) := by
  have h : ∀ r∈cells, (1:ℚ)<r.cap := by decide +kernel
  exact_mod_cast h r hr

/-- One actual 104-cell Selberg cap, for the true odd-prime weighted correlation.
The two integer identities are supplied by the checked prefix batch at z. -/
theorem odd_corr_cell {r : Cell} (hr : r∈cells) {N h : ℕ}
    (hGRH : rightNonvanishing) (hlo : r.lo≤N) (hhi : N≤r.hi)
    (hh₀ : 0<h) (hh : h≤N) (hhmax : h≤2^144)
    (hδ : shift N h≤101/800) (hf : h≤2^r.slab)
    (hrat : RatioRows (10^12) r.z)
    (hCnt : (phiStarSet r.z).card=r.count) (hGint : Gint (10^12) r.z = r.gint)
    {C : ℝ} (hC : (Cmin:ℝ)≤C) :
    GBLinnikWeightedCorrelation.corr N h / (C*shiftEuler r.z h*mainMass N h) ≤ (r.cap:ℝ) := by
  obtain ⟨hNlo,_,_,_,_,_,a,ha,haz,hac⟩ := checked r hr
  have hc : 0<C := (show (0:ℝ)<(Cmin:ℝ) by norm_num [Cmin]).trans_le hC
  have hN : 10^22≤N := hNlo.trans hlo
  have hδ' := shift_le_delta hr hlo hδ hf
  have hG : (Glo r:ℝ)≤Gexact r.z := by
    have e := Gint_le_exact (10^12) r.z
    rw [hGint] at e
    unfold Glo
    push_cast
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_comm] using e
  have hrowA : RatioRows (10^12) a.z := haz ▸ hrat
  have h := GBLinnikSelbergOddCorrelation.odd_corr_at_cutoff ha hGRH hN hh₀ hh hhmax hδ
    (by norm_num) hrowA hc
  rw [haz,hac] at h
  exact h.trans (scalar_le hr hlo hhi hδ' hG hCnt hC)

end GBLinnikSelbergCellActual
#print axioms GBLinnikSelbergCellActual.odd_corr_cell
