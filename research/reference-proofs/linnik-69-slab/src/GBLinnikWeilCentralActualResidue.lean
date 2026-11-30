import GBLinnikWeilCentralRouteMajors
import GBLinnikMinorGaussTotal
import GBLinnikMinorGaussNorm

open Real Set MeasureTheory
noncomputable section
namespace GBLinnikWeilCentralActualResidue
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilLogWeight
open GBLinnikSmallScalar GBLinnikSmallRowBound GBLinnikSmallPhysicalParameters
open GBLinnikWeilPhysicalGroupRecords
open GBLinnikMinorGaussTotal GBLinnikMinorConjugateGeneral
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem residue_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18 < N)
    {m : ℕ} [NeZero m] (ψ : AddChar (ZMod m) ℂ)
    (hGRH : rightNonvanishing) (hY : 1 < Yof N)
    {u w : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (m:ℝ) ≤ u*cD*√(Yof N)) (hw : |w| ≤ 2*π/(u*cD^2))
    (hIntegrals : ∀ i : Fin 7, let j := groups i
      (∫ t in Ioi (0:ℝ), G (j.U:ℝ) t*weight (j.b:ℝ) 2.73739 51.11 t)/π ≤ (j.I:ℝ)) :
    letI := Fintype.ofFinite (Nonprincipal m)
    ‖(∑ χ : Nonprincipal m, gaussSum χ.val⁻¹ ψ *
          nonprincipalResidue χ (Yof N)⁻¹ w) / (m.totient:ℂ)‖
      ≤ (0.758:ℝ)*(Yof N)^(3/4:ℝ)*log (Yof N) := by
  letI := Fintype.ofFinite (Nonprincipal m)
  let Y := Yof N
  let U := 2*π/(u*cD^2)
  let B := (0.758:ℝ)/Scale u Y
  have hD : 0 < cD := by norm_num [cD]
  have hlog : 0 < log Y := log_pos hY
  have hS : 0 < Scale u Y := by unfold Scale; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBS : Scale u Y * B ≤ 0.758 := by
    dsimp [B]
    rw [mul_div_cancel₀ _ hS.ne']
  have hF (t : ℝ) : GBLinnikWeilEndpoint.joint |t| |w| ≤ G U t :=
    joint_le_maxJoint (abs_nonneg _) hw
  apply power_scale_average ψ (GBLinnikMinorGaussNorm.sum_norm ψ) hGRH
    (Y:=Y) (A:=u*cD) (B:=B) hY (mul_pos hu hD) hm hB hBS w (G U) hF
  intro d χ
  have hd := (Nat.mem_divisors.mp d.property).1
  letI : NeZero d.val := ⟨fun h => by simpa [h,NeZero.ne m] using hd⟩
  have hd' : (d.val:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos m) hd
  have h := GBLinnikWeilCentralRoute.core_bound hN χ.val χ.property.1 χ.property.2 hGRH
    hu hu' hY (hd'.trans hm) hIntegrals GBLinnikWeilCentralRouteMajors.all_majorants
  refine ⟨h.1,?_⟩
  apply (le_div_iff₀ hS).2
  rw [mul_comm]
  exact h.2

#print axioms residue_bound
end GBLinnikWeilCentralActualResidue
