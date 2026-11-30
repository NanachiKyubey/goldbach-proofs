import GBLinnikWeilCentralActualResidue
import GBLinnikWeilIntegralGroup00
import GBLinnikWeilIntegralGroup01
import GBLinnikWeilIntegralGroup02
import GBLinnikWeilIntegralGroup03
import GBLinnikWeilIntegralGroup04
import GBLinnikWeilIntegralGroup05
import GBLinnikWeilIntegralLastRow

open Real Set MeasureTheory
noncomputable section
namespace GBLinnikWeilCentralActualComplete
open GBLinnikWeilCentralGrid GBLinnikWeilLogWeight
open GBLinnikWeilPhysicalGroupRecords
open GBLinnikSmallScalar GBLinnikSmallPhysicalParameters
open GBLinnikMinorGaussTotal
open GBLinnikMajorAnalyticCompletedZeros

theorem all_integrals (i : Fin 7) :
    let j := groups i
    (∫ t in Ioi (0:ℝ), G (j.U:ℝ) t*weight (j.b:ℝ) 2.73739 51.11 t)/π ≤ (j.I:ℝ) := by
  fin_cases i
  · convert GBLinnikWeilIntegralGroup00.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralGroup01.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralGroup02.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralGroup03.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralGroup04.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralGroup05.certified using 2 <;> norm_num [groups] <;> ring
  · convert GBLinnikWeilIntegralLastRow.certified using 2 <;> norm_num [groups] <;> ring

theorem residue_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18 < N)
    {m : ℕ} [NeZero m] (ψ : AddChar (ZMod m) ℂ)
    (hGRH : rightNonvanishing) (hY : 1 < Yof N)
    {u w : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (m:ℝ) ≤ u*cD*√(Yof N)) (hw : |w| ≤ 2*π/(u*cD^2)) :
    letI := Fintype.ofFinite (Nonprincipal m)
    ‖(∑ χ : Nonprincipal m, gaussSum χ.val⁻¹ ψ *
          nonprincipalResidue χ (Yof N)⁻¹ w) / (m.totient:ℂ)‖
      ≤ (0.758:ℝ)*(Yof N)^(3/4:ℝ)*log (Yof N) :=
  GBLinnikWeilCentralActualResidue.residue_bound hN ψ hGRH hY hu hu' hm hw all_integrals

#print axioms residue_bound
end GBLinnikWeilCentralActualComplete
