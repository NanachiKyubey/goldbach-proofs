import Goldbach.DoubleSieveMeanData
import Goldbach.DoubleSieveSignData

/-!
# The finite certificate of the double sieve (module D-data)

`Goldbach.ds_certificate : dsCertificate dsTauMinus dsTauPlus (1/50)`.

* `dsTableOK`, `dsSignMinus`, `dsSignPlus` and the overshoot mass
  `dsRMass dsTauMinus ≤ 22378756800792599 / 10^18`: module S-data (`Goldbach/DoubleSieveTable.lean`,
  `Goldbach/DoubleSieveSignData.lean`).
* The grid `f = dsGV dsGridRows` (`dsGridOK f`, `f 19200 = 4210946139467`) and the certificate
  integers of both means (`Goldbach/DoubleSieveMeanData.lean`, `Goldbach/DoubleSieveMeanDataSound.lean`):
  minorant `MID, ERR, SIMP = -4147673289450, 219942270, 6560623863`; negated majorant
  `2180163065478, 109701874, -849775116`.
* `1/50 ≤ dsNet` by `norm_num` on numerals (value `0.0226093…`).
-/

namespace Goldbach

open Goldbach.DSMean Goldbach.DSSign

theorem DSMean.tabM_eq : tabN false DSData.tabM1 DSData.tabM2 DSData.tabM3 = dsTauMinus := rfl

theorem DSMean.tabP_eq : tabN true DSData.tabP1 DSData.tabP2 DSData.tabP3 = dsNeg dsTauPlus := rfl

theorem DSMean.meanM :
    dsMeanLB dsTauMinus (dsGV dsGridRows) =
      lbOf 1667647327970 5815320617420 219942270 7897878854 1337254991 :=
  (congrArg (fun τ => dsMeanLB τ (dsGV dsGridRows)) tabM_eq.symm).trans
    ((meanLB_eq false dsGridRows DSData.tabM1 DSData.tabM2 DSData.tabM3).trans
      (congr (congr (congr (congr (congrArg lbOf totM0) totM1) totM2) totM3) totM4))

theorem DSMean.meanP :
    dsMeanLB (dsNeg dsTauPlus) (dsGV dsGridRows) =
      lbOf 2954485917356 774322851878 109701874 185583169 1035358285 :=
  (congrArg (fun τ => dsMeanLB τ (dsGV dsGridRows)) tabP_eq.symm).trans
    ((meanLB_eq true dsGridRows DSData.tabP1 DSData.tabP2 DSData.tabP3).trans
      (congr (congr (congr (congr (congrArg lbOf totP0) totP1) totP2) totP3) totP4))

/-- **The certificate of the double sieve** at `θ₀ = 2/15` with net main term at least `1/50`. -/
theorem ds_certificate : dsCertificate dsTauMinus dsTauPlus (1 / 50) :=
  ⟨dsTableOK_dsTauMinus, dsTableOK_dsTauPlus, dsSignMinus_dsTauMinus, dsSignPlus_dsTauPlus,
    dsGV dsGridRows, gridOK,
    net_ge dsTauMinus dsTauPlus (dsGV dsGridRows) (1 / 50) _ _ _ _
      (congrArg (fun n : ℕ => (n : ℝ) / 10 ^ 12) gridEnd) DSMean.meanM DSMean.meanP
      dsRMass_dsTauMinus_le
      (by norm_num [lbOf, dsBoxRemainder, dsGridErr])
      (by norm_num [lbOf, dsBoxRemainder, dsGridErr])⟩

end Goldbach
