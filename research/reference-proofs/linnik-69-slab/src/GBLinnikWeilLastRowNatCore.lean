import GBLinnikWeilLastTrialNat
import GBLinnikWeilLastRowFastCore
open Set Finset
namespace GBLinnikWeilLastRowNat
open GBLinnikWeilLastTrial GBLinnikWeilLastRowFast GBLinnikWeilFastExp
open GBLinnikWeilAtanCertificate GBLinnikWeilTailMassNumerical
open GBLinnikWeilPointCases GBLinnikWeilPointData

def cLoNat (k : ℕ) : ℚ := down ((∑ i ∈ range 60, d i*(L i*
  (GBLinnikWeilLastTrialNat.trial (p k i)+GBLinnikWeilLastTrialNat.trial (q k i))))/(2*piHi))

theorem cLoNat_eq (k : ℕ) : cLoNat k = cLo k := by
  simp only [cLoNat,cLo,GBLinnikWeilLastTrialNat.trial_eq,trialFast]

def rowNat (k : ℕ) : Prop :=
  let b := x (k+1)*V
  (b ≤ 3*piLo → 0 ≤ b ∧ b ≤ 10 ∧ (b < piLo ∨ piHi < b)) ∧
  PointUpper.checks (x k) (upperData k) ∧ maxCases U (x k) (upperData k) ∧
  0 ≤ cLoNat k ∧ (upperData k).output-(14/100)*wLo k ≤ (517/500)*cLoNat k

instance (k : ℕ) : Decidable (rowNat k) := by unfold rowNat; infer_instance

theorem rowNat_eq (k : ℕ) : rowNat k ↔ rowOK k := by simp only [rowNat,rowOK,cLoNat_eq]

#print axioms rowNat_eq
end GBLinnikWeilLastRowNat
