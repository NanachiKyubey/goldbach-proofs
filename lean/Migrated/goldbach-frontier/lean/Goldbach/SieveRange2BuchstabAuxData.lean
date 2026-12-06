import Goldbach.SieveRange2BuchstabAuxPoly

namespace Goldbach.SieveRange2Buchstab

open Finset

def coefficientCount : ℕ := 37
def gridPoint (i : ℕ) : ℚ := 1 + (i : ℚ) / 8
def residualBudget : ℚ := 1 / 10 ^ 33
def criticalU : ℚ := 1 / (1841084030870174 / 10000000000000000)

private def scale : ℤ := 10 ^ 44

private def buildRow (first : ℤ) (next : ℕ → ℤ → ℤ) : Array ℤ :=
  (List.range (coefficientCount - 1)).foldl (fun row j =>
    row.push (next (j + 1) (row[j]?.getD 0))) #[first]

private def getRow (rows : Array (Array ℤ)) (i : ℕ) : Array ℤ := rows[i]?.getD #[]

/-- Fixed-point coefficients in the coordinate `s = 8 * (u - gridPoint i)`.
The update cancels each coefficient of the delay residual through degree 36,
up to rounding to the fixed denominator `scale`. -/
private def layerTable : Array (Array ℤ) :=
  (List.range 40).foldl (fun (rows : Array (Array ℤ)) (i : ℕ) =>
    let first := if i < 8 then 8 * scale / ((i : ℤ) + 8)
      else (getRow rows (i - 1)).foldl (· + ·) 0
    let history := getRow rows (i - 8)
    rows.push (buildRow first fun k prev =>
      let delayed := if i < 8 then 0 else history[k - 1]?.getD 0
      (delayed - (k : ℤ) * prev) / ((k : ℤ) * ((i : ℤ) + 8)))) #[]

private def layerInt (i k : ℕ) : ℤ := (getRow layerTable i)[k]?.getD 0

def layerRow (i k : ℕ) : ℚ := (layerInt i k : ℚ) / (scale : ℚ)

def layerStart (i : ℕ) : ℚ :=
  if i < 8 then 1 else gridPoint i * polyEval coefficientCount (layerRow (i - 1)) 1

def layerHistory (i k : ℕ) : ℚ := if i < 8 then 0 else layerRow (i - 8) k

def layerRhs (i : ℕ) : ℕ → ℚ := primitiveCoeff (layerStart i) (1 / 8) (layerHistory i)

def markCut (i : ℕ) : ℚ := max (criticalU / 2) (min (criticalU - 1) (gridPoint (13 + i)))
def markLeft (i : ℕ) : ℚ := 8 * (markCut i - gridPoint (13 + i))
def markRight (i : ℕ) : ℚ := 8 * (markCut (i + 1) - gridPoint (13 + i))

/-- Coefficients after division by `criticalU - u`, in the same cell coordinate. -/
private def markIntRow (i : ℕ) : Array ℤ :=
  let d := criticalU - gridPoint (13 + i)
  let next := fun k (prev : ℤ) =>
    (((layerInt (13 + i) k : ℚ) + (prev : ℚ) / 8) / d).floor
  buildRow (next 0 0) next

def markRow (i k : ℕ) : ℚ := ((markIntRow i)[k]?.getD 0 : ℤ) / (scale : ℚ)
def markRhs (i k : ℕ) : ℚ := if k < coefficientCount then layerRow (13 + i) k else 0

def criticalOffset : ℚ := 8 * (criticalU - gridPoint 35)
def omegaValue : ℚ := polyEval coefficientCount (layerRow 35) criticalOffset
def markCellValue (i : ℕ) : ℚ :=
  polyIntegral coefficientCount (markRow i) (markLeft i) (markRight i) / 8
def markValue : ℚ := ∑ i ∈ range 15, markCellValue i

lemma criticalOffset_checked : 0 ≤ criticalOffset ∧ criticalOffset ≤ 1 := by decide +kernel

lemma mark_domain_checked : ∀ i : Fin 15,
    0 ≤ markLeft i ∧ markLeft i ≤ markRight i ∧ markRight i ≤ 1 ∧
      criticalU / 2 ≤ markCut i ∧ markCut (i + 1) ≤ criticalU - 1 := by decide +kernel

lemma mark_cut_start : markCut 0 = criticalU / 2 := by decide +kernel
lemma mark_cut_end : markCut 15 = criticalU - 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma layer_checked : ∀ i : Fin 40,
    (∑ k ∈ range (coefficientCount + 1),
      |linearProduct coefficientCount (gridPoint i) (1 / 8) (layerRow i) k - layerRhs i k|) ≤
      residualBudget := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma mark_checked : ∀ i : Fin 15,
    (∑ k ∈ range (coefficientCount + 1),
      |linearProduct coefficientCount (criticalU - gridPoint (13 + i)) (-(1 / 8)) (markRow i) k -
        markRhs i k|) ≤ residualBudget := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma omega_value_checked :
    561458730419777691 / 10 ^ 18 ≤ omegaValue ∧ omegaValue ≤ 561458730419777699 / 10 ^ 18 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma mark_value_checked :
    561458730419777421 / 10 ^ 18 ≤ markValue ∧ markValue ≤ 561458730419777429 / 10 ^ 18 := by
  decide +kernel

end Goldbach.SieveRange2Buchstab
