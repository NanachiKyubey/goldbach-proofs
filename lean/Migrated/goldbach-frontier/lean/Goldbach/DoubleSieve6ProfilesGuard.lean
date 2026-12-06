import Goldbach.DoubleSieve6Compare

/-! Pointwise domination and the mean price of the two boundary guards. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

/-- The bound is for the evaluated tensor, with one absolute product bound
per summand and with its coefficient included. -/
def tensorBudget {ι : Type*} [Fintype ι] (coefficient leftBound rightBound : ι → ℝ) : ℝ :=
  ∑ i, |coefficient i| * (leftBound i * rightBound i)

def boundaryConstant {ι : Type*} [Fintype ι] (coefficient leftBound rightBound : ι → ℝ) : ℝ :=
  1 + tensorBudget coefficient leftBound rightBound

theorem tensor_abs_le_budget {ι : Type*} [Fintype ι]
    (coefficient leftBound rightBound leftValue rightValue : ι → ℝ)
    (hLeft : ∀ i, |leftValue i| ≤ leftBound i) (hRight : ∀ i, |rightValue i| ≤ rightBound i) :
    |∑ i, coefficient i * (leftValue i * rightValue i)| ≤
      tensorBudget coefficient leftBound rightBound := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hLeft i) (hRight i) (abs_nonneg _) ((abs_nonneg _).trans (hLeft i)))
    (abs_nonneg _)

theorem guarded_tensor_nonpos {ι : Type*} [Fintype ι]
    (coefficient leftBound rightBound leftValue rightValue : ι → ℝ)
    (hLeft : ∀ i, |leftValue i| ≤ leftBound i) (hRight : ∀ i, |rightValue i| ≤ rightBound i)
    (leftMarked rightMarked : Bool) {wLeft wRight : ℝ} (hwLeft : 0 ≤ wLeft) (hwRight : 0 ≤ wRight)
    (hInterior : leftMarked = false → rightMarked = false →
      ∑ i, coefficient i * (leftValue i * rightValue i) ≤ 0) :
    wLeft * wRight * ((∑ i, coefficient i * (leftValue i * rightValue i)) -
      boundaryConstant coefficient leftBound rightBound *
        ((if leftMarked then 1 else 0) + (if rightMarked then 1 else 0))) ≤ 0 := by
  have h := tensor_abs_le_budget coefficient leftBound rightBound leftValue rightValue hLeft hRight
  have hB := (abs_nonneg _).trans h
  have hC : 0 ≤ boundaryConstant coefficient leftBound rightBound := by
    unfold boundaryConstant
    linarith
  have hBC : tensorBudget coefficient leftBound rightBound ≤ boundaryConstant coefficient leftBound rightBound := by
    unfold boundaryConstant
    linarith
  exact ds6_boundary_comparison leftMarked rightMarked hC hwLeft hwRight (h.trans hBC) hInterior

/-- (H_J) in X2B. Each boundary indicator is paired with the total
rough mass of the opposite slot. -/
def boundaryMass (roughLeft roughRight markedLeft markedRight : ℝ) : ℝ :=
  markedLeft * roughRight + roughLeft * markedRight

/-- The losses from changing a single whole label per product and from
subtracting the two guards are charged once against the common allowance. -/
theorem guarded_mean_lower {ι : Type*} [Fintype ι]
    (slot : ι → Slot) (coefficient leftBound rightBound leftMean rightMean boxedMean : ι → ℝ)
    {roughLeft roughRight markedLeft markedRight margin η : ℝ}
    (hRoughLeft : 0 ≤ roughLeft) (hRoughRight : 0 ≤ roughRight)
    (hMarkedLeft : 0 ≤ markedLeft) (hMarkedRight : 0 ≤ markedRight)
    (hLeft : ∀ i, 0 ≤ leftBound i ∧ |leftMean i| ≤ leftBound i * roughLeft)
    (hRight : ∀ i, 0 ≤ rightBound i ∧ |rightMean i| ≤ rightBound i * roughRight)
    (hBox : ∀ i, match slot i with
      | .left => |boxedMean i - rightMean i| ≤ 2 * rightBound i * markedRight
      | .right => |boxedMean i - leftMean i| ≤ 2 * leftBound i * markedLeft)
    (hPrice : (2 * tensorBudget coefficient leftBound rightBound +
      boundaryConstant coefficient leftBound rightBound) *
        boundaryMass roughLeft roughRight markedLeft markedRight ≤ η)
    (hNet : margin ≤ (∑ i, coefficient i * (leftMean i * rightMean i)) - η) :
    margin ≤ (∑ i, coefficient i * (match slot i with
      | .left => leftMean i * boxedMean i
      | .right => boxedMean i * rightMean i)) -
      boundaryConstant coefficient leftBound rightBound *
        boundaryMass roughLeft roughRight markedLeft markedRight := by
  let mass := boundaryMass roughLeft roughRight markedLeft markedRight
  let whole (i : ι) := match slot i with
    | .left => leftMean i * boxedMean i
    | .right => boxedMean i * rightMean i
  have hLeftMass : markedLeft * roughRight ≤ mass := le_add_of_nonneg_right (by positivity)
  have hRightMass : roughLeft * markedRight ≤ mass := le_add_of_nonneg_left (by positivity)
  have hchange (i : ι) :
      |whole i - leftMean i * rightMean i| ≤ 2 * (leftBound i * rightBound i) * mass := by
    have hl := hLeft i
    have hr := hRight i
    have hb := hBox i
    cases hs : slot i with
    | left =>
      rw [hs] at hb
      simp only [whole, hs, ← mul_sub, abs_mul]
      calc
        _ ≤ (leftBound i * roughLeft) * (2 * rightBound i * markedRight) :=
          mul_le_mul hl.2 hb (abs_nonneg _) (by positivity [hl.1])
        _ = (2 * (leftBound i * rightBound i)) * (roughLeft * markedRight) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRightMass (by positivity [hl.1, hr.1])
    | right =>
      rw [hs] at hb
      simp only [whole, hs, ← sub_mul, abs_mul]
      calc
        _ ≤ (2 * leftBound i * markedLeft) * (rightBound i * roughRight) :=
          mul_le_mul hb hr.2 (abs_nonneg _) (by positivity [hl.1])
        _ = (2 * (leftBound i * rightBound i)) * (markedLeft * roughRight) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLeftMass (by positivity [hl.1, hr.1])
  have hsum :
      (∑ i, coefficient i * (leftMean i * rightMean i)) - ∑ i, coefficient i * whole i ≤
        2 * tensorBudget coefficient leftBound rightBound * mass := by
    rw [← sum_sub_distrib, tensorBudget, mul_sum, sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sub]
    calc
      _ ≤ |coefficient i * (leftMean i * rightMean i - whole i)| := le_abs_self _
      _ = |coefficient i| * |whole i - leftMean i * rightMean i| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |coefficient i| * (2 * (leftBound i * rightBound i) * mass) :=
        mul_le_mul_of_nonneg_left (hchange i) (abs_nonneg _)
      _ = _ := by ring
  change margin ≤ (∑ i, coefficient i * whole i) - boundaryConstant coefficient leftBound rightBound * mass
  change (2 * tensorBudget coefficient leftBound rightBound + boundaryConstant coefficient leftBound rightBound) *
    mass ≤ η at hPrice
  rw [add_mul] at hPrice
  linarith only [hNet, hPrice, hsum]

end

end Goldbach.DS6
