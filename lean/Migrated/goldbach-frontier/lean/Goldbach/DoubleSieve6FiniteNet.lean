import Goldbach.DoubleSieve6Compare

/-! Sound interval prices for any alternating chain and either terminal slot. -/

namespace Goldbach.DS6.Finite

noncomputable section

structure Interval where
  low : ℝ
  high : ℝ

def Interval.Contains (I : Interval) (x : ℝ) : Prop := I.low ≤ x ∧ x ≤ I.high

def Interval.upperProduct (I J : Interval) : ℝ :=
  max (max (I.low * J.low) (I.low * J.high)) (max (I.high * J.low) (I.high * J.high))

private theorem mul_le_endpoint {low x high y : ℝ} (hl : low ≤ x) (hh : x ≤ high) :
    x * y ≤ max (low * y) (high * y) := by
  rcases le_total 0 y with h | h
  · exact (mul_le_mul_of_nonneg_right hh h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hl h).trans (le_max_left _ _)

/-- Four endpoints give an upper product even when either price is signed. -/
theorem Interval.product_sound {I J : Interval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : x * y ≤ I.upperProduct J := by
  apply (mul_le_endpoint hx.1 hx.2).trans
  apply max_le
  · rw [mul_comm I.low y]
    exact (mul_le_endpoint hy.1 hy.2).trans (by simp only [mul_comm _ I.low, Interval.upperProduct, le_max_left])
  · rw [mul_comm I.high y]
    exact (mul_le_endpoint hy.1 hy.2).trans (by simp only [mul_comm _ I.high, Interval.upperProduct, le_max_right])

/-- Multiply one mass interval by a signed score. -/
def Interval.charge (I : Interval) (score : ℝ) : Interval :=
  ⟨min (I.low * score) (I.high * score), max (I.low * score) (I.high * score)⟩

theorem Interval.charge_sound {I : Interval} {mass : ℝ} (h : I.Contains mass) (score : ℝ) :
    (I.charge score).Contains (mass * score) := by
  refine ⟨?_, mul_le_endpoint h.1 h.2⟩
  rcases le_total 0 score with hs | hs
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hs)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 hs)

/-- Bounds at an arbitrary stage of the chain, before the terminal correction. -/
structure NetBounds {α β : Type} (μ : (α → ℝ) → ℝ) (ν : (β → ℝ) → ℝ)
    (s : ResidualState α β) where
  left : Interval
  right : Interval
  lower : ℝ
  left_mem : left.Contains (μ s.left)
  right_mem : right.Contains (ν s.right)
  mean_lower : lower ≤ tensorMean μ ν s.terms

/-- The initial product has a unit prime mean in the right slot. -/
def NetBounds.start {α β : Type} (μ : (α → ℝ) → ℝ) (ν : (β → ℝ) → ℝ)
    (p : α) (q : β) (D : α → ℝ) (score left : Interval)
    (hD : score.Contains (μ D)) (hL : left.Contains (μ (ResidualState.start p q D).left))
    (hP : ν (indicator q) = 1) : NetBounds μ ν (ResidualState.start p q D) where
  left := left
  right := ⟨1, 1⟩
  lower := score.low
  left_mem := hL
  right_mem := by simp [Interval.Contains, ResidualState.start, hP]
  mean_lower := by simpa [ResidualState.start, tensorMean, hP] using hD.1

def NetBounds.rightStep {α β : Type} {μ : (α → ℝ) → ℝ} {ν : (β → ℝ) → ℝ}
    {s : ResidualState α β} (b : NetBounds μ ν s) (D : β → ℝ) (score residual : Interval)
    (hD : score.Contains (ν D)) (hR : residual.Contains (ν (s.subtractRight D).right)) :
    NetBounds μ ν (s.subtractRight D) where
  left := b.left
  right := residual
  lower := b.lower - b.left.upperProduct score
  left_mem := b.left_mem
  right_mem := hR
  mean_lower := by
    have h := Interval.product_sound b.left_mem hD
    simp only [ResidualState.subtractRight, tensorMean, List.map_cons, List.sum_cons, neg_mul, one_mul]
    have h₀ := b.mean_lower
    unfold tensorMean at h₀
    linarith only [h₀, h]

def NetBounds.leftStep {α β : Type} {μ : (α → ℝ) → ℝ} {ν : (β → ℝ) → ℝ}
    {s : ResidualState α β} (b : NetBounds μ ν s) (D : α → ℝ) (score residual : Interval)
    (hD : score.Contains (μ D)) (hL : residual.Contains (μ (s.subtractLeft D).left)) :
    NetBounds μ ν (s.subtractLeft D) where
  left := residual
  right := b.right
  lower := b.lower - b.right.upperProduct score
  left_mem := hL
  right_mem := b.right_mem
  mean_lower := by
    have h := Interval.product_sound b.right_mem hD
    rw [mul_comm] at h
    simp only [ResidualState.subtractLeft, tensorMean, List.map_cons, List.sum_cons, neg_mul, one_mul]
    have h₀ := b.mean_lower
    unfold tensorMean at h₀
    linarith only [h₀, h]

/-- Charge the constant against its full rough mean. The prime is included
in `typeMean` and enters the charge even with zero prime residuals. -/
theorem NetBounds.net_sound {w : Witness}
    (b : NetBounds (typeMean w.exponent) (typeMean w.exponent) w.state)
    {roughUpper : ℝ} (hU : typeMean w.exponent (fun _ => 1) ≤ roughUpper)
    (hU₀ : 0 ≤ roughUpper) (hPeak : 0 ≤ w.peak)
    (hL : 0 ≤ typeMean w.exponent w.state.left) (hR : 0 ≤ typeMean w.exponent w.state.right) :
    b.lower - (w.peak : ℝ) * (roughUpper * (match w.terminalSlot with
      | .left => b.right.high
      | .right => b.left.high)) - allowance ≤ w.net := by
  unfold Witness.net Witness.terms
  rw [ds6_terminal_mean]
  have hp : 0 ≤ (w.peak : ℝ) := by exact_mod_cast hPeak
  refine sub_le_sub_right (sub_le_sub b.mean_lower (mul_le_mul_of_nonneg_left ?_ hp)) _
  cases w.terminalSlot
  · exact (mul_le_mul_of_nonneg_right hU hR).trans (mul_le_mul_of_nonneg_left b.right_mem.2 hU₀)
  · rw [mul_comm (typeMean w.exponent w.state.left)]
    exact (mul_le_mul_of_nonneg_right hU hL).trans (mul_le_mul_of_nonneg_left b.left_mem.2 hU₀)

end
end Goldbach.DS6.Finite
