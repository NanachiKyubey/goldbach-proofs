import Goldbach.DoubleSieve6Defs
import Goldbach.DoubleSieve3Gap

/-! Alternating compensation, the symmetric row correction, and the mixed
test for finite signed families of abstract weights. -/

namespace Goldbach

open Finset DS6
open scoped Classical

noncomputable section

private def ResidualBound {α β : Type} (s : ResidualState α β) (p : α) (q : β) : Prop :=
  (∀ x, 0 ≤ s.left x) ∧ (∀ y, 0 ≤ s.right y) ∧
    ∀ x y, offPrime p q x y → tensorValue s.terms x y ≤ s.left x * s.right y

private lemma residual_start {α β : Type} (p : α) (q : β) (D : α → ℝ) :
    ResidualBound (ResidualState.start p q D) p q := by
  refine ⟨fun _ => le_max_left _ _, ?_, ?_⟩
  · intro y
    by_cases hy : y = q <;> simp [ResidualState.start, indicator, hy]
  · intro x y h
    by_cases hy : y = q
    · have hx : x ≠ p := fun hx => h ⟨hx, hy⟩
      simp [ResidualState.start, tensorValue, indicator, hx, hy]
    · simp [ResidualState.start, tensorValue, indicator, hy]

private lemma residual_subtractRight {α β : Type} {s : ResidualState α β} {p : α} {q : β}
    (h : ResidualBound s p q) (D : β → ℝ) : ResidualBound (s.subtractRight D) p q := by
  refine ⟨h.1, fun _ => le_max_left _ _, ?_⟩
  intro x y hOff
  calc
    tensorValue (s.subtractRight D).terms x y = tensorValue s.terms x y - s.left x * D y := by
      simp [ResidualState.subtractRight, tensorValue, sub_eq_add_neg, add_comm]
    _ ≤ s.left x * s.right y - s.left x * D y := sub_le_sub_right (h.2.2 x y hOff) _
    _ = s.left x * (s.right y - D y) := (mul_sub _ _ _).symm
    _ ≤ (s.subtractRight D).left x * (s.subtractRight D).right y :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (h.1 x)

private lemma residual_subtractLeft {α β : Type} {s : ResidualState α β} {p : α} {q : β}
    (h : ResidualBound s p q) (D : α → ℝ) : ResidualBound (s.subtractLeft D) p q := by
  refine ⟨fun _ => le_max_left _ _, h.2.1, ?_⟩
  intro x y hOff
  calc
    tensorValue (s.subtractLeft D).terms x y = tensorValue s.terms x y - D x * s.right y := by
      simp [ResidualState.subtractLeft, tensorValue, sub_eq_add_neg, add_comm]
    _ ≤ s.left x * s.right y - D x * s.right y := sub_le_sub_right (h.2.2 x y hOff) _
    _ = (s.left x - D x) * s.right y := (sub_mul _ _ _).symm
    _ ≤ (s.subtractLeft D).left x * (s.subtractLeft D).right y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (h.2.1 y)

private lemma residual_chain {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) :
    ResidualBound (chain.eval p q leftScore rightScore) p q := by
  have hFold (s : ResidualState α β) (h : ResidualBound s p q) (pairs : List (R × L)) :
      ResidualBound (pairs.foldl (fun s pair =>
        (s.subtractRight (rightScore pair.1)).subtractLeft (leftScore pair.2)) s) p q := by
    induction pairs generalizing s with
    | nil => exact h
    | cons pair pairs ih =>
      exact ih _ (residual_subtractLeft (residual_subtractRight h (rightScore pair.1)) (leftScore pair.2))
  have h := hFold _ (residual_start p q (leftScore chain.first)) chain.pairs
  cases hLast : chain.lastRight with
  | none => simpa only [Chain.eval, hLast] using h
  | some D => simpa only [Chain.eval, hLast] using residual_subtractRight h (rightScore D)

/-- The uncorrected alternating sum is bounded by the final residual product
on every pair other than the prime pair. -/
theorem ds6_alternating_residual_bound {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) {x : α} {y : β}
    (hOff : offPrime p q x y) :
    let s := chain.eval p q leftScore rightScore
    tensorValue s.terms x y ≤ s.left x * s.right y :=
  (residual_chain chain p q leftScore rightScore).2.2 x y hOff

/-- Either placement of the decomposed constant cancels the residual product.
The hypotheses refer only to types in the respective slot. -/
theorem ds6_alternating_comparison {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) (slot : Slot) (peak : ℝ)
    {leftTypes : α → Prop} {rightTypes : β → Prop}
    (hTerminal : (chain.eval p q leftScore rightScore).terminalBound slot peak leftTypes rightTypes)
    {x : α} {y : β} (hx : leftTypes x) (hy : rightTypes y) (hOff : offPrime p q x y) :
    tensorValue ((chain.eval p q leftScore rightScore).corrected slot peak) x y ≤ 0 := by
  let s := chain.eval p q leftScore rightScore
  have h := residual_chain chain p q leftScore rightScore
  change ResidualBound s p q at h
  change s.terminalBound slot peak leftTypes rightTypes at hTerminal
  change tensorValue (s.corrected slot peak) x y ≤ 0
  have hPair := h.2.2 x y hOff
  cases slot with
  | left =>
    have hPeak := mul_le_mul_of_nonneg_right (hTerminal x hx) (h.2.1 y)
    have hCorrect : tensorValue (s.corrected .left peak) x y =
        tensorValue s.terms x y - peak * s.right y := by
      simp [ResidualState.corrected, tensorValue, sub_eq_add_neg, add_comm]
    exact hCorrect.le.trans (sub_nonpos.mpr (hPair.trans hPeak))
  | right =>
    have hPeak := mul_le_mul_of_nonneg_left (hTerminal y hy) (h.1 x)
    have hCorrect : tensorValue (s.corrected .right peak) x y =
        tensorValue s.terms x y - s.left x * peak := by
      simp [ResidualState.corrected, tensorValue, sub_eq_add_neg, add_comm, mul_comm]
    exact hCorrect.le.trans (sub_nonpos.mpr (hPair.trans hPeak))

/-- The terminal price includes the full mean of the constant in its slot. -/
theorem ds6_terminal_mean {α β : Type} (s : ResidualState α β) (slot : Slot) (peak : ℝ)
    (μ : (α → ℝ) → ℝ) (ν : (β → ℝ) → ℝ) :
    tensorMean μ ν (s.corrected slot peak) = tensorMean μ ν s.terms -
      peak * (match slot with
      | .left => μ (fun _ => 1) * ν s.right
      | .right => μ s.left * ν (fun _ => 1)) := by
  cases slot <;> simp [ResidualState.corrected, tensorMean, sub_eq_add_neg, add_comm]

theorem ds6_certificate_comparison {w : Witness} (hc : Certificate w) {x y : RoughType}
    (hx : w.leftGrid.openType x) (hy : w.rightGrid.openType y)
    (hOff : offPrime RoughType.prime RoughType.prime x y) : tensorValue w.terms x y ≤ 0 :=
  ds6_alternating_comparison w.tables RoughType.prime RoughType.prime (Table.score w.leftGrid)
    (Table.score w.rightGrid) w.terminalSlot w.peak
    (leftTypes := w.leftGrid.openType) (rightTypes := w.rightGrid.openType) hc.terminal hx hy hOff

/-- An upper bound for each row gives a valid symmetric correction. -/
theorem ds6_symmetric_comparison {α : Type} (p : α) (K : α → α → ℝ) (b : α → ℝ)
    (hRow : ∀ x y, offPrime p p x y → symmetricValue K x y ≤ b x)
    {x y : α} (hOff : offPrime p p x y) : rowCorrected K b x y ≤ 0 := by
  have h₁ := hRow x y hOff
  have h₂ := hRow y x (fun h => hOff ⟨h.2, h.1⟩)
  have hs : symmetricValue K y x = symmetricValue K x y := by simp [symmetricValue, add_comm]
  rw [hs] at h₂
  unfold rowCorrected
  linarith only [h₁, h₂]

/-- For a finite type set the positive row maximum gives the terminal guard. -/
theorem ds6_finite_symmetric_comparison {α : Type} [Fintype α] (p : α) (K : α → α → ℝ)
    {x y : α} (hOff : offPrime p p x y) : rowCorrected K (rowMaximum p K) x y ≤ 0 := by
  apply ds6_symmetric_comparison p K (rowMaximum p K) ?_ hOff
  intro u v huv
  have hv : v ∈ univ.filter (offPrime p p u) := mem_filter.mpr ⟨mem_univ v, huv⟩
  have hValue : symmetricValue K u v ∈ insert (0 : ℝ)
      ((univ.filter (offPrime p p u)).image (symmetricValue K u)) :=
    mem_insert_of_mem (mem_image_of_mem (symmetricValue K u) hv)
  unfold rowMaximum
  exact le_sup' (f := id) hValue

/-- A guard dominating the absolute tensor value covers either boundary box.
The common cutoff product preserves the sign and can vanish off support. -/
theorem ds6_boundary_comparison (leftBoundary rightBoundary : Bool) {v C w₁ w₂ : ℝ}
    (hC : 0 ≤ C) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hBound : |v| ≤ C)
    (hInterior : leftBoundary = false → rightBoundary = false → v ≤ 0) :
    w₁ * w₂ * (v - C * ((if leftBoundary then 1 else 0) +
      (if rightBoundary then 1 else 0))) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ hw₂)
  have hUpper := (le_abs_self v).trans hBound
  cases leftBoundary <;> cases rightBoundary
  all_goals simp_all
  all_goals linarith

/-- A pointwise comparison on every non-prime pair implies the physical
convolution sign on the exceptional quarter. -/
theorem ds6_physical_comparison_of_pointwise {ι : Type} [Fintype ι] (B : ι → Branch)
    (hSign : sr2Eventually fun X => ∀ j k : ℕ, ¬ (j.Prime ∧ k.Prime) →
      ∑ i, (B i).coefficient * (B i).physicalValue X j k ≤ 0) : physicalComparison B := by
  obtain ⟨X₀, hX₀, hSign⟩ := hSign
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX n hn
  have hFail := (DoubleSieve3Gap.target_mem hn).2.2.1
  let S := (Icc 1 (Y X)).filter fun j => j < n ∧ n - j ≤ Y X
  have hCorr (i : ι) : (B i).correlation (dsWC (B i).whole X) X n =
      ∑ j ∈ S, (B i).physicalValue X j (n - j) := by
    cases hSlot : (B i).slot <;>
      simp only [Branch.correlation, Branch.physicalValue, hSlot, addCount, S, Complex.re_sum,
        dsWC, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hCorr, mul_sum]
  rw [sum_comm]
  refine sum_nonpos fun j hj => hSign X hX j (n - j) ?_
  have hjn := (mem_filter.mp hj).2.1
  exact fun hp => hFail ⟨j, n - j, hp.1, hp.2, Nat.add_sub_of_le hjn.le⟩

/-- Subtracting the signed model lower bound from the physical comparison
gives the negative gap for the centered correlations. -/
theorem ds6_centered_gap_of {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ)
    (hPhysical : physicalComparison B) (hModel : modelLowerBound B p c) : centeredGap B p c := by
  obtain ⟨X₁, hX₁, hPhysical⟩ := hPhysical
  obtain ⟨X₂, _, hModel⟩ := hModel
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hP := hPhysical X ((le_max_left _ _).trans hX) n hn
  have hM := hModel X ((le_max_right _ _).trans hX) n hn
  simp only [mul_sub, sum_sub_distrib] at hM
  linarith only [hP, hM]

private lemma sum_addCount_re_bound (f g : ℕ → ℂ) (X : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≤ Y X) :
    |(∑ n ∈ A, addCount f g (Y X) n).re| ≤
      srAvg X (grid (P X)) (fun k => ‖expSum f (Y X) (α_k X k)‖ *
        ‖expSum g (Y X) (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖) := by
  let t (k : ℕ) := expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
    starRingEnd ℂ (gridFourier (Aℤ A) (P X) k)
  have hinv : (∑ k ∈ grid (P X), t k) = (P X : ℂ) * ∑ n ∈ A, addCount f g (Y X) n :=
    DoubleSieve3Gap.test_inversion f g X A hA
  have hre : (∑ k ∈ grid (P X), t k).re = (P X : ℝ) * (∑ n ∈ A, addCount f g (Y X) n).re := by
    rw [hinv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hP := SieveRangeShell.grid_pos X
  unfold srAvg
  apply (le_div_iff₀ hP).mpr
  calc
    _ = |(∑ k ∈ grid (P X), t k).re| := by rw [hre, abs_mul, abs_of_pos hP, mul_comm]
    _ ≤ ∑ k ∈ grid (P X), |(t k).re| := by
      rw [Complex.re_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun k _ => (Complex.abs_re_le_norm _).trans_eq (by
      simp only [t, norm_mul, Complex.norm_conj])

private lemma branch_sum_bound (b : Branch) (p : SRParams) (X : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≤ Y X) :
    |∑ n ∈ A, b.correlation (b.center p X) X n| ≤ b.mixed p X A := by
  cases hSlot : b.slot with
  | left =>
    simpa only [Branch.correlation, hSlot, Branch.mixed, dsMixed, dsWhat, Complex.re_sum, mul_comm] using
      sum_addCount_re_bound (dsWC b.decomposed X) (b.center p X) X A hA
  | right =>
    simpa only [Branch.correlation, hSlot, Branch.mixed, dsMixed, dsWhat, Complex.re_sum] using
      sum_addCount_re_bound (b.center p X) (dsWC b.decomposed X) X A hA

/-- A centered gap forces mass in the weighted sum of all mixed tests.
The target set can be any subset of the exceptional quarter. -/
theorem ds6_mixed_test {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ)
    (hGap : centeredGap B p c) :
    sr2Eventually fun X => ∀ A : Finset ℕ, A ⊆ dsTargetSet X →
      c * x X * m A ≤ ∑ i, |(B i).coefficient| * (B i).mixed p X A := by
  obtain ⟨X₀, hX₀, hGap⟩ := hGap
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := fun n hn => (DoubleSieve3Gap.target_mem (hA hn)).1.2
  let S (i : ι) := ∑ n ∈ A, (B i).correlation ((B i).center p X) X n
  have hSum : ∑ i, (B i).coefficient * S i ≤ -(c * x X * m A) := calc
    _ = ∑ n ∈ A, ∑ i, (B i).coefficient * (B i).correlation ((B i).center p X) X n := by
      simp_rw [S, mul_sum]
      exact sum_comm
    _ ≤ ∑ _n ∈ A, -(c * x X) := sum_le_sum fun n hn => hGap X hX n (hA hn)
    _ = _ := by simp [m, nsmul_eq_mul, mul_comm]
  calc
    c * x X * m A ≤ -(∑ i, (B i).coefficient * S i) := by linarith only [hSum]
    _ = ∑ i, -((B i).coefficient * S i) := by rw [sum_neg_distrib]
    _ ≤ ∑ i, |(B i).coefficient| * (B i).mixed p X A := by
      refine sum_le_sum fun i _ => (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (branch_sum_bound (B i) p X A hSupp) (abs_nonneg _)

end

end Goldbach
