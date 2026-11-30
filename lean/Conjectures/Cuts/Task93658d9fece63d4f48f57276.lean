import Mathlib

open scoped Finset
open MeasureTheory

-- Fourier expansion and diagonal positivity extracted from WideSkirtDiagonal.lean.
private noncomputable def mode (j : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)

private noncomputable def pairMode (n : ℕ) (w : ℕ → ℝ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  (w p.1 * w p.2 : ℝ) * mode ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ)) t

private lemma centeredSquareExpansion (n : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ Finset.range (n+1), (w k : ℂ) * mode (k : ℤ) t)^2 * mode (-(n : ℤ)) t =
      ∑ p ∈ (Finset.range (n+1)).product (Finset.range (n+1)), pairMode n w p t := by
  have hadd (j k : ℤ) : mode j t * mode k t = mode (j+k) t := by
    rw [mode, mode, ← Complex.exp_add, mode]
    congr 1
    push_cast
    ring
  change _ = ∑ p ∈ (Finset.range (n+1)) ×ˢ (Finset.range (n+1)), pairMode n w p t
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  unfold pairMode
  push_cast
  rw [show (w k : ℂ) * mode (k : ℤ) t * ((w l : ℂ) * mode (l : ℤ) t) * mode (-(n : ℤ)) t =
      ((w k : ℂ) * (w l : ℂ)) * ((mode (k : ℤ) t * mode (l : ℤ) t) * mode (-(n : ℤ)) t) by ring,
    hadd, hadd, sub_eq_add_neg]

/-- The real contribution of the zero-frequency terms is nonnegative on any measurable arc mask.
It follows that a lower bound for the remaining pair terms suffices for the masked integral. -/
private theorem wideSkirtOffDiagonalLowerBound (n : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (mask : Set ℝ) (hm : MeasurableSet mask) :
    let pairs := (Finset.range (n+1)).product (Finset.range (n+1))
    (∫ t in (0 : ℝ)..1, mask.indicator (fun t => ∑ p ∈ pairs.filter (fun p => p.1+p.2 ≠ n), pairMode n w p t) t).re ≤
    (∫ t in (0 : ℝ)..1, mask.indicator (fun t =>
      (∑ k ∈ Finset.range (n+1), (w k : ℂ) * mode (k : ℤ) t)^2 * mode (-(n : ℤ)) t) t).re := by
  intro pairs
  let off := fun t : ℝ => ∑ p ∈ pairs.filter (fun p => p.1+p.2 ≠ n), pairMode n w p t
  let diagonal := fun t : ℝ => ∑ p ∈ pairs.filter (fun p => p.1+p.2 = n), pairMode n w p t
  have hi (f : ℝ → ℂ) (hf : Continuous f) : IntervalIntegrable (mask.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator hm, (hf.intervalIntegrable 0 1).2.indicator hm⟩
  have hp (p : ℕ × ℕ) : Continuous (pairMode n w p) := by unfold pairMode mode; fun_prop
  have ho : Continuous off := continuous_finsetSum _ (fun p _ => hp p)
  have hd : Continuous diagonal := continuous_finsetSum _ (fun p _ => hp p)
  have split (t : ℝ) : (∑ p ∈ pairs, pairMode n w p t) = off t + diagonal t := by
    dsimp [off, diagonal]
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not pairs (fun p => p.1+p.2 = n) _).symm
  have hmask (t : ℝ) : mask.indicator (fun t => (∑ k ∈ Finset.range (n+1), (w k : ℂ) * mode (k : ℤ) t)^2 * mode (-(n : ℤ)) t) t =
      mask.indicator off t + mask.indicator diagonal t := by
    by_cases ht : t ∈ mask
    · simp only [Set.indicator_of_mem ht, centeredSquareExpansion]
      exact split t
    · simp [Set.indicator_of_notMem ht]
  have hdiag (t : ℝ) : 0 ≤ (mask.indicator diagonal t).re := by
    by_cases ht : t ∈ mask
    · rw [Set.indicator_of_mem ht]
      simp only [diagonal, Complex.re_sum]
      apply Finset.sum_nonneg
      intro p hp'
      have hz : (p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ) = 0 := by
        have h := (Finset.mem_filter.mp hp').2
        exact sub_eq_zero.mpr (by exact_mod_cast h)
      simp [pairMode, hz, mode, mul_nonneg (hw p.1) (hw p.2)]
    · simp [Set.indicator_of_notMem ht]
  simp_rw [hmask]
  rw [intervalIntegral.integral_add (hi off ho) (hi diagonal hd), Complex.add_re]
  have hnonneg : 0 ≤ (∫ t in (0 : ℝ)..1, mask.indicator diagonal t).re := by
    change 0 ≤ RCLike.re (∫ t in (0 : ℝ)..1, mask.indicator diagonal t)
    rw [← intervalIntegral.intervalIntegral_re (hi diagonal hd)]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hdiag t)
  exact le_add_of_nonneg_right hnonneg

private theorem phase_eq (j : ℤ) (t : ℝ) :
    mode j t = Complex.exp (((2 * Real.pi * ((j : ℝ)*t) : ℝ) : ℂ) * Complex.I) := by
  unfold mode
  rw [mul_assoc]

/-- For any measurable mask and nonnegative real weights, the real part of the
masked sum over pairs with nonzero frequency is at most that of the full centered square. -/
theorem Conjectures.Cuts.Task93658d9fece63d4f48f57276 (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ k : ℕ, 0 ≤ w k) (mask : Set ℝ) (hm : MeasurableSet mask) :
    Complex.re (intervalIntegral (fun t : ℝ => Set.indicator mask (fun u : ℝ =>
      Finset.sum (Finset.filter (fun p : ℕ × ℕ => p.1 + p.2 ≠ n)
        (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))))
        (fun p : ℕ × ℕ => ((w p.1 * w p.2 : ℝ) : ℂ) *
          (fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
            (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * u))) t)
      (0 : ℝ) 1 MeasureTheory.volume) ≤
    Complex.re (intervalIntegral (fun t : ℝ => Set.indicator mask (fun u : ℝ =>
      (Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (w k : ℂ) *
        (fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
          ((k : ℝ) * u))) ^ 2 *
      (fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
        (-(n : ℝ) * u)) t) (0 : ℝ) 1 MeasureTheory.volume) := by
  simpa only [pairMode, phase_eq, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast]
    using wideSkirtOffDiagonalLowerBound n w hw mask hm
