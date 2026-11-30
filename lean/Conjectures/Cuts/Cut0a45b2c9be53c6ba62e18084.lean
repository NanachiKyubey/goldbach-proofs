import Mathlib

open MeasureTheory

-- The B2 coefficient and the wide arcs are those of the verified cut in PR 4720.
-- On even targets the half-period translation sorts products by the parity of their two frequencies.
-- child 1 zh: 在半区间上，用原掩码与半周期平移掩码之和加权，证明相位和通道的积分实部为 o(n)，n 取偶数。
-- child 1 en: For even targets the real half-interval integral of the phase sum against the sum of the two shifted masks is o(n).
-- child 2 zh: 在半区间上，用两个掩码之差加权，证明相位差通道的积分实部为 o(n)。只有两个掩码取值不同的点有贡献。
-- child 2 en: For even targets the real half-interval integral of the phase difference against the mask difference is o(n), supported where the masks disagree.

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cut0a45b2c9be53c6ba62e18084
    (aligned :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        let cut := fun a : ℝ => ⌊(n : ℝ)^a⌋₊
        let U := cut (1/16)
        let B := cut (1/3)
        let τ := fun k : ℕ => ∑ a ∈ k.divisors.filter
          (fun a => cut (1/4) < a ∧ a ≤ B ∧ U < k/a),
          (∑ d ∈ a.divisors.filter (fun d => U < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
            ArithmeticFunction.vonMangoldt (k/a)
        let phase := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
        let S := fun t : ℝ => ∑ k ∈ Finset.range (n+1), (τ k : ℂ)*phase ((k : ℝ)*t)
        let f := fun t : ℝ => S t * S t * phase (-(n : ℝ)*t)
        let mask := ({t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t-(a : ℝ)/(q : ℝ)| ≤ ((256*B*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))} : Set ℝ)ᶜ.indicator
            (fun _ => (1 : ℂ))
        let h : ℝ := 1/2
        |(∫ t in (0 : ℝ)..h, (mask t + mask (t+h)) * (f t + f (t+h))).re| ≤ ε*(n : ℝ))
    (boundary :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        let cut := fun a : ℝ => ⌊(n : ℝ)^a⌋₊
        let U := cut (1/16)
        let B := cut (1/3)
        let τ := fun k : ℕ => ∑ a ∈ k.divisors.filter
          (fun a => cut (1/4) < a ∧ a ≤ B ∧ U < k/a),
          (∑ d ∈ a.divisors.filter (fun d => U < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
            ArithmeticFunction.vonMangoldt (k/a)
        let phase := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
        let S := fun t : ℝ => ∑ k ∈ Finset.range (n+1), (τ k : ℂ)*phase ((k : ℝ)*t)
        let f := fun t : ℝ => S t * S t * phase (-(n : ℝ)*t)
        let mask := ({t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t-(a : ℝ)/(q : ℝ)| ≤ ((256*B*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))} : Set ℝ)ᶜ.indicator
            (fun _ => (1 : ℂ))
        let h : ℝ := 1/2
        |(∫ t in (0 : ℝ)..h, (mask t - mask (t+h)) * (f t - f (t+h))).re| ≤ ε*(n : ℝ)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I);
     have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4);
     have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ);
     have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;
     have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5;
     have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
     have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt;
     have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ);
     have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊;
     have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊;
     have x11 : ℕ → ℕ := fun (x11 : ℕ) => ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊;
     have x12 : ℕ → ℕ → ℝ := fun (x12 x13 : ℕ) => ∑ x14 ∈ x13.divisors with x10 x12 < x14 ∧ x14 ≤ x11 x12 ∧ x9 x12 < x13 / x14, (∑ x15 ∈ x14.divisors with x9 x12 < x15, x8 x15) * (x7 : ℕ → ℝ) (x13 / x14);
     have x13 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x13 : ℕ) (x14 x15 : ℕ → ℝ) => ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x13)ᶜ.indicator (fun (x17 : ℝ) => x2 x13 x14 x17 * x2 x13 x15 x17 * x1 (-(↑x13 : ℝ) * x17)) x16;
     ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → |(x13 x17 (x12 x17) (x12 x17)).re| ≤ x14 * (↑x17 : ℝ) / (2 : ℝ)) := by
  classical
  intro E S Q B H wide Λ μ U B₁ B₂ τ J ε hε
  obtain ⟨N₁, h₁⟩ := aligned (ε/2) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := boundary (ε/2) (half_pos hε)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hen
  let h : ℝ := 1/2
  let D := (wide n)ᶜ
  let m := D.indicator (fun _ => (1 : ℂ))
  let f := fun t : ℝ => S n (τ n) t * S n (τ n) t * E (-(n : ℝ)*t)
  let g := fun t : ℝ => m t * f t
  let alignedTerm := fun t : ℝ => (m t + m (t+h)) * (f t + f (t+h))
  let boundaryTerm := fun t : ℝ => (m t - m (t+h)) * (f t - f (t+h))
  have ha := h₁ n ((le_max_left _ _).trans hn) hen
  have hb := h₂ n ((le_max_right _ _).trans hn) hen
  change |(∫ t in (0 : ℝ)..h, alignedTerm t).re| ≤ ε/2 * (n : ℝ) at ha
  change |(∫ t in (0 : ℝ)..h, boundaryTerm t).re| ≤ ε/2 * (n : ℝ) at hb
  have hD : MeasurableSet D := by
    apply MeasurableSet.compl
    change MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t-(a : ℝ)/(q : ℝ)| ≤ (H n : ℝ)/((q : ℝ)*(n : ℝ))}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hS : Continuous (S n (τ n)) := by dsimp only [S]; fun_prop
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hfShift : Continuous (fun t : ℝ => f (t+h)) := hf.comp (continuous_id.add continuous_const)
  have gated (a b shift : ℝ) (v : ℝ → ℂ) (hv : Continuous v) :
      IntervalIntegrable (fun t => m (t+shift) * v t) volume a b := by
    let T := (fun t : ℝ => t+shift) ⁻¹' D
    have hT : MeasurableSet T := (measurable_id.add measurable_const) hD
    have eqn : (fun t : ℝ => m (t+shift) * v t) = T.indicator v := by
      funext t
      by_cases ht : t+shift ∈ D <;> simp [m, T, Set.indicator, ht]
    rw [eqn, intervalIntegrable_iff]
    exact (hv.intervalIntegrable (μ := volume) a b).def'.indicator hT
  have unshifted (a b : ℝ) (v : ℝ → ℂ) (hv : Continuous v) :
      IntervalIntegrable (fun t => m t * v t) volume a b := by
    simpa only [add_zero] using gated a b 0 v hv
  have hiA : IntervalIntegrable alignedTerm volume 0 h := by
    simp only [alignedTerm, add_mul]
    exact (unshifted 0 h _ (hf.add hfShift)).add (gated 0 h h _ (hf.add hfShift))
  have hiB : IntervalIntegrable boundaryTerm volume 0 h := by
    simp only [boundaryTerm, sub_mul]
    exact (unshifted 0 h _ (hf.sub hfShift)).sub (gated 0 h h _ (hf.sub hfShift))
  have hsplit : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..h, g t + g (t+h) := by
    rw [intervalIntegral.integral_add (unshifted 0 h f hf) (gated 0 h h _ hfShift)]
    rw [intervalIntegral.integral_comp_add_right (f := g)]
    have hEnd : h+h = 1 := by norm_num [h]
    rw [zero_add, hEnd]
    exact (intervalIntegral.integral_add_adjacent_intervals (unshifted 0 h f hf)
      (unshifted h 1 f hf)).symm
  have identity : (∫ t in (0 : ℝ)..h, alignedTerm t) + (∫ t in (0 : ℝ)..h, boundaryTerm t) =
      (2 : ℂ) * (∫ t in (0 : ℝ)..1, g t) := by
    rw [← intervalIntegral.integral_add hiA hiB, hsplit, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [alignedTerm, boundaryTerm, g]
    ring
  have hReal := congrArg Complex.re identity
  simp only [two_mul, Complex.add_re] at hReal
  rw [← two_mul] at hReal
  have hBound := (abs_add_le ((∫ t in (0 : ℝ)..h, alignedTerm t).re)
    ((∫ t in (0 : ℝ)..h, boundaryTerm t).re)).trans (add_le_add ha hb)
  rw [hReal, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hBound
  have hmask : D.indicator f = g := by
    funext t
    by_cases ht : t ∈ D <;> simp [g, m, Set.indicator, ht]
  change |(∫ t in (0 : ℝ)..1, D.indicator f t).re| ≤ ε * (n : ℝ)/2
  rw [hmask]
  linarith only [hBound]
