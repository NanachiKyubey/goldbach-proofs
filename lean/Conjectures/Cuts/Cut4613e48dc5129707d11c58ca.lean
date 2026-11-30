import Mathlib

-- The coefficient and window definitions follow the verified parent reduction in PR 4160.
-- child 1 zh: 对每个固定正截断高度，比较同一起点的根号窗与长窗。截断能量均值的单侧误差趋于零。
-- child 1 en: For each fixed positive cap, the excess of the capped energy mean on the short window over the long window tends to zero.
-- child 2 zh: 在所有充分大的偶数起点上，归一化系数的四次方在根号窗内的平均有统一常数上界。
-- child 2 en: The short-window fourth moment of the normalized coefficient is uniformly bounded at all sufficiently large even starting points.

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cut4613e48dc5129707d11c58ca
    (boundedComparison :
      let energy : ℕ → ℝ :=
        let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
        let U := fun n => B n (1/16)
        let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
        let w := fun (n l h m : ℕ) =>
          ∑ a ∈ (Nat.divisors m).filter (fun a => l < a ∧ a ≤ h ∧ U n < m/a),
            (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
              ArithmeticFunction.vonMangoldt (m/a)
        let S := fun (n l h : ℕ) (t : ℝ) =>
          ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
        let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
          Nat.Coprime a q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
            ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
        let J := fun n : ℕ => intervalIntegral (fun t => (wide n)ᶜ.indicator
          (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*E (-(n : ℝ)*x)) t)
          (0 : ℝ) 1 MeasureTheory.volume
        fun n : ℕ => (‖J n‖/(n : ℝ))^2
      let capped := fun (k : ℝ) (n h : ℕ) =>
        (∑ j ∈ Finset.range (h+1), min (energy (n + 2*j)) k) / ((h+1 : ℕ) : ℝ)
      ∀ k : ℝ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        capped k n n.sqrt ≤ capped k n n + ε)
    (fourthMoment :
      let energy : ℕ → ℝ :=
        let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
        let U := fun n => B n (1/16)
        let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
        let w := fun (n l h m : ℕ) =>
          ∑ a ∈ (Nat.divisors m).filter (fun a => l < a ∧ a ≤ h ∧ U n < m/a),
            (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
              ArithmeticFunction.vonMangoldt (m/a)
        let S := fun (n l h : ℕ) (t : ℝ) =>
          ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
        let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
          Nat.Coprime a q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
            ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
        let J := fun n : ℕ => intervalIntegral (fun t => (wide n)ᶜ.indicator
          (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*E (-(n : ℝ)*x)) t)
          (0 : ℝ) 1 MeasureTheory.volume
        fun n : ℕ => (‖J n‖/(n : ℝ))^2
      ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
        (∑ j ∈ Finset.range (n.sqrt+1), (energy (n + 2*j))^2) / ((n.sqrt+1 : ℕ) : ℝ) ≤ B) :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
     have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
     have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
     have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
     have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
     have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
     have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8;
     have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ);
     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ);
     ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x9 x13 x13.sqrt ≤ x9 x13 x13 + x10) := by
  let energy : ℕ → ℝ :=
    let B := fun (n : ℕ) (p : ℝ) => ⌊(n : ℝ)^p⌋₊
    let U := fun n => B n (1/16)
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
    let w := fun (n l h m : ℕ) =>
      ∑ a ∈ (Nat.divisors m).filter (fun a => l < a ∧ a ≤ h ∧ U n < m/a),
        (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n l h : ℕ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n+1), (w n l h k : ℂ)*E ((k : ℝ)*t)
    let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n (1/3) ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t-(a : ℝ)/(q : ℝ)| ≤
        ((256*B n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*(n : ℝ))}
    let J := fun n : ℕ => intervalIntegral (fun t => (wide n)ᶜ.indicator
      (fun x => S n (U n) (B n (1/4)) x*S n (B n (1/3)) (B n (2/3)) x*E (-(n : ℝ)*x)) t)
      (0 : ℝ) 1 MeasureTheory.volume
    fun n : ℕ => (‖J n‖/(n : ℝ))^2
  let mean (f : ℝ → ℝ) (n h : ℕ) : ℝ :=
    (∑ j ∈ Finset.range (h+1), f (energy (n + 2*j))) / ((h+1 : ℕ) : ℝ)
  change ∀ k : ℝ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
    mean (fun x => min x k) n n.sqrt ≤ mean (fun x => min x k) n n + ε at boundedComparison
  change ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
    mean (fun x => x^2) n n.sqrt ≤ B at fourthMoment
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → mean id n n.sqrt ≤ mean id n n + ε
  obtain ⟨B, hB, momentStart, hMoment⟩ := fourthMoment
  intro ε hε
  have halfPositive : 0 < ε / 2 := half_pos hε
  let k := B / (ε / 2)
  have hk : 0 < k := div_pos hB halfPositive
  have budget : k * (ε / 2) = B := div_mul_cancel₀ B halfPositive.ne'
  obtain ⟨capStart, hCompare⟩ := boundedComparison k hk (ε/2) halfPositive
  refine ⟨max momentStart capStart, ?_⟩
  intro n hn hnEven
  have hs := hCompare n ((le_max_right _ _).trans hn) hnEven
  have hm := hMoment n ((le_max_left _ _).trans hn) hnEven
  have pointwise (x : ℝ) : k * x ≤ k * min x k + x^2 := by
    by_cases hx : x ≤ k
    · rw [min_eq_left hx]
      linarith only [sq_nonneg x]
    · rw [min_eq_right (lt_of_not_ge hx).le]
      nlinarith only [sq_nonneg (x-k), sq_nonneg k, sq_nonneg x]
  have truncation (h : ℕ) :
      k * mean id n h ≤ k * mean (fun x => min x k) n h + mean (fun x => x^2) n h := by
    have summed :
        (∑ j ∈ Finset.range (h+1), k * energy (n + 2*j)) ≤
          ∑ j ∈ Finset.range (h+1), (k * min (energy (n + 2*j)) k + (energy (n + 2*j))^2) :=
      Finset.sum_le_sum fun j _ => pointwise (energy (n + 2*j))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at summed
    have divided := div_le_div_of_nonneg_right summed (show 0 ≤ ((h+1 : ℕ) : ℝ) by positivity)
    simpa only [mean, id_eq, add_div, mul_div_assoc] using divided
  have shortLoss : mean id n n.sqrt ≤ mean (fun x => min x k) n n.sqrt + ε/2 := by
    apply (mul_le_mul_iff_right₀ hk).mp
    calc
      _ ≤ k * mean (fun x => min x k) n n.sqrt + mean (fun x => x^2) n n.sqrt := truncation _
      _ ≤ k * mean (fun x => min x k) n n.sqrt + B := add_le_add (le_refl (k * mean (fun x => min x k) n n.sqrt)) hm
      _ = _ := by rw [mul_add, budget]
  have longCap : mean (fun x => min x k) n n ≤ mean id n n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun j _ => min_le_left (energy (n + 2*j)) k
  linarith only [shortLoss, hs, longCap]
