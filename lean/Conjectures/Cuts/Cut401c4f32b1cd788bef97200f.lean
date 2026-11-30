import Mathlib

-- child 1 zh: 对原共振窄弧上的平滑素数权，统一控制允许尺度和频移内的二次能量。
-- child 1 en: Bound the smooth prime-weight energy on the original resonant cells uniformly over the indicated scales and shifts.
-- child 2 zh: 将上述平滑频移族的能量界搬运到同一共振窄弧上的锐截断 von Mangoldt 权。
-- child 2 en: Transfer the smooth shifted energy bound to the sharp von Mangoldt energy on the same resonant cells.
theorem Conjectures.Cuts.Cut401c4f32b1cd788bef97200f
  (hsmooth :
    let E (N : ℕ) (Y : ℝ) (j : ℤ) (w c : ℕ → ℝ) :=
      let J := max 1 (Nat.log 2 N / 2)
      let Q := ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊
      let S (f : ℕ → ℂ) (t : ℝ) :=
        ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), f n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      ∫ t : ℝ in 0..1,
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
          ({t : ℝ | |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * N)} ∩
            {t : ℝ | (1 / 2 : ℝ) <
              (∑ i ∈ Finset.range J, Real.cos (2 * Real.pi * (2 : ℝ) ^ (i + 1) * t)) / J}).indicator
            (fun t => ‖S (fun n => ((w n * c n : ℝ) : ℂ)) (t + (j : ℝ) / Y) -
              (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
                S (fun n => (w n : ℂ)) (t - (a : ℝ) / q + (j : ℝ) / Y)‖ ^ 2) t
    ∃ w : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n w) ∧ Function.support w ⊆ Set.Ioo 0 1 ∧
      (∀ t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), w t = 1) ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧ ∃ X : ℕ, ∀ N ≥ X,
      ∀ (Y : ℝ), (N : ℝ) ^ (999 / 1000 : ℝ) / 16 ≤ Y → Y ≤ 4 * (N : ℝ) + 4 →
        ∀ (j : ℤ), |(j : ℝ)| ≤ (N : ℝ) ^ (1 / 500 : ℝ) →
          E N Y j (fun n => w ((n : ℝ) / Y)) (fun n => if n.Prime then Real.log n else 0) ≤
            (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 10)
  (hsharp :
    let E (N : ℕ) (Y : ℝ) (j : ℤ) (w c : ℕ → ℝ) :=
      let J := max 1 (Nat.log 2 N / 2)
      let Q := ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊
      let S (f : ℕ → ℂ) (t : ℝ) :=
        ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), f n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      ∫ t : ℝ in 0..1,
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
          ({t : ℝ | |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * N)} ∩
            {t : ℝ | (1 / 2 : ℝ) <
              (∑ i ∈ Finset.range J, Real.cos (2 * Real.pi * (2 : ℝ) ^ (i + 1) * t)) / J}).indicator
            (fun t => ‖S (fun n => ((w n * c n : ℝ) : ℂ)) (t + (j : ℝ) / Y) -
              (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
                S (fun n => (w n : ℂ)) (t - (a : ℝ) / q + (j : ℝ) / Y)‖ ^ 2) t
    ∀ w : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n w) → Function.support w ⊆ Set.Ioo 0 1 →
      (∀ t ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), w t = 1) →
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      ∀ C : ℝ, 0 < C → ∃ X : ℕ, ∀ N ≥ X,
        (∀ (Y : ℝ), (N : ℝ) ^ (999 / 1000 : ℝ) / 16 ≤ Y → Y ≤ 4 * (N : ℝ) + 4 →
        ∀ (j : ℤ), |(j : ℝ)| ≤ (N : ℝ) ^ (1 / 500 : ℝ) →
          E N Y j (fun n => w ((n : ℝ) / Y)) (fun n => if n.Prime then Real.log n else 0) ≤
            (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 10) →
        E N (N : ℝ) 0 (fun _ => 1) ArithmeticFunction.vonMangoldt ≤
          (N : ℝ) / (C * (1 + Real.log (N : ℝ)) ^ 2)) :
  (
∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x5 : ℕ := ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x6 : Set ℝ := {x6 : ℝ | (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range x4, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑x4 : ℝ)};     have x7 : (ℕ → ℂ) → ℝ → ℂ := fun (x7 : ℕ → ℂ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x2 + (1 : ℕ)), x7 x9 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I);     ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x9 ∈ Finset.Icc (1 : ℕ) x5, ∑ x10 ∈ Finset.range (x9 + (1 : ℕ)) with x10.Coprime x9, ({x11 : ℝ | |x11 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x5 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))} ∩ x6).indicator (fun (x11 : ℝ) => ‖x7 (fun (x12 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ)) x11 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℂ) / (↑x9.totient : ℂ) * x7 (fun (x12 : ℕ) => (1 : ℂ)) (x11 - (↑x10 : ℝ) / (↑x9 : ℝ))‖ ^ (2 : ℕ)) x8 ≤ (↑x2 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x2 : ℝ)) ^ (2 : ℕ))
) := by
  obtain ⟨w, hw, hs, hflat, hrange, X, hX⟩ := hsmooth
  obtain ⟨Y, hY⟩ := hsharp w hw hs hflat hrange 1600000 (by norm_num)
  refine ⟨max X Y, ?_⟩
  intro N hN
  have h := hY N ((le_max_right X Y).trans hN) (hX N ((le_max_left X Y).trans hN))
  simpa only [Nat.floor_natCast, Int.cast_zero, zero_div, add_zero, one_mul, Complex.ofReal_one] using h


