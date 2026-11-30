import Mathlib

open Filter Set MeasureTheory

theorem Conjectures.Cuts.Cutb1d27f1d121c7d53ed547614
    (hsmooth :
      let E (N M Y : ℕ) (j : ℤ) (w c : ℕ → ℝ) :=
        let J := max 1 (Nat.log 2 N / 2)
        let Q := ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊
        let S (f : ℕ → ℂ) (t : ℝ) :=
          ∑ n ∈ Finset.range (Y+1), f n *
            Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
        ∫ t : ℝ in 0..1,
          ∑ q ∈ Finset.Icc 1 Q with q / 2^(q.factorization 2) ≤ (Nat.log 2 (N+2))^M,
            ∑ a ∈ Finset.range (q+1) with a.Coprime q,
              ({t : ℝ | |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * N)} ∩
               {t : ℝ | (1/2 : ℝ) <
                 (∑ i ∈ Finset.range J, Real.cos (2 * Real.pi * (2 : ℝ) ^ (i+1) * t)) / J}).indicator
                (fun t => ‖S (fun n => ((w n * c n : ℝ) : ℂ)) (t + (j : ℝ) / Y) -
                  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
                    S (fun n => (w n : ℂ)) (t - (a : ℝ) / q + (j : ℝ) / Y)‖^2) t
      ∃ w : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n w) ∧ Function.support w ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (1/8 : ℝ) (7/8), w t = 1) ∧ (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
        ∀ M : ℕ, ∃ X : ℕ, ∀ N ≥ X,
          ∀ Y : ℕ, (N : ℝ)^(999/1000 : ℝ)/16 ≤ (Y : ℝ) → Y ≤ 4*N+4 →
            ∀ j : ℤ, j.natAbs ≤ ⌊(N : ℝ)^(1/500 : ℝ)⌋₊ →
              E N M Y j (fun n => w ((n : ℝ)/Y)) (fun n => if n.Prime then Real.log n else 0) ≤
                (N : ℝ)/(1+Real.log (N : ℝ))^10)
    (hsharp :
      let E (N M Y : ℕ) (j : ℤ) (w c : ℕ → ℝ) :=
        let J := max 1 (Nat.log 2 N / 2)
        let Q := ⌊(N : ℝ) ^ (2 / 7 : ℝ)⌋₊
        let S (f : ℕ → ℂ) (t : ℝ) :=
          ∑ n ∈ Finset.range (Y+1), f n *
            Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
        ∫ t : ℝ in 0..1,
          ∑ q ∈ Finset.Icc 1 Q with q / 2^(q.factorization 2) ≤ (Nat.log 2 (N+2))^M,
            ∑ a ∈ Finset.range (q+1) with a.Coprime q,
              ({t : ℝ | |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * N)} ∩
               {t : ℝ | (1/2 : ℝ) <
                 (∑ i ∈ Finset.range J, Real.cos (2 * Real.pi * (2 : ℝ) ^ (i+1) * t)) / J}).indicator
                (fun t => ‖S (fun n => ((w n * c n : ℝ) : ℂ)) (t + (j : ℝ) / Y) -
                  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
                    S (fun n => (w n : ℂ)) (t - (a : ℝ) / q + (j : ℝ) / Y)‖^2) t
      ∀ (w : ℝ → ℝ), Function.support w ⊆ Ioo 0 1 →
        (∀ t ∈ Icc (1/8 : ℝ) (7/8), w t = 1) → (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        ∀ (C : ℝ), 0 < C → ∀ M : ℕ, ∃ X : ℕ, ∀ N ≥ X,
          (∀ Y : ℕ, (N : ℝ)^(999/1000 : ℝ)/16 ≤ (Y : ℝ) → Y ≤ 4*N+4 →
            ∀ j : ℤ, j.natAbs ≤ ⌊(N : ℝ)^(1/500 : ℝ)⌋₊ →
              E N M Y j (fun n => w ((n : ℝ)/Y)) (fun n => if n.Prime then Real.log n else 0) ≤
                (N : ℝ)/(1+Real.log (N : ℝ))^10) →
          E N M N 0 (fun _ => 1) ArithmeticFunction.vonMangoldt ≤
            (N : ℝ)/(C*(1+Real.log (N : ℝ))^2)) :
    ∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ));       have x6 : ℕ := ⌊(↑x3 : ℝ) ^ (2 / 7 : ℝ)⌋₊;       have x7 : Set ℝ := {x7 : ℝ | (1 / 2 : ℝ) < (∑ x8 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / (↑x5 : ℝ)};       have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);       ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x6 with x10 / (2 : ℕ) ^ (x10.factorization : ℕ → ℕ) (2 : ℕ) ≤ Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ x1, ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x6 : ℝ) / ((↑x10 : ℝ) * (↑x3 : ℝ))} ∩ x7).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ)) x12 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (1 : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ))‖ ^ (2 : ℕ)) x9 ≤ (↑x3 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x3 : ℝ)) ^ (2 : ℕ)) := by
  intro M
  obtain ⟨w,_,hs,hflat,hBounds,hSm⟩ := hsmooth
  obtain ⟨X,hX⟩ := hSm M
  obtain ⟨T,hT⟩ := hsharp w hs hflat hBounds 3200000 (by norm_num) M
  refine ⟨max X T,?_⟩
  intro N hN
  have h := hT N ((le_max_right X T).trans hN) (hX N ((le_max_left X T).trans hN))
  simpa only [Int.cast_zero, zero_div, add_zero, one_mul, Complex.ofReal_one] using h
