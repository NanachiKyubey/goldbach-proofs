import Mathlib

-- child 1 en: Unconditional majorization for the prime exponential sum when the saving parameter eta is at least 5/4.
-- child 1 zh: 当指数容差参数 eta 不小于 5/4 时，证明素数指数和的无条件控制上界。
-- child 2 en: Deep minor-arc 3/4 + eta power saving for the prime exponential sum outside wide arcs in the small-eta regime 0 < eta < 5/4.
-- child 2 zh: 在参数区间 0 < eta < 5/4 内，证明宽主弧之外素数指数和的 3/4 + eta 次幂节省上界。

theorem Conjectures.Cuts.Cut62abf955b46a403f7cb7f53f
    (h_large :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t));
      ∀ (η : ℝ), (5 / 4 : ℝ) ≤ η → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → ∀ (t : ℝ), ‖S n w t‖ ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + η))
    (h_small :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t));
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2;
      let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊;
      let H := fun n : ℕ => 256 * Q₁ n * Q n;
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
      ∀ η : ℝ, 0 < η → η < (5 / 4 : ℝ) → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖S n w t‖ ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + η)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t));
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2;
      let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊;
      let H := fun n : ℕ => 256 * Q₁ n * Q n;
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))};
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖S n w t‖ ≤ (n : ℝ) ^ (3 / 4 + η)) := by
  dsimp only
  intro η hη
  rcases le_or_gt (5 / 4 : ℝ) η with hge | hlt
  · obtain ⟨N, hN⟩ := h_large η hge
    exact ⟨N, fun n hn t _ht _hw => hN n hn t⟩
  · exact h_small η hη hlt
