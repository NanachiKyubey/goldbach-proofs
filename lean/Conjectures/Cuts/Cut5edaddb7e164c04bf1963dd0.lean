import Mathlib

-- child 1 en: Exact finite Fourier cosine identity equating the shifted nonzero mode sum on dyadic primes and short quadratic values to the prime-hit mass.
-- child 1 zh: 将二进素数区间与短二次窗口上的非零余弦模态和精确化归为素数命中加权和的有限傅里叶恒等式。
-- child 2 en: On unbounded dyadic scales the prime-hit mass of n^2+1 in (X, 2X] is at least a fixed positive fraction of the prime-window product count.
-- child 2 zh: 在无界二进尺度上，区间 (X, 2X] 内形如 n^2+1 的素数加权和至少占素数个数与窗口长度乘积的固定正比例。

theorem Conjectures.Cuts.Cut5edaddb7e164c04bf1963dd0
    (h_fourier : ∀ (X : ℕ),
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc X ((2 : ℕ) * X)),
        ∑ n ∈ {m ∈ Finset.range ((2 : ℕ) * X) | m ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * X},
          ∑ k ∈ (Finset.range p).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑k * ↑(n ^ (2 : ℕ) + (1 : ℕ)) / ↑p)) +
      ↑(Finset.filter Nat.Prime (Finset.Ioc X ((2 : ℕ) * X))).card *
        ↑({m ∈ Finset.range ((2 : ℕ) * X) | m ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * X}).card =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc X ((2 : ℕ) * X)),
        ∑ n ∈ {m ∈ Finset.range ((2 : ℕ) * X) | m ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * X},
          if n ^ (2 : ℕ) + (1 : ℕ) = p then (p : ℝ) else (0 : ℝ))
    (h_hit : ∃ (δ : ℝ), (0 : ℝ) < δ ∧ ∀ (B : ℕ), ∃ (X : ℕ), B < X ∧
      δ * (↑(Finset.filter Nat.Prime (Finset.Ioc X ((2 : ℕ) * X))).card *
        ↑({m ∈ Finset.range ((2 : ℕ) * X) | m ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * X}).card) ≤
      ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc X ((2 : ℕ) * X)),
        ∑ n ∈ {m ∈ Finset.range ((2 : ℕ) * X) | m ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * X},
          if n ^ (2 : ℕ) + (1 : ℕ) = p then (p : ℝ) else (0 : ℝ)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1));
      have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2};
      have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card;
      have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5);
      ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ -((1 : ℝ) - x5) * x3 x7 ≤ x4 x7) := by
  dsimp only
  obtain ⟨δ, hδ, h2⟩ := h_hit
  refine ⟨δ, hδ, fun B => ?_⟩
  obtain ⟨X, hBX, hle⟩ := h2 B
  refine ⟨X, hBX, ?_⟩
  have hid := h_fourier X
  linarith
