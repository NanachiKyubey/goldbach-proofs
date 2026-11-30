import Mathlib

-- child 1 zh: 三次多项式八阶矩的折半节省估计：积分不超过 C |A|^5 N^(e/2)。
-- child 1 en: Halved-saving eighth-moment bound for cubic polynomials: the integral is at most C |A|^5 N^(e/2).
-- child 2 zh: 对 N>=2 与 e>0，有 N^(e/2) <= N^e。
-- child 2 en: For N >= 2 and e > 0 one has N^(e/2) <= N^e.

theorem Conjectures.Cuts.Cut3d93405a4dc260037034b5e1
    (h₁ : ∀ (P : Polynomial ℤ), P.natDegree = (3 : ℕ) → ∀ (e : ℝ), (0 : ℝ) < e →
      ∃ C₁ : ℝ, (0 : ℝ) < C₁ ∧ ∀ (N : ℕ), (2 : ℕ) ≤ N → ∀ A ⊆ Finset.Icc (1 : ℕ) N,
        ∫ t in (0 : ℝ)..(1 : ℝ),
          ‖(∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑n) P) * ↑t))‖ ^ (8 : ℕ)
          ≤ C₁ * (↑N : ℝ) ^ (e / 2) * (↑A.card : ℝ) ^ (5 : ℕ))
    (h₂ : ∀ (N : ℕ), (2 : ℕ) ≤ N → ∀ (e : ℝ), (0 : ℝ) < e → (↑N : ℝ) ^ (e / 2) ≤ (↑N : ℝ) ^ e)
    : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) := by
  intro P hP e he
  obtain ⟨C₁, hC₁, hmain⟩ := h₁ P hP e he
  refine ⟨C₁, hC₁, ?_⟩
  intro N hN A hA
  have hb := hmain N hN A hA
  have hx : (↑N : ℝ) ^ (e / 2) ≤ (↑N : ℝ) ^ e := h₂ N hN e he
  have hcard : (0 : ℝ) ≤ (↑A.card : ℝ) ^ (5 : ℕ) := pow_nonneg (Nat.cast_nonneg _) 5
  have hstep : C₁ * (↑N : ℝ) ^ (e / 2) ≤ C₁ * (↑N : ℝ) ^ e :=
    mul_le_mul_of_nonneg_left hx (le_of_lt hC₁)
  calc ∫ t in (0 : ℝ)..(1 : ℝ),
        ‖(∑ n ∈ A, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑n) P) * ↑t))‖ ^ (8 : ℕ)
      ≤ C₁ * (↑N : ℝ) ^ (e / 2) * (↑A.card : ℝ) ^ (5 : ℕ) := hb
    _ ≤ C₁ * (↑N : ℝ) ^ e * (↑A.card : ℝ) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_right hstep hcard
