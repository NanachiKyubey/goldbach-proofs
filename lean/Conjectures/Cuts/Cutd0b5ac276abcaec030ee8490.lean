import Mathlib

-- child 1 zh: 小素数段（p ≤ x^(1/3)）：不依赖 GRH，由 Chebyshev 上界控制特征加权素数和不超过 log 4 · x^(1/3)。
-- child 1 en: Small prime range (p <= x^(1/3)): unconditionally bound the character-weighted prime sum by log 4 * x^(1/3) via Chebyshev's upper bound.
-- child 2 zh: 素数平方段（n = p^2 ≤ x）：不依赖 GRH，将素数平方贡献归约到 θ(√x) 并控制不超过 log 4 · √x。
-- child 2 en: Prime square contribution (n = p^2 <= x): unconditionally reduce the prime-square sum to theta(sqrt x) and bound it by log 4 * sqrt x.
-- child 3 zh: 三次及以上素数幂尾项（k ≥ 3）：不依赖 GRH，控制非素数且非素数平方的 von Mangoldt 特征和不超过 (3/2) · √x。
-- child 3 en: Higher prime power tail (k >= 3): unconditionally bound the non-prime, non-prime-square von Mangoldt character sum by (3/2) * sqrt x.
-- child 4 zh: 主素数和段（x^(1/3) < p ≤ x）：在 GRH 假设下，对奇本原特征的剩余主素数和给出扣除前述初等尾项预算后的核心上界。
-- child 4 en: Main prime sum (x^(1/3) < p <= x): under GRH, bound the remaining prime sum for odd primitive characters within the parent budget minus the elementary tail bounds.

theorem Conjectures.Cuts.Cutd0b5ac276abcaec030ee8490
    (h₁ : ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (100 : ℝ) ≤ x →
      ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        Real.log (4 : ℝ) * x ^ ((1 : ℝ) / (3 : ℝ)))
    (h₂ : ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (100 : ℝ) ≤ x →
      ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        Real.log (4 : ℝ) * Real.sqrt x)
    (h₃ : ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (100 : ℝ) ≤ x →
      ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        (3 / 2 : ℝ) * Real.sqrt x)
    (h₄ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
        DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (100 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ q → (q : ℝ) < Real.sqrt x →
        χ.IsPrimitive → χ ≠ (1 : DirichletCharacter ℂ q) → χ.Odd →
        ‖∑ n ∈ (Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) -
            Real.log (4 : ℝ) * x ^ ((1 : ℝ) / (3 : ℝ)) -
            Real.log (4 : ℝ) * Real.sqrt x - (3 / 2 : ℝ) * Real.sqrt x) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → x5.Odd → ‖∑ x13 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x13) * x5 ↑x13‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q _ χ hx hx8 hq hqx hprim hne hodd
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hle_rpow : x ^ ((1 : ℝ) / (3 : ℝ)) ≤ x := by
    have h1 : x ^ ((1 : ℝ) / (3 : ℝ)) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    simpa using h1
  have hfl_le : ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_mono hle_rpow
  have hsplit_prime :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f n) +
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n), f n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime f).symm
  have hsplit_p_range :
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f n =
        (∑ n ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime, f n) +
        (∑ n ∈ (Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime, f n) := by
    have hunion :
        (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
          (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime ∪
          (Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h3 : n ≤ ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊
        · exact Or.inl ⟨⟨h1, h3⟩, hp⟩
        · exact Or.inr ⟨⟨Nat.lt_of_not_ge h3, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 hfl_le⟩, hp⟩
        · exact ⟨⟨hp.one_le, h2⟩, hp⟩
    have hdisj :
        Disjoint
          ((Finset.Icc 1 ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime)
          ((Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsplit_np :
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n), f n =
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n), f n) +
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)), f n) := by
    have hunion :
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n) =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n) ∪
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hn, hnp⟩
        by_cases hsq : Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n
        · exact Or.inl ⟨hn, hsq⟩
        · exact Or.inr ⟨hn, hnp, hsq⟩
      · rintro (⟨hn, hsq⟩ | ⟨hn, hnp, _⟩)
        · refine ⟨hn, ?_⟩
          intro hp
          have h1 : n = n.sqrt * n.sqrt := hsq.2.symm.trans (pow_two n.sqrt)
          rw [h1, Nat.prime_mul_iff] at hp
          rcases hp with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · exact hsq.1.ne_one hEq
          · exact hsq.1.ne_one hEq
        · exact ⟨hn, hnp⟩
    have hdisj :
        Disjoint
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n))
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      exact hn2.2.2 hn1.2
    rw [hunion, Finset.sum_union hdisj]
  have hsum :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
        (∑ n ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime, f n) +
        (∑ n ∈ (Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime, f n) +
        ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n), f n) +
         (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)), f n)) := by
    rw [hsplit_prime, hsplit_p_range, hsplit_np]
  have hnorm :
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
        ‖∑ n ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊).filter Nat.Prime, f n‖ +
        ‖∑ n ∈ (Finset.Ioc ⌊x ^ ((1 : ℝ) / (3 : ℝ))⌋₊ ⌊x⌋₊).filter Nat.Prime, f n‖ +
        ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n), f n‖ +
        ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)), f n‖ := by
    rw [hsum]
    calc
      ‖_ + _ + (_ + _)‖ ≤ ‖_ + _‖ + ‖_ + _‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = _ := by ring
  have b1 := h₁ x q χ hx
  have b2 := h₂ x q χ hx
  have b3 := h₃ x q χ hx
  have b4 := h₄ hGRH x q χ hx hx8 hq hqx hprim hne hodd
  linarith
