import Mathlib

open MeasureTheory

-- child 1 zh: 对任意整频率的全周期八阶矩，从删掉至多 C 倍阈值个指标后的集合估计推出原集合估计；保持同一 η，常数取 (2C) 的四次方与 256D 的较大者。
-- child 1 en: Transfer the full-period eighth-moment estimate from a retained set to the original set after at most C times the threshold many deletions, with the same eta and constant max of the fourth power of twice C and 256 times D.
-- child 2 zh: 对每个允许的四次值窗口选一个统一的可删集合，其大小至多为 C 倍阈值；对与它不交且大于原阈值的所有相容例外子集证明素数相关界。
-- child 2 en: In each admissible quartic window choose a single deletion set of size at most C times the threshold and establish the correlation bound for all compatible exceptional subsets disjoint from it and strictly above the original threshold.

theorem Conjectures.Cuts.Cut2084ce6fad20276605c74661
    (transfer : ∀ (M : ℕ) (η C D : ℝ) (A E : Finset ℕ) (F : ℕ → ℤ),
      let T := (M : ℝ) ^ (1 / 2 + η / 4 : ℝ)
      let K := fun S : Finset ℕ => ∫ t in Set.Icc (0 : ℝ) 1,
        ‖∑ n ∈ S, Complex.exp ((F n : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))‖ ^ (8 : ℕ)
      2 ≤ M → 0 < η → 1 ≤ C → 1 ≤ D → (E.card : ℝ) ≤ C * T →
      (T < ((A \ E).card : ℝ) →
        ((A \ E).card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * K (A \ E)) →
      (A.card : ℝ) ^ (8 : ℕ) ≤ max ((2 * C) ^ (4 : ℕ)) (256 * D) *
        (M : ℝ) ^ (2 + η) * K A)
    (retained : ∀ (P : Polynomial ℤ) (k : ℕ) (η : ℝ),
      (P.natDegree = 4 ∧ 0 < P.leadingCoeff ∧ 0 < η) →
      ∃ (C D : ℝ) (M₀ : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ ∀ (M X d a b : ℕ),
        (M₀ ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ 16 * (2 * P.leadingCoeff.natAbs + 1) * M^4 ∧
          2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M)^k ∧ a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d) →
        let T := (M : ℝ) ^ (1/2 + η/4 : ℝ)
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * T ∧
        ∀ B ⊆ Finset.Ico M (2*M), Disjoint B E → T < (B.card : ℝ) →
          (∀ n ∈ B, let m := 2 * P.eval (n : ℤ)
            (X : ℤ) < 2 * m ∧ m ≤ X ∧ (d : ℤ) ∣ m - a - b ∧
              ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a) →
          (B.card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * ∫ t in Set.Icc (0 : ℝ) 1,
            ‖∑ n ∈ B, Complex.exp (((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) * (t : ℂ))‖ ^ (8 : ℕ)) :
    (∀ (x1 : Polynomial ℤ) (x2 : ℕ) (x3 : ℝ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       (0 : ℝ) < x3 →         ∃ (x7 : ℝ),           (1 : ℝ) ≤ x7 ∧             ∃ (x8 : ℕ),               ∀ (x9 x10 x11 x12 x13 : ℕ) (x14 : Finset ℕ),                 x8 ≤ x9 ∧ (2 : ℕ) ≤ x9 ∧ x9 ^ (4 : ℕ) ≤ x10 ∧ x10 ≤ (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ)) * x9 ^ (4 : ℕ) ∧ (2 : ℕ) ≤ x11 ∧ (↑x11 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ x2 ∧ x12 < x11 ∧ x13 < x11 ∧ x12.Coprime x11 ∧ x13.Coprime x11 ∧ x14 ⊆ Finset.Ico x9 ((2 : ℕ) * x9) →                   (∀ x16 ∈ x14,                       have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x16 : ℤ) x1;                       (↑x10 : ℤ) < (2 : ℤ) * x18 ∧ x18 ≤ (↑x10 : ℤ) ∧ (↑x11 : ℤ) ∣ x18 - (↑x12 : ℤ) - (↑x13 : ℤ) ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ (↑x19 : ℤ) + (↑x20 : ℤ) = x18 ∧ x19 % x11 = x12) →                     (↑x9 : ℝ) ^ ((1 / 2 : ℝ) + x3 / (4 : ℝ)) < (↑x14.card : ℝ) → (↑x14.card : ℝ) ^ (8 : ℕ) ≤ x7 * (↑x9 : ℝ) ^ ((2 : ℝ) + x3) * ∫ (x18 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x19 ∈ x14, Complex.exp ((↑(-((2 : ℤ) * Polynomial.eval (↑x19 : ℤ) x1)) : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x18 : ℂ))‖ ^ (8 : ℕ)) := by
  intro P k η deg lead eta
  obtain ⟨C, D, M₀, hC, hD, perWindow⟩ := retained P k η ⟨deg, lead, eta⟩
  refine ⟨max ((2 * C) ^ (4 : ℕ)) (256 * D), ?_, M₀, ?_⟩
  · exact (show 1 ≤ 256 * D by linarith).trans (le_max_right _ _)
  intro M X d a b A params bad _
  obtain ⟨hm, m₂, xlo, xhi, d₂, dlog, ha, hb, ac, bc, box⟩ := params
  obtain ⟨E, cap, bound⟩ := perWindow M X d a b ⟨hm, m₂, xlo, xhi, d₂, dlog, ha, hb, ac, bc⟩
  apply transfer M η C D A E (fun n => -(2 * P.eval (n : ℤ))) m₂ eta hC hD cap
  intro large
  have sub : A \ E ⊆ A := Finset.sdiff_subset
  apply bound (A \ E) (sub.trans box) (Finset.disjoint_left.mpr
    (fun _ h => (Finset.mem_sdiff.mp h).2)) large
  exact fun n hn => bad n (sub hn)
