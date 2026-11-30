import Mathlib

-- child 1 en: Explicit optimal 2p-point no-three-in-line configurations for the small prime side lengths two and three.
-- child 1 zh: 针对小素数边长 p=2 与 p=3 构造达到 2p 个格点的显式无三点共线集合。
-- child 2 en: Uniform linear margin above 3p/2 for no-three-in-line subsets across all primes strictly greater than three.
-- child 2 zh: 对所有严格大于 3 的素数边长 p 建立格点无三点共线子集规模超过 3p/2 的统一正比例下界。

theorem Conjectures.Cuts.Cut5256ab4b7d337ec2dbf5ce5a
    (h_small : ∃ (d : ℝ), (0 : ℝ) < d ∧ ∀ (p : ℕ), Nat.Prime p → p ≤ (3 : ℕ) →
      ∃ (S : Finset (ℕ × ℕ)),
        ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((↑b.1 : ℤ) - (↑a.1 : ℤ)) * ((↑c.2 : ℤ) - (↑a.2 : ℤ)) ≠ ((↑b.2 : ℤ) - (↑a.2 : ℤ)) * ((↑c.1 : ℤ) - (↑a.1 : ℤ))) ∧
        ((3 / 2 : ℝ) + d) * (↑p : ℝ) ≤ (↑S.card : ℝ))
    (h_large : ∃ (d : ℝ), (0 : ℝ) < d ∧ ∀ (B p : ℕ), B < p → (3 : ℕ) < p → Nat.Prime p →
      ∃ (S : Finset (ℕ × ℕ)),
        ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((↑b.1 : ℤ) - (↑a.1 : ℤ)) * ((↑c.2 : ℤ) - (↑a.2 : ℤ)) ≠ ((↑b.2 : ℤ) - (↑a.2 : ℤ)) * ((↑c.1 : ℤ) - (↑a.1 : ℤ))) ∧
        ((3 / 2 : ℝ) + d) * (↑p : ℝ) ≤ (↑S.card : ℝ)) :
    (have x1 : ℕ → Finset (ℕ × ℕ) → Prop := fun (x1 : ℕ) (x2 : Finset (ℕ × ℕ)) =>
        (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) ∧
        ∀ x3 ∈ x2, ∀ x5 ∈ x2, ∀ x7 ∈ x2, x3 ≠ x5 → x3 ≠ x7 → x5 ≠ x7 →
          ((↑x5.1 : ℤ) - (↑x3.1 : ℤ)) * ((↑x7.2 : ℤ) - (↑x3.2 : ℤ)) ≠ ((↑x5.2 : ℤ) - (↑x3.2 : ℤ)) * ((↑x7.1 : ℤ) - (↑x3.1 : ℤ));
      ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 x4 : ℕ), x3 < x4 → Nat.Prime x4 → ∃ (x7 : Finset (ℕ × ℕ)), x1 x4 x7 ∧ ((3 / 2 : ℝ) + x2) * (↑x4 : ℝ) ≤ (↑x7.card : ℝ)) := by
  dsimp only
  obtain ⟨d1, hd1, hs⟩ := h_small
  obtain ⟨d2, hd2, hl⟩ := h_large
  refine ⟨min d1 d2, lt_min hd1 hd2, fun B p hBp hp => ?_⟩
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rcases le_or_gt p 3 with hle | hgt
  · obtain ⟨S, hval, hcard⟩ := hs p hp hle
    refine ⟨S, hval, ?_⟩
    have hm : ((3 / 2 : ℝ) + min d1 d2) * (p : ℝ) ≤ ((3 / 2 : ℝ) + d1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left d1 d2]) hp_nonneg
    exact hm.trans hcard
  · obtain ⟨S, hval, hcard⟩ := hl B p hBp hgt hp
    refine ⟨S, hval, ?_⟩
    have hm : ((3 / 2 : ℝ) + min d1 d2) * (p : ℝ) ≤ ((3 / 2 : ℝ) + d2) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right d1 d2]) hp_nonneg
    exact hm.trans hcard
