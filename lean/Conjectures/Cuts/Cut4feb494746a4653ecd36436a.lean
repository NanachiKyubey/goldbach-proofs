import Mathlib

-- child 1 zh: 任意有限网格点集都可删去至多字典序严格递增的共线三元组数个点，得到无三点共线的子集。
-- child 1 en: Every finite grid set has a subset with no three collinear points, obtained by deleting at most as many points as there are lexicographically increasing collinear triples.
-- child 2 zh: 存在 d > 0，使得对每个充分大的模 4 余 1 的素数 q，都能取到一组网格点，其点数扣除字典序严格递增的共线三元组数后至少为 (3/2 + d) q。
-- child 2 en: For some d > 0 and every sufficiently large prime q congruent to 1 modulo 4, a grid set has at least (3/2 + d) q points after subtracting the count of lexicographically increasing collinear triples.

theorem Conjectures.Cuts.Cut4feb494746a4653ecd36436a
    (h₁ :
      ∀ (q : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < q ∧ p.2 < q) →
        ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
          (∀ p ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ r → p ≠ s → r ≠ s →
            ((r.1 : ℤ) - (p.1 : ℤ)) * ((s.2 : ℤ) - (p.2 : ℤ)) ≠
              ((r.2 : ℤ) - (p.2 : ℤ)) * ((s.1 : ℤ) - (p.1 : ℤ))) ∧
          T.card ≤ S.card + ((T ×ˢ (T ×ˢ T)).filter (fun t =>
            (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
            (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
            ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
              ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card)
    (h₂ :
      ∃ d : ℝ, (0 : ℝ) < d ∧ ∃ N : ℕ, ∀ q : ℕ,
        N ≤ q → Nat.Prime q → (∃ k : ℕ, q = 4 * k + 1) →
        ∃ T : Finset (ℕ × ℕ),
          (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
          ((3 / 2 : ℝ) + d) * (q : ℝ) +
            (((T ×ˢ (T ×ˢ T)).filter (fun t =>
              (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
              (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
              ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
                ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) ≤ (T.card : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), ((∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ∀ x8 ∈ x7, ∀ x10 ∈ x7, ∀ x12 ∈ x7, x8 ≠ x10 → x8 ≠ x12 → x10 ≠ x12 → ((↑x10.1 : ℤ) - (↑x8.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x8.2 : ℤ)) ≠ ((↑x10.2 : ℤ) - (↑x8.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x8.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x7.card : ℝ)) := by
  rcases h₂ with ⟨d, hd, N, hT⟩
  refine ⟨d, hd, N, fun q hNq hq hmod => ?_⟩
  obtain ⟨T, hgrid, hbound⟩ := hT q hNq hq hmod
  obtain ⟨S, hST, hntl, hcard⟩ := h₁ q T hgrid
  refine ⟨S, ⟨fun p hp => hgrid p (hST hp), hntl⟩, ?_⟩
  have hcardR : (T.card : ℝ) ≤ (S.card : ℝ) +
      (((T ×ˢ (T ×ˢ T)).filter (fun t =>
        (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
        (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
        ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) := by
    exact_mod_cast hcard
  linarith only [hbound, hcardR]
