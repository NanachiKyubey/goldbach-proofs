import Mathlib

-- child 1 zh: 任意有限整点集 T 均包含无三点共线子集 S，且至少保留 |T| 减去按字典序严格递增的共线三元组个数那么多个点。
-- child 1 en: Every finite integer grid set T contains a no-three-in-line subset S of size at least |T| minus the number of strictly lexicographically ordered collinear triples in T.
-- child 2 zh: 对所有充分大的素数 q，在 2q×2q 网格中存在有限点集 T，使其点数减去按字典序严格递增的共线三元组个数至少达到 (3/2 + d)(2q)。
-- child 2 en: For all sufficiently large primes q, there exists a subset T of the 2q×2q grid whose cardinality minus its strictly lexicographically ordered collinear triple count is at least (3/2 + d)(2q).

theorem Conjectures.Cuts.Cuta924f93aec47b44bf49568da
    (h₁ : ∀ (T : Finset (ℕ × ℕ)),
      ∃ (S : Finset (ℕ × ℕ)),
        S ⊆ T ∧
        (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
          ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))) ∧
        T.card ≤ S.card +
        ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
          (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
          ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card)
    (h₂ : ∃ (d : ℝ), (0 : ℝ) < d ∧ ∃ (Q₀ : ℕ), ∀ (q : ℕ), Q₀ ≤ q → Nat.Prime q →
      ∃ (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < 2 * q ∧ p.2 < 2 * q) ∧
        ((3 / 2 : ℝ) + d) * ((2 * q : ℕ) : ℝ) +
        (((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
          (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
          ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) ≤
        (T.card : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → ∃ (x6 : Finset (ℕ × ℕ)), (∀ x7 ∈ x6, x7.1 < (2 : ℕ) * x3 ∧ x7.2 < (2 : ℕ) * x3) ∧ (∀ x7 ∈ x6, ∀ x9 ∈ x6, ∀ x11 ∈ x6, x7 ≠ x9 → x7 ≠ x11 → x9 ≠ x11 → ((↑x9.1 : ℤ) - (↑x7.1 : ℤ)) * ((↑x11.2 : ℤ) - (↑x7.2 : ℤ)) ≠ ((↑x9.2 : ℤ) - (↑x7.2 : ℤ)) * ((↑x11.1 : ℤ) - (↑x7.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑((2 : ℕ) * x3) : ℝ) ≤ (↑x6.card : ℝ)) := by
  rcases h₂ with ⟨d, hd, Q₀, hT⟩
  refine ⟨d, hd, Q₀, fun q hq hqp => ?_⟩
  obtain ⟨T, hbox, hcard⟩ := hT q hq hqp
  obtain ⟨S, hST, hno3, hdel⟩ := h₁ T
  refine ⟨S, fun p hpS => hbox p (hST hpS), hno3, ?_⟩
  have hdelR : (T.card : ℝ) ≤ (S.card : ℝ) +
      (((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
          (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
          ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) := by
    exact_mod_cast hdel
  linarith
