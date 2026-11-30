import Mathlib

-- child 1 zh: 删点引理：任意有限格点集 T 都存在无三点共线的子集 S，且 |T| ≤ |S| + 严格字典序共线三元组数。
-- child 1 en: Deletion lemma: every finite grid set T has a no-three-in-line subset S with |T| ≤ |S| + #(ordered collinear triples in T).
-- child 2 zh: 松弛构造：对每个 k ≥ 4，在 [0, k(k+1))² 中存在格点集 T，满足 24·k(k+1) + 15(k+1) + 16·#(T 中严格字典序共线三元组) < 16·|T|。
-- child 2 en: Relaxed construction: for every k ≥ 4, there is T ⊆ [0, k(k+1))² with 24·k(k+1) + 15(k+1) + 16·#(ordered collinear triples in T) < 16·|T|.

theorem Conjectures.Cuts.Cut07eeb2c76768a569f748b713
    (h₁ : ∀ (T : Finset (ℕ × ℕ)),
      ∃ (S : Finset (ℕ × ℕ)),
        S ⊆ T ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
          a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
        T.card ≤ S.card + ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
          (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
          ((t.2.1.1 : ℤ) - t.1.1) * ((t.2.2.2 : ℤ) - t.1.2) =
            ((t.2.1.2 : ℤ) - t.1.2) * ((t.2.2.1 : ℤ) - t.1.1))).card)
    (h₂ : ∀ (k : ℕ), 4 ≤ k →
      let n := k * (k + 1)
      ∃ (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
        24 * n + 15 * (k + 1) + 16 * ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
          (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
          ((t.2.1.1 : ℤ) - t.1.1) * ((t.2.2.2 : ℤ) - t.1.2) =
            ((t.2.1.2 : ℤ) - t.1.2) * ((t.2.2.1 : ℤ) - t.1.1))).card < 16 * T.card) :
    (∀ (x1 : ℕ), (4 : ℕ) ≤ x1 →
      have x3 : ℕ := x1 * (x1 + (1 : ℕ));
      ∃ (x4 : Finset (ℕ × ℕ)),
        (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧
        (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4,
          x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 →
          ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠
            ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧
        (24 : ℕ) * x3 + (15 : ℕ) * (x1 + (1 : ℕ)) < (16 : ℕ) * x4.card) := by
  intro k hk
  obtain ⟨T, hTbound, hTcard⟩ := h₂ k hk
  obtain ⟨S, hST, hSno3, hScard⟩ := h₁ T
  refine ⟨S, fun p hp => hTbound p (hST hp), hSno3, ?_⟩
  omega
