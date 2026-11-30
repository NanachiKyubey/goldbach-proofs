import Mathlib

-- child 1 zh: 对有限二分图，若每个匹配至多有 k 条边，则可从两侧合计选至多 k 个顶点盖住全部边。
-- child 1 en: If every matching of a finite bipartite graph has at most k edges, then at most k vertices from its two sides cover all edges.
-- child 2 zh: 沿无界素数选取四条平移抛物线，每列预删两点。为每个剩余的整数共线三元组标记一对不同端点，使标记对在左右两份点集间的最大匹配小于半个边长并留出固定线性余量。
-- child 2 en: At unbounded primes delete two labels per column and mark ordered pairs of distinct vertices that meet every surviving integer-collinear triple in both endpoints. Bound the matching number across two copies of the labels below half the side length by a fixed linear margin.

theorem Conjectures.Cuts.Cut6e2033e1565bd4686d1c3f07
    (konig : ∀ (p k : ℕ) (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4))),
      (∀ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) → M.card ≤ k) →
      ∃ L R : Finset (Fin p × Fin 4), L.card + R.card ≤ k ∧
        ∀ e ∈ E, e.1 ∈ L ∨ e.2 ∈ R)
    (geometry : ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
      ∃ a b : ZMod p, a ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      ∃ (D : Finset (Fin p × Fin 4)) (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4))) (k : ℕ),
        (∀ x : Fin p, ∃ i j : Fin 4, i ≠ j ∧ ∀ t : Fin 4, (x,t) ∈ D ↔ t = i ∨ t = j) ∧
        D.card ≤ 2*p ∧ (k : ℝ) ≤ (1/2 - d) * (p : ℝ) ∧
        (∀ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) → M.card ≤ k) ∧
        have x8 : Fin p × Fin (4 : ℕ) → ZMod p := fun (x8 : Fin p × Fin (4 : ℕ)) => (↑(↑x8.1 : ℕ) : ZMod p);
        have x9 : Fin p × Fin (4 : ℕ) → ZMod p := fun (x9 : Fin p × Fin (4 : ℕ)) => a * x8 x9 ^ (2 : ℕ) + b * x8 x9 + c x9.2;
        have x10 : Fin p × Fin (4 : ℕ) → ℕ × ℕ := fun (x10 : Fin p × Fin (4 : ℕ)) => ((↑x10.1 : ℕ), (x9 x10).val);
        have x11 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x11 x12 x13 : ℕ × ℕ) => ((↑x12.1 : ℤ) - (↑x11.1 : ℤ)) * ((↑x13.2 : ℤ) - (↑x11.2 : ℤ)) = ((↑x12.2 : ℤ) - (↑x11.2 : ℤ)) * ((↑x13.1 : ℤ) - (↑x11.1 : ℤ));
        ∀ (x13 x14 x15 : Fin p × Fin (4 : ℕ)), x13 ≠ x14 → x13 ≠ x15 → x14 ≠ x15 → x11 (x10 x13) (x10 x14) (x10 x15) → x13 ∈ D ∨ x14 ∈ D ∨ x15 ∈ D ∨ ∃ e ∈ E, e.1 ≠ e.2 ∧ (e.1 = x13 ∨ e.1 = x14 ∨ e.1 = x15) ∧ (e.2 = x13 ∨ e.2 = x14 ∨ e.2 = x15)) : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     ∃ (x7 : Finset (Fin x3 × Fin (4 : ℕ))),                       (↑x7.card : ℝ) ≤ ((5 / 2 : ℝ) - x1) * (↑x3 : ℝ) ∧                         have x8 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x8 : Fin x3 × Fin (4 : ℕ)) => (↑(↑x8.1 : ℕ) : ZMod x3);                         have x9 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x9 : Fin x3 × Fin (4 : ℕ)) => x4 * x8 x9 ^ (2 : ℕ) + x5 * x8 x9 + x6 x9.2;                         have x10 : Fin x3 × Fin (4 : ℕ) → ℕ × ℕ := fun (x10 : Fin x3 × Fin (4 : ℕ)) => ((↑x10.1 : ℕ), (x9 x10).val);                         have x11 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x11 x12 x13 : ℕ × ℕ) => ((↑x12.1 : ℤ) - (↑x11.1 : ℤ)) * ((↑x13.2 : ℤ) - (↑x11.2 : ℤ)) = ((↑x12.2 : ℤ) - (↑x11.2 : ℤ)) * ((↑x13.1 : ℤ) - (↑x11.1 : ℤ));                         have x12 : Fin x3 × Fin (4 : ℕ) → Fin x3 × Fin (4 : ℕ) → Fin x3 × Fin (4 : ℕ) → Prop := fun (x12 x13 x14 : Fin x3 × Fin (4 : ℕ)) =>                           if x12.1 = x13.1 then x14.1 = x12.1                           else                             have x15 : ZMod x3 := (x9 x13 - x9 x12) * (x8 x13 - x8 x12)⁻¹;                             have x16 : ZMod x3 := x9 x12 - x15 * x8 x12;                             ((2 : ZMod x3) * x4 * x8 x14 + x5 - x15) ^ (2 : ℕ) = (x5 - x15) ^ (2 : ℕ) - (4 : ZMod x3) * x4 * (x6 x14.2 - x16);                         ∀ (x13 x14 x15 : Fin x3 × Fin (4 : ℕ)), x13 ≠ x14 → x13 ≠ x15 → x14 ≠ x15 → x12 x13 x14 x15 → x11 (x10 x13) (x10 x14) (x10 x15) → x13 ∈ x7 ∨ x14 ∈ x7 ∨ x15 ∈ x7) := by
  classical
  obtain ⟨d, hd, hex⟩ := geometry
  refine ⟨d, hd, ?_⟩
  intro B
  obtain ⟨p, hp, prime, a, b, ha, c, hc, D, E, k, _, hD, hk, hm, hits⟩ := hex B
  obtain ⟨L, R, hsize, cover⟩ := konig p k E hm
  refine ⟨p, hp, prime, a, b, ha, c, hc, D ∪ (L ∪ R), ?_, ?_⟩
  · have hcard : (D ∪ (L ∪ R)).card ≤ 2*p + k := by
      have h₁ := Finset.card_union_le D (L ∪ R)
      have h₂ := Finset.card_union_le L R
      omega
    have hreal : ((D ∪ (L ∪ R)).card : ℝ) ≤ 2*(p : ℝ) + (k : ℝ) := by
      exact_mod_cast hcard
    linarith
  · dsimp only at hits ⊢
    intro x y z hxy hxz hyz hcandidate hline
    specialize hits x y z hxy hxz hyz hline
    simp only [Finset.mem_union]
    rcases hits with h | h | h | ⟨e, he, _, hf, hs⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · have hcov := cover e he
      grind
