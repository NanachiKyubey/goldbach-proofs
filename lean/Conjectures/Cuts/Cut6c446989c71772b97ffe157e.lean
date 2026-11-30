import Mathlib

-- child 1 zh: 对每个素数阈值和超过阈值的素数 p，给出一个至少有 7p/4 个格点的候选集，以及一个不超过 p/8 个格点且击中全部共线三元组的删点集。
-- child 1 en: For every cutoff and prime p above it, construct a grid candidate with at least 7p/4 points and a deletion set of at most p/8 points that hits every collinear triple.
-- child 2 zh: 若删点集包含于网格候选并击中它的全部共线三元组，则从候选中删去该集合后得到无三点共线的合法集。
-- child 2 en: If a deletion set lies in a grid candidate and hits every collinear triple there, deleting it leaves a valid set with no three collinear points.

theorem Conjectures.Cuts.Cut6c446989c71772b97ffe157e
    (hCandidate :
      let hits := fun (U D : Finset (ℕ × ℕ)) =>
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
              a ∈ D ∨ b ∈ D ∨ c ∈ D;
      ∀ B p : ℕ, B < p → Nat.Prime p →
        ∃ U D : Finset (ℕ × ℕ),
          (∀ z ∈ U, z.1 < p ∧ z.2 < p) ∧
            D ⊆ U ∧ hits U D ∧
              (7 / 4 : ℝ) * (p : ℝ) ≤ (U.card : ℝ) ∧
                (D.card : ℝ) ≤ (1 / 8 : ℝ) * (p : ℝ))
    (hRepair :
      let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) =>
        (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
              ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ));
      let hits := fun (U D : Finset (ℕ × ℕ)) =>
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
              a ∈ D ∨ b ∈ D ∨ c ∈ D;
      ∀ n : ℕ, ∀ U D : Finset (ℕ × ℕ),
        (∀ z ∈ U, z.1 < n ∧ z.2 < n) →
          D ⊆ U → hits U D → valid n (U \ D)) :
    (have x1 : ℕ → Finset (ℕ × ℕ) → Prop := fun (x1 : ℕ) (x2 : Finset (ℕ × ℕ)) => (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) ∧ ∀ x3 ∈ x2, ∀ x5 ∈ x2, ∀ x7 ∈ x2, x3 ≠ x5 → x3 ≠ x7 → x5 ≠ x7 → ((↑x5.1 : ℤ) - (↑x3.1 : ℤ)) * ((↑x7.2 : ℤ) - (↑x3.2 : ℤ)) ≠ ((↑x5.2 : ℤ) - (↑x3.2 : ℤ)) * ((↑x7.1 : ℤ) - (↑x3.1 : ℤ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 x4 : ℕ), x3 < x4 → Nat.Prime x4 → ∃ (x7 : Finset (ℕ × ℕ)), x1 x4 x7 ∧ ((3 / 2 : ℝ) + x2) * (↑x4 : ℝ) ≤ (↑x7.card : ℝ)) := by
  dsimp only at hCandidate hRepair ⊢
  change ∃ d : ℝ, 0 < d ∧
    ∀ B p : ℕ, B < p → Nat.Prime p →
      ∃ S : Finset (ℕ × ℕ),
        ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
              ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
          ((3 / 2 : ℝ) + d) * (p : ℝ) ≤ (S.card : ℝ)
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro B p hBp hp
  obtain ⟨U, D, hUgrid, hDU, hHit, hUcard, hDcard⟩ :=
    hCandidate B p hBp hp
  refine ⟨U \ D, hRepair p U D hUgrid hDU hHit, ?_⟩
  have hsplit : (U.card : ℝ) = ((U \ D).card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hDU).symm
  nlinarith only [hUcard, hDcard, hsplit]
