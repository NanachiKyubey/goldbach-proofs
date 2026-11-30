import Mathlib

-- child 1 zh: 控制共享至少一个坐标的非等和碰撞，消去公共项后可研究四变量能量。
-- child 1 en: Bound collisions with a shared coordinate, where cancellation reduces the counting problem to four variables.
-- child 2 zh: 控制两组三元组没有任何共同坐标的非等和碰撞。
-- child 2 en: Bound collisions with no coordinate in common between the two triples.

-- Submitted by lei-chern with Codex.
-- Discussion 5983 by YukimiNan explains the obstruction for three positive cubes.
-- This reduction isolates the shared-coordinate count from the disjoint-coordinate count.
theorem Conjectures.Cuts.Cuta35d26fc663d27147a232859
    (sharedBound : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
          ∀ A ⊆ Finset.Icc (1 : ℕ) M,
            let value : (Fin 3 → ↥A) → ℤ :=
              fun t => ∑ i : Fin 3, P.eval (↑↑(t i))
            let coordSum : (Fin 3 → ↥A) → ℕ :=
              fun t => ∑ i : Fin 3, ↑(t i)
            let pairs : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
            let off := pairs.filter fun q =>
              value q.1 = value q.2 ∧ coordSum q.1 ≠ coordSum q.2
            ((off.filter fun q => ∃ i j : Fin 3, q.1 i = q.2 j).card : ℝ) ≤
              C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ))
    (disjointBound : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
          ∀ A ⊆ Finset.Icc (1 : ℕ) M,
            let value : (Fin 3 → ↥A) → ℤ :=
              fun t => ∑ i : Fin 3, P.eval (↑↑(t i))
            let coordSum : (Fin 3 → ↥A) → ℕ :=
              fun t => ∑ i : Fin 3, ↑(t i)
            let pairs : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
            let off := pairs.filter fun q =>
              value q.1 = value q.2 ∧ coordSum q.1 ≠ coordSum q.2
            ((off.filter fun q => ¬ (∃ i j : Fin 3, q.1 i = q.2 j)).card : ℝ) ≤
              C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →
      ∀ (x3 : ℝ), (0 : ℝ) < x3 →
        ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧
          ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 →
            ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,
              have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ :=
                fun (x10 : Fin (3 : ℕ) → ↥x8) =>
                  ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1
              have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ :=
                fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12)
              have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) :=
                Finset.univ
              ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤
                x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ) := by
  intro P hP ε hε
  obtain ⟨C₁, hC₁, hshared⟩ := sharedBound P hP ε hε
  obtain ⟨C₂, hC₂, hdisjoint⟩ := disjointBound P hP ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro M hM A hA
  let value : (Fin 3 → ↥A) → ℤ := fun t => ∑ i : Fin 3, P.eval (↑↑(t i))
  let coordSum : (Fin 3 → ↥A) → ℕ := fun t => ∑ i : Fin 3, ↑(t i)
  let pairs : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let off := pairs.filter fun q =>
    value q.1 = value q.2 ∧ coordSum q.1 ≠ coordSum q.2
  have partition := Finset.card_filter_add_card_filter_not (s := off)
    (fun q => ∃ i j : Fin 3, q.1 i = q.2 j)
  have count_eq :
      (off.card : ℝ) =
        ((off.filter fun q => ∃ i j : Fin 3, q.1 i = q.2 j).card : ℝ) +
        ((off.filter fun q => ¬ (∃ i j : Fin 3, q.1 i = q.2 j)).card : ℝ) := by
    exact_mod_cast partition.symm
  have hs := hshared M hM A hA
  have hd := hdisjoint M hM A hA
  change (off.card : ℝ) ≤ (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)
  calc
    (off.card : ℝ) = _ := count_eq
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) +
        C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := add_le_add hs hd
    _ = _ := by ring
