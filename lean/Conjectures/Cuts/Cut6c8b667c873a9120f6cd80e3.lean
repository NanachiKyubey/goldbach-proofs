import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Degree.Defs

-- child 1 zh: 对跨侧取值互异且多项式总和相等的两组有序四元组，估计恰有六个不同输入的数量。允许所有跨侧输出距离，也允许两侧的二项和或平方和相等。
-- child 1 en: Bound pairs of ordered quadruples with equal polynomial sums, disjoint input sets and exactly six distinct inputs in total. This count allows every cross-side output distance and all pair sums and sums of squares.
-- child 2 zh: 保留原题的远值条件、等和条件及二项和与平方和限制，估计两组四元组合计至少有七个不同输入的数量。
-- child 2 en: Bound the far pairs with at least seven distinct inputs in total, retaining the equal-sum condition, cross-side disjointness, and both restrictions on two-coordinate sums.

theorem Conjectures.Cuts.Cut6c8b667c873a9120f6cd80e3
    (hSix : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
        let s (u : Fin 4 → ℕ) : ℤ := ∑ i : Fin 4, P.eval (u i : ℤ)
        let E := (Q.product Q).filter fun w =>
          s w.1 = s w.2 ∧ ∀ ij : Fin 4 × Fin 4, w.1 ij.1 ≠ w.2 ij.2
        let supportSize (w : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          (Finset.image w.1 Finset.univ ∪ Finset.image w.2 Finset.univ).card
        (((E.filter fun w => supportSize w = 6).card : ℕ) : ℝ) ≤
          C * (M : ℝ)^ε * (A.card : ℝ)^4)
    (hSeven : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x10.product x10 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | (7 : ℕ) ≤ (Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ).card};                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), (↑(x11 (x16.1 x17.1) - x11 (x16.2 x17.2)).natAbs : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (4 : ℝ));                   (↑{x17 ∈ x15 | ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x10.product x10 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | (6 : ℕ) ≤ (Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ).card};                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), (↑(x11 (x16.1 x17.1) - x11 (x16.2 x17.2)).natAbs : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (4 : ℝ));                   (↑{x17 ∈ x15 | ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C₆, hC₆, h₆⟩ := hSix P hP ε hε
  obtain ⟨C₇, hC₇, h₇⟩ := hSeven P hP ε hε
  refine ⟨C₆ + C₇, add_pos hC₆ hC₇, ?_⟩
  intro M hM A hA
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
  let p (n : ℕ) : ℤ := P.eval (n : ℤ)
  let s (u : Fin 4 → ℕ) : ℤ := ∑ i : Fin 4, p (u i)
  let E := (Q.product Q).filter fun w =>
    s w.1 = s w.2 ∧ ∀ t : Fin 4 × Fin 4, w.1 t.1 ≠ w.2 t.2
  let F := E.filter fun w => ∀ a b : Fin 4 × Fin 4, a.1 ≠ a.2 → b.1 ≠ b.2 →
    w.1 a.1 + w.1 a.2 ≠ w.2 b.1 + w.2 b.2 ∧
    w.1 a.1 ^ 2 + w.1 a.2 ^ 2 ≠ w.2 b.1 ^ 2 + w.2 b.2 ^ 2
  let size (w : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    (Finset.image w.1 Finset.univ ∪ Finset.image w.2 Finset.univ).card
  let near (w : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop := ∃ t : Fin 4 × Fin 4,
    ((p (w.1 t.1) - p (w.2 t.2)).natAbs : ℝ) ≤ (M : ℝ)^(ε / 4)
  let six := E.filter fun w => size w = 6
  let seven := (F.filter fun w => 7 ≤ size w).filter fun w => ¬ near w
  let target := (F.filter fun w => 6 ≤ size w).filter fun w => ¬ near w
  have left : (six.card : ℝ) ≤ C₆ * (M : ℝ)^ε * (A.card : ℝ)^4 := h₆ M hM A hA
  have right : (seven.card : ℝ) ≤ C₇ * (M : ℝ)^ε * (A.card : ℝ)^4 := h₇ M hM A hA
  have covers : target ⊆ six ∪ seven := by
    intro w hw
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hw
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp hf
    by_cases h : size w = 6
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨he, by omega⟩,hn⟩))
  have hc : target.card ≤ six.card + seven.card :=
    (Finset.card_le_card covers).trans (Finset.card_union_le six seven)
  change (target.card : ℝ) ≤ (C₆ + C₇) * (M : ℝ)^ε * (A.card : ℝ)^4
  calc
    (target.card : ℝ) ≤ (six.card : ℝ) + seven.card := by exact_mod_cast hc
    _ ≤ C₆ * (M : ℝ)^ε * (A.card : ℝ)^4 + C₇ * (M : ℝ)^ε * (A.card : ℝ)^4 := by
      exact add_le_add left right
    _ = (C₆ + C₇) * (M : ℝ)^ε * (A.card : ℝ)^4 := by rw [add_mul, add_mul]
