import Mathlib

-- child 1 zh: 控制左右指标互不相交、至少一对跨侧多项式值相差不超过 M 的 ε/4 次幂的等和四元组碰撞数。
-- child 1 en: Bound equal-sum collisions of two disjoint-index quadruples when some cross-pair of polynomial values differs by at most M^(epsilon/4).
-- child 2 zh: 在原题的支撑和两项和条件下，控制所有跨侧多项式值之差的绝对值都大于 M 的 ε/4 次幂的碰撞数。
-- child 2 en: Under the stated support and pair-sum conditions, bound collisions for which every cross-pair of polynomial values differs by more than M^(epsilon/4).

theorem Conjectures.Cuts.Cut97b07d7dafe8c454bed73208
  (near : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let B := Fintype.piFinset (fun _ : Fin 4 => A)
      let f := fun a : ℕ => P.eval (a : ℤ)
      let W := fun u : Fin 4 → ℕ => ∑ i, f (u i)
      let S := (B.product B).filter (fun z => W z.1 = W z.2 ∧
        ∀ k : Fin 4 × Fin 4, z.1 k.1 ≠ z.2 k.2)
      let close := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ∃ k : Fin 4 × Fin 4, ((f (z.1 k.1) - f (z.2 k.2)).natAbs : ℝ) ≤ (M : ℝ) ^ (ε / 4)
      ((S.filter close).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)
  (far : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let B := Fintype.piFinset (fun _ : Fin 4 => A)
      let f := fun a : ℕ => P.eval (a : ℤ)
      let W := fun u : Fin 4 → ℕ => ∑ i, f (u i)
      let S := (B.product B).filter (fun z => W z.1 = W z.2 ∧
        ∀ k : Fin 4 × Fin 4, z.1 k.1 ≠ z.2 k.2)
      let T := S.filter (fun z => ∀ i j : Fin 4 × Fin 4,
        i.1 ≠ i.2 → j.1 ≠ j.2 →
        z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
        z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2)
      let R := T.filter (fun z => 6 ≤ ((Finset.univ.image z.1) ∪ (Finset.univ.image z.2)).card)
      let close := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        ∃ k : Fin 4 × Fin 4, ((f (z.1 k.1) - f (z.2 k.2)).natAbs : ℝ) ≤ (M : ℝ) ^ (ε / 4)
      ((R.filter (fun z => ¬ close z)).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ;                   (↑{x15 ∈ x13 | (6 : ℕ) ≤ (x14 x15).card}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, closeBound⟩ := near P hP ε hε
  obtain ⟨D, hD, separatedBound⟩ := far P hP ε hε
  refine ⟨C+D, add_pos hC hD, ?_⟩
  intro M hM A hA
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  let f := fun a : ℕ => P.eval (a : ℤ)
  let W := fun u : Fin 4 → ℕ => ∑ i, f (u i)
  let S := (B.product B).filter (fun z => W z.1 = W z.2 ∧
    ∀ k : Fin 4 × Fin 4, z.1 k.1 ≠ z.2 k.2)
  let T := S.filter (fun z => ∀ i j : Fin 4 × Fin 4,
    i.1 ≠ i.2 → j.1 ≠ j.2 →
    z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
    z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2)
  let R := T.filter (fun z => 6 ≤ ((Finset.univ.image z.1) ∪ (Finset.univ.image z.2)).card)
  let close := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
    ∃ k : Fin 4 × Fin 4, ((f (z.1 k.1) - f (z.2 k.2)).natAbs : ℝ) ≤ (M : ℝ) ^ (ε / 4)
  have hnear : ((S.filter close).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := closeBound M hM A hA
  have hfar : ((R.filter (fun z => ¬ close z)).card : ℝ) ≤ D * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := separatedBound M hM A hA
  have hsub : R.filter close ⊆ S.filter close := by
    intro z hz
    obtain ⟨hR,hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1,hz⟩
  have hcard : ((R.filter close).card : ℝ) ≤ (S.filter close).card := by
    exact_mod_cast Finset.card_le_card hsub
  change (R.card : ℝ) ≤ (C+D) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
  calc
    (R.card : ℝ) = ((R.filter close).card : ℝ) + ((R.filter (fun z => ¬ close z)).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R) (p := close)).symm
    _ ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 + D * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := add_le_add (hcard.trans hnear) hfar
    _ = (C+D) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
