import Mathlib

-- child 1 zh: 三元目标命中分支：在支撑充分大、无共享指标、无匹配两项和或平方和、八项互异且左右下标总和不等的前提下，再要求左侧前三个坐标的多项式值之和在区间内有多项式原像，此时碰撞数不超过常数乘 M 的 epsilon 次幂乘 A.card 的五次幂。
-- child 1 en: Target-hit branch: under large support, no shared indices, no matching pair sums or square sums, eight distinct entries and unequal total index sums, further requiring the polynomial-value sum of the first three left coordinates to have a preimage of the polynomial inside the interval; the collision count is then bounded by a constant times M to the epsilon times A.card to the fifth.
-- child 2 zh: 三元目标未命中分支：同一前提但前一个分支的取值条件不成立时，碰撞数满足同样的上界。
-- child 2 en: Target-miss branch: same hypotheses but when the preimage condition of the previous branch fails, the collision count obeys the same bound.

theorem Conjectures.Cuts.Cut3383916ab9fd9ac010b14059
    (h1 :   ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (↑M : ℝ) ^ (ε / 3) < (↑A.card : ℝ) →
      ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            0 < ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card)).card : ℝ) ≤ C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5)
    (h2 :   ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (↑M : ℝ) ^ (ε / 3) < (↑A.card : ℝ) →
      ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card = 0)).card : ℝ) ≤ C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) →                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                     let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                     have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;                     (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ) ∧ ∑ x17 : Fin (4 : ℕ), x16.1 x17 ≠ ∑ x17 : Fin (4 : ℕ), x16.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  intro P hP ε hε
  obtain ⟨C1, hC1pos, hC1⟩ := h1 P hP ε hε
  obtain ⟨C2, hC2pos, hC2⟩ := h2 P hP ε hε
  refine ⟨C1 + C2, add_pos hC1pos hC2pos, ?_⟩
  intro M hM A hA hBig
  dsimp only
  have hb1 := hC1 M hM A hA hBig
  have hb2 := hC2 M hM A hA hBig
  have hsplit : ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            0 < ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card)).card : ℝ) +
      ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card = 0)).card : ℝ) = ({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := {z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)})
      (p := fun z => 0 < ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card)
    rw [show ({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z => ¬ 0 < ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card) =
        ({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z => ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card = 0) from by
      congr 1; funext z; simp only [not_lt, Nat.le_zero_eq]] at h
    exact_mod_cast h
  have hsum : C1 * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5 + C2 * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5
      = (C1 + C2) * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5 := by ring
  linarith [hsplit, hb1, hb2, hsum]
