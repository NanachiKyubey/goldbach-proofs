import Conjectures.Cuts.Taskcd246ba7422a3ce20e0bae50

private lemma reflect_x_pack
    (x y a b : Fin (17 : ℕ) → ℝ)
    (hfit : ∀ (i : Fin (17 : ℕ)),
      a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
      |a i| + |b i| ≤ (2 : ℝ) * x i ∧
      |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ (2 : ℝ) * y i ∧
      |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i))
    (hdis : ∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
      (|a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
       |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ)) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
    (htilt : ∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a i| + |b i|)
    (hcore : ∀ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a i| + |b i| →
      (1 : ℝ) < x i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x i ∧
      (1 : ℝ) < y i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y i) :
    ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
      (∀ (i : Fin (17 : ℕ)),
        a' i ^ (2 : ℕ) + b' i ^ (2 : ℕ) = (1 : ℝ) ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * x' i ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x' i) ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * y' i ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y' i)) ∧
      (∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
        (|a' i * (X - x' i) + b' i * (Y - y' i)| < (1 / 2 : ℝ) ∧
         |-b' i * (X - x' i) + a' i * (Y - y' i)| < (1 / 2 : ℝ)) →
        ¬(|a' j * (X - x' j) + b' j * (Y - y' j)| < (1 / 2 : ℝ) ∧
          |-b' j * (X - x' j) + a' j * (Y - y' j)| < (1 / 2 : ℝ))) ∧
      (∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a' i| + |b' i|) ∧
      (∀ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a' i| + |b' i| →
        (1 : ℝ) < x' i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x' i ∧
        (1 : ℝ) < y' i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y' i) ∧
      ∑ i : Fin (17 : ℕ), x' i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) := by
  by_cases hx : ∑ i : Fin (17 : ℕ), x i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ)
  · exact ⟨x, y, a, b, hfit, hdis, htilt, hcore, hx⟩
  · refine ⟨fun i => (4661 / 1000 : ℝ) - x i, y, fun i => -a i, b, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfit i
      refine ⟨by linarith [neg_sq (a i)], ?_, ?_, ?_, ?_⟩
      · simpa [abs_neg] using h3
      · have heq : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - x i) = x i := by ring
        rw [heq]; simpa [abs_neg] using h2
      · simpa [abs_neg] using h4
      · simpa [abs_neg] using h5
    · intro i j hij X Y hi hj
      apply hdis i j hij ((4661 / 1000 : ℝ) - X) Y
      · refine ⟨?_, ?_⟩
        · convert hi.1 using 2; ring
        · rw [← abs_neg]; convert hi.2 using 2; ring
      · refine ⟨?_, ?_⟩
        · convert hj.1 using 2; ring
        · rw [← abs_neg]; convert hj.2 using 2; ring
    · obtain ⟨i, hi⟩ := htilt
      exact ⟨i, by simpa [abs_neg] using hi⟩
    · intro i hi
      have hi' : (109 / 100 : ℝ) < |a i| + |b i| := by simpa [abs_neg] using hi
      obtain ⟨c1, c2, c3, c4⟩ := hcore i hi'
      refine ⟨c2, ?_, c3, c4⟩
      linarith
    · have hsum : ∑ i : Fin (17 : ℕ), ((4661 / 1000 : ℝ) - x i) =
          (17 : ℝ) * (4661 / 1000 : ℝ) - ∑ i : Fin (17 : ℕ), x i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      linarith

private lemma reflect_y_pack
    (x y a b : Fin (17 : ℕ) → ℝ)
    (hfit : ∀ (i : Fin (17 : ℕ)),
      a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
      |a i| + |b i| ≤ (2 : ℝ) * x i ∧
      |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ (2 : ℝ) * y i ∧
      |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i))
    (hdis : ∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
      (|a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
       |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ)) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
    (htilt : ∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a i| + |b i|)
    (hcore : ∀ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a i| + |b i| →
      (1 : ℝ) < x i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x i ∧
      (1 : ℝ) < y i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y i)
    (hx : ∑ i : Fin (17 : ℕ), x i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ)) :
    ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
      (∀ (i : Fin (17 : ℕ)),
        a' i ^ (2 : ℕ) + b' i ^ (2 : ℕ) = (1 : ℝ) ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * x' i ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x' i) ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * y' i ∧
        |a' i| + |b' i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y' i)) ∧
      (∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
        (|a' i * (X - x' i) + b' i * (Y - y' i)| < (1 / 2 : ℝ) ∧
         |-b' i * (X - x' i) + a' i * (Y - y' i)| < (1 / 2 : ℝ)) →
        ¬(|a' j * (X - x' j) + b' j * (Y - y' j)| < (1 / 2 : ℝ) ∧
          |-b' j * (X - x' j) + a' j * (Y - y' j)| < (1 / 2 : ℝ))) ∧
      (∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a' i| + |b' i|) ∧
      (∀ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < |a' i| + |b' i| →
        (1 : ℝ) < x' i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x' i ∧
        (1 : ℝ) < y' i ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y' i) ∧
      ∑ i : Fin (17 : ℕ), x' i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) ∧
      ∑ i : Fin (17 : ℕ), y' i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) := by
  by_cases hy : ∑ i : Fin (17 : ℕ), y i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ)
  · exact ⟨x, y, a, b, hfit, hdis, htilt, hcore, hx, hy⟩
  · refine ⟨x, fun i => (4661 / 1000 : ℝ) - y i, a, fun i => -b i, ?_, ?_, ?_, ?_, hx, ?_⟩
    · intro i
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfit i
      refine ⟨by linarith [neg_sq (b i)], ?_, ?_, ?_, ?_⟩
      · simpa [abs_neg] using h2
      · simpa [abs_neg] using h3
      · simpa [abs_neg] using h5
      · have heq : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - y i) = y i := by ring
        rw [heq]; simpa [abs_neg] using h4
    · intro i j hij X Y hi hj
      apply hdis i j hij X ((4661 / 1000 : ℝ) - Y)
      · refine ⟨?_, ?_⟩
        · convert hi.1 using 2; ring
        · rw [← abs_neg]; convert hi.2 using 2; ring
      · refine ⟨?_, ?_⟩
        · convert hj.1 using 2; ring
        · rw [← abs_neg]; convert hj.2 using 2; ring
    · obtain ⟨i, hi⟩ := htilt
      exact ⟨i, by simpa [abs_neg] using hi⟩
    · intro i hi
      have hi' : (109 / 100 : ℝ) < |a i| + |b i| := by simpa [abs_neg] using hi
      obtain ⟨c1, c2, c3, c4⟩ := hcore i hi'
      refine ⟨c1, c2, c4, ?_⟩
      linarith
    · have hsum : ∑ i : Fin (17 : ℕ), ((4661 / 1000 : ℝ) - y i) =
          (17 : ℝ) * (4661 / 1000 : ℝ) - ∑ i : Fin (17 : ℕ), y i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      linarith

theorem Conjectures.Cuts.Task5b6509349cddadbe55e9ad65 :
    have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → (∀ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x9| + |x5 x9| → (1 : ℝ) < x2 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x9 ∧ (1 : ℝ) < x3 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x9) → False := by
  dsimp only
  intro x y a b hfit hdis htilt hcore
  obtain ⟨x1, y1, a1, b1, hfit1, hdis1, htilt1, hcore1, hx1⟩ :=
    reflect_x_pack x y a b hfit hdis htilt hcore
  obtain ⟨x2, y2, a2, b2, hfit2, hdis2, htilt2, hcore2, hx2, hy2⟩ :=
    reflect_y_pack x1 y1 a1 b1 hfit1 hdis1 htilt1 hcore1 hx1
  have hcd := Conjectures.Cuts.Taskcd246ba7422a3ce20e0bae50
  dsimp only at hcd
  exact hcd x2 y2 a2 b2 hfit2 hdis2 htilt2 hcore2 hx2 hy2
