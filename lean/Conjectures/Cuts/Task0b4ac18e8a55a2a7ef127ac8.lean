import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

private def ValidOrientedPacking (x y a b : Fin 17 → ℝ) : Prop :=
  (∀ i, a i ≥ |b i|) ∧
  (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
    |a i| + |b i| ≤ 2 * x i ∧
    |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
    |a i| + |b i| ≤ 2 * y i ∧
    |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
  ∀ i j, i ≠ j → ∀ X Y : ℝ,
    |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
    |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
    ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
      |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))

private theorem reflectX {x y a b : Fin 17 → ℝ}
    (h : ValidOrientedPacking x y a b) :
    ValidOrientedPacking (fun i => (467553 / 100000 : ℝ) - x i) y a (fun i => -b i) := by
  rcases h with ⟨horient, hwalls, hdisjoint⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [abs_neg]
    exact horient i
  · intro i
    obtain ⟨hnorm, hxLeft, hxRight, hyBottom, hyTop⟩ := hwalls i
    dsimp only
    have hwall : (467553 / 100000 : ℝ) - ((467553 / 100000 : ℝ) - x i) = x i := by ring
    simp only [neg_sq, abs_neg, hwall]
    exact ⟨hnorm, hxRight, hxLeft, hyBottom, hyTop⟩
  · intro i j hij X Y hi hj
    dsimp only at hi hj
    have hfirst (k : Fin 17) :
        a k * (X - ((467553 / 100000 : ℝ) - x k)) + (-b k) * (Y - y k) =
          -(a k * (((467553 / 100000 : ℝ) - X) - x k) + b k * (Y - y k)) := by ring
    have hsecond (k : Fin 17) :
        -(-b k) * (X - ((467553 / 100000 : ℝ) - x k)) + a k * (Y - y k) =
          -b k * (((467553 / 100000 : ℝ) - X) - x k) + a k * (Y - y k) := by ring
    simp only [hfirst, hsecond, abs_neg] at hi hj
    exact hdisjoint i j hij ((467553 / 100000 : ℝ) - X) Y hi hj

private theorem reflectY {x y a b : Fin 17 → ℝ}
    (h : ValidOrientedPacking x y a b) :
    ValidOrientedPacking x (fun i => (467553 / 100000 : ℝ) - y i) a (fun i => -b i) := by
  rcases h with ⟨horient, hwalls, hdisjoint⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [abs_neg]
    exact horient i
  · intro i
    obtain ⟨hnorm, hxLeft, hxRight, hyBottom, hyTop⟩ := hwalls i
    dsimp only
    have hwall : (467553 / 100000 : ℝ) - ((467553 / 100000 : ℝ) - y i) = y i := by ring
    simp only [neg_sq, abs_neg, hwall]
    exact ⟨hnorm, hxLeft, hxRight, hyTop, hyBottom⟩
  · intro i j hij X Y hi hj
    dsimp only at hi hj
    have hfirst (k : Fin 17) :
        a k * (X - x k) + (-b k) * (Y - ((467553 / 100000 : ℝ) - y k)) =
          a k * (X - x k) + b k * (((467553 / 100000 : ℝ) - Y) - y k) := by ring
    have hsecond (k : Fin 17) :
        -(-b k) * (X - x k) + a k * (Y - ((467553 / 100000 : ℝ) - y k)) =
          -(-b k * (X - x k) + a k * (((467553 / 100000 : ℝ) - Y) - y k)) := by ring
    simp only [hfirst, hsecond, abs_neg] at hi hj
    exact hdisjoint i j hij X ((467553 / 100000 : ℝ) - Y) hi hj

private theorem reflectDiag {x y a b : Fin 17 → ℝ}
    (h : ValidOrientedPacking x y a b) :
    ValidOrientedPacking y x a (fun i => -b i) := by
  rcases h with ⟨horient, hwalls, hdisjoint⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [abs_neg]
    exact horient i
  · intro i
    obtain ⟨hnorm, hxLeft, hxRight, hyBottom, hyTop⟩ := hwalls i
    dsimp only
    simp only [neg_sq, abs_neg]
    exact ⟨hnorm, hyBottom, hyTop, hxLeft, hxRight⟩
  · intro i j hij X Y hi hj
    dsimp only at hi hj
    have hfirst (k : Fin 17) :
        a k * (X - y k) + (-b k) * (Y - x k) =
          -b k * (Y - x k) + a k * (X - y k) := by ring
    have hsecond (k : Fin 17) :
        -(-b k) * (X - y k) + a k * (Y - x k) =
          a k * (Y - x k) + b k * (X - y k) := by ring
    simp only [hfirst, hsecond] at hi hj
    exact hdisjoint i j hij Y X ⟨hi.2, hi.1⟩ ⟨hj.2, hj.1⟩

theorem Conjectures.Cuts.Task0b4ac18e8a55a2a7ef127ac8 : ((∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) → ∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (x2 (0 : Fin (17 : ℕ)) ≤ x3 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x3 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ≥ |x5 x6|) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) := by
  rintro ⟨x, y, a, b, hpack⟩
  change ValidOrientedPacking x y a b at hpack
  obtain ⟨x1, y1, a1, b1, hx1, hpack1⟩ :
      ∃ x1 y1 a1 b1 : Fin 17 → ℝ,
        2 * x1 0 ≤ (467553 / 100000 : ℝ) ∧ ValidOrientedPacking x1 y1 a1 b1 := by
    by_cases hx : 2 * x 0 ≤ (467553 / 100000 : ℝ)
    · exact ⟨x, y, a, b, hx, hpack⟩
    · refine ⟨fun i => (467553 / 100000 : ℝ) - x i, y, a, fun i => -b i, ?_, reflectX hpack⟩
      change 2 * ((467553 / 100000 : ℝ) - x 0) ≤ (467553 / 100000 : ℝ)
      linarith [lt_of_not_ge hx]
  obtain ⟨x2, y2, a2, b2, hx2, hy2, hpack2⟩ :
      ∃ x2 y2 a2 b2 : Fin 17 → ℝ,
        2 * x2 0 ≤ (467553 / 100000 : ℝ) ∧ 2 * y2 0 ≤ (467553 / 100000 : ℝ) ∧ ValidOrientedPacking x2 y2 a2 b2 := by
    by_cases hy : 2 * y1 0 ≤ (467553 / 100000 : ℝ)
    · exact ⟨x1, y1, a1, b1, hx1, hy, hpack1⟩
    · refine ⟨x1, fun i => (467553 / 100000 : ℝ) - y1 i, a1, fun i => -b1 i, hx1, ?_, reflectY hpack1⟩
      change 2 * ((467553 / 100000 : ℝ) - y1 0) ≤ (467553 / 100000 : ℝ)
      linarith [lt_of_not_ge hy]
  by_cases hxy : x2 0 ≤ y2 0
  · exact ⟨x2, y2, a2, b2, ⟨hxy, hy2⟩, hpack2⟩
  · exact ⟨y2, x2, a2, fun i => -b2 i, ⟨by linarith [lt_of_not_ge hxy], hx2⟩,
      reflectDiag hpack2⟩
