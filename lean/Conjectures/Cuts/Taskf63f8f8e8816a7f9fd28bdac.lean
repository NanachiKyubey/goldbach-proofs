import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

set_option maxHeartbeats 800000 in
lemma inside_disjoint_of_x5sep
    (x1 y1 a1 b1 x2 y2 a2 b2 : ℝ)
    (h1 : a1 ^ 2 + b1 ^ 2 = 1) (h2 : a2 ^ 2 + b2 ^ 2 = 1)
    (hsep : ((1 : ℝ) + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2 ≤ |a1 * (x2 - x1) + b1 * (y2 - y1)|
      ∨ ((1 : ℝ) + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2 ≤ |-b1 * (x2 - x1) + a1 * (y2 - y1)|
      ∨ ((1 : ℝ) + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2 ≤ |a2 * (x2 - x1) + b2 * (y2 - y1)|
      ∨ ((1 : ℝ) + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2 ≤ |-b2 * (x2 - x1) + a2 * (y2 - y1)|) :
    ∀ X Y : ℝ, (|a1 * (X - x1) + b1 * (Y - y1)| < 1 / 2 ∧ |(-b1) * (X - x1) + a1 * (Y - y1)| < 1 / 2) →
      ¬(|a2 * (X - x2) + b2 * (Y - y2)| < 1 / 2 ∧ |(-b2) * (X - x2) + a2 * (Y - y2)| < 1 / 2) := by
  intro X Y ⟨hu, hv⟩ hjin
  rcases hjin with ⟨hu', hv'⟩
  set dx := x2 - x1
  set dy := y2 - y1
  set cosφ := a1 * a2 + b1 * b2
  set cross := a1 * b2 - b1 * a2
  -- 展开恒等式（1 号坐标系 -> 2 号坐标）
  have eu : a2 * (X - x2) + b2 * (Y - y2)
      = (a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross
        - (a2 * dx + b2 * dy) := by
    dsimp only [cosφ, cross]
    linear_combination (-(a2 * (X - x1) + b2 * (Y - y1))) * h1
  have ev : (-b2) * (X - x2) + a2 * (Y - y2)
      = (a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ
        - ((-b2) * dx + a2 * dy) := by
    dsimp only [cosφ, cross]
    linear_combination (-((-b2) * (X - x1) + a2 * (Y - y1))) * h1
  have eu1 : a1 * (X - x1) + b1 * (Y - y1)
      = (a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)
        + (a1 * dx + b1 * dy) := by
    dsimp only [cosφ, cross]
    linear_combination (-(a1 * (X - x2) + b1 * (Y - y2))) * h2
  have ev1 : (-b1) * (X - x1) + a1 * (Y - y1)
      = (a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ
        + ((-b1) * dx + a1 * dy) := by
    dsimp only [cosφ, cross]
    linear_combination (-((-b1) * (X - x2) + a1 * (Y - y2))) * h2
  -- 四个投影都严格小于阈值
  have ba2 : |a2 * dx + b2 * dy| < ((1 : ℝ) + |cosφ| + |cross|) / 2 := by
    have e1 := abs_lt.mp (show |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross - (a2 * dx + b2 * dy)| < 1 / 2 by
      rw [← eu]
      exact hu')
    have t2 : |a2 * dx + b2 * dy| ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross|
        + |a2 * (X - x2) + b2 * (Y - y2)| := by
      have h' : a2 * dx + b2 * dy = (a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross
          - (a2 * (X - x2) + b2 * (Y - y2)) := by
        linear_combination eu
      calc |a2 * dx + b2 * dy|
          = |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross - (a2 * (X - x2) + b2 * (Y - y2))| := by rw [h']
        _ ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross| + |-(a2 * (X - x2) + b2 * (Y - y2))| := by
          simpa only [sub_eq_add_neg] using (abs_add_le ((a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross) (-(a2 * (X - x2) + b2 * (Y - y2))))
        _ = |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross| + |a2 * (X - x2) + b2 * (Y - y2)| := by rw [abs_neg]
    have t3 : |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1)) * cross|
        ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ| + |((-b1) * (X - x1) + a1 * (Y - y1)) * cross| :=
      abs_add_le _ _
    have t4 : |(a1 * (X - x1) + b1 * (Y - y1)) * cosφ| = |a1 * (X - x1) + b1 * (Y - y1)| * |cosφ| := abs_mul _ _
    have t5 : |((-b1) * (X - x1) + a1 * (Y - y1)) * cross| = |(-b1) * (X - x1) + a1 * (Y - y1)| * |cross| := abs_mul _ _
    nlinarith [t2, t3, t4, t5, hu, hv, e1.1, e1.2, abs_nonneg cosφ, abs_nonneg cross]
  have bb2 : |(-b2) * dx + a2 * dy| < ((1 : ℝ) + |cosφ| + |cross|) / 2 := by
    have e2 := abs_lt.mp (show |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ - ((-b2) * dx + a2 * dy)| < 1 / 2 by
      rw [← ev]
      exact hv')
    have t2 : |(-b2) * dx + a2 * dy| ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ|
        + |(-b2) * (X - x2) + a2 * (Y - y2)| := by
      have h' : (-b2) * dx + a2 * dy = (a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ
          - ((-b2) * (X - x2) + a2 * (Y - y2)) := by
        linear_combination ev
      calc |(-b2) * dx + a2 * dy|
          = |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ - ((-b2) * (X - x2) + a2 * (Y - y2))| := by rw [h']
        _ ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ| + |-((-b2) * (X - x2) + a2 * (Y - y2))| := by
          simpa only [sub_eq_add_neg] using (abs_add_le ((a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ) (-((-b2) * (X - x2) + a2 * (Y - y2))))
        _ = |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ| + |(-b2) * (X - x2) + a2 * (Y - y2)| := by rw [abs_neg]
    have t3 : |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross) + ((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ|
        ≤ |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross)| + |((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ| :=
      abs_add_le _ _
    have t4 : |(a1 * (X - x1) + b1 * (Y - y1)) * (-cross)| = |a1 * (X - x1) + b1 * (Y - y1)| * |cross| := by
      rw [abs_mul, abs_neg]
    have t5 : |((-b1) * (X - x1) + a1 * (Y - y1)) * cosφ| = |(-b1) * (X - x1) + a1 * (Y - y1)| * |cosφ| := abs_mul _ _
    nlinarith [t2, t3, t4, t5, hu, hv, e2.1, e2.2, abs_nonneg cosφ, abs_nonneg cross]
  have ba1 : |a1 * dx + b1 * dy| < ((1 : ℝ) + |cosφ| + |cross|) / 2 := by
    have e1 := abs_lt.mp (show |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross) + (a1 * dx + b1 * dy)| < 1 / 2 by
      rw [← eu1]
      exact hu)
    have t2 : |a1 * dx + b1 * dy| ≤ |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)|
        + |a1 * (X - x1) + b1 * (Y - y1)| := by
      have h' : a1 * dx + b1 * dy = -(a2 * (X - x2) + b2 * (Y - y2)) * cosφ - ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)
          + (a1 * (X - x1) + b1 * (Y - y1)) := by
        linear_combination -eu1
      calc |a1 * dx + b1 * dy|
          = |-(a2 * (X - x2) + b2 * (Y - y2)) * cosφ - ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross) + (a1 * (X - x1) + b1 * (Y - y1))| := by rw [h']
        _ ≤ |-(a2 * (X - x2) + b2 * (Y - y2)) * cosφ - ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)| + |a1 * (X - x1) + b1 * (Y - y1)| :=
          abs_add_le _ _
        _ = |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)| + |a1 * (X - x1) + b1 * (Y - y1)| := by
          congr 1
          rw [← abs_neg ((a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross))]
          congr 1
          ring
    have t3 : |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ + ((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)|
        ≤ |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ| + |((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)| :=
      abs_add_le _ _
    have t4 : |(a2 * (X - x2) + b2 * (Y - y2)) * cosφ| = |a2 * (X - x2) + b2 * (Y - y2)| * |cosφ| := abs_mul _ _
    have t5 : |((-b2) * (X - x2) + a2 * (Y - y2)) * (-cross)| = |(-b2) * (X - x2) + a2 * (Y - y2)| * |cross| := by
      rw [abs_mul, abs_neg]
    nlinarith [t2, t3, t4, t5, hu', hv', e1.1, e1.2, abs_nonneg cosφ, abs_nonneg cross]
  have bb1 : |(-b1) * dx + a1 * dy| < ((1 : ℝ) + |cosφ| + |cross|) / 2 := by
    have e2 := abs_lt.mp (show |(a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ + ((-b1) * dx + a1 * dy)| < 1 / 2 by
      rw [← ev1]
      exact hv)
    have t2 : |(-b1) * dx + a1 * dy| ≤ |(a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ|
        + |(-b1) * (X - x1) + a1 * (Y - y1)| := by
      have h' : (-b1) * dx + a1 * dy = -(a2 * (X - x2) + b2 * (Y - y2)) * cross - ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ
          + ((-b1) * (X - x1) + a1 * (Y - y1)) := by
        linear_combination -ev1
      calc |(-b1) * dx + a1 * dy|
          = |-(a2 * (X - x2) + b2 * (Y - y2)) * cross - ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ + ((-b1) * (X - x1) + a1 * (Y - y1))| := by rw [h']
        _ ≤ |-(a2 * (X - x2) + b2 * (Y - y2)) * cross - ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ| + |(-b1) * (X - x1) + a1 * (Y - y1)| :=
          abs_add_le _ _
        _ = |(a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ| + |(-b1) * (X - x1) + a1 * (Y - y1)| := by
          congr 1
          rw [← abs_neg ((a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ)]
          congr 1
          ring
    have t3 : |(a2 * (X - x2) + b2 * (Y - y2)) * cross + ((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ|
        ≤ |(a2 * (X - x2) + b2 * (Y - y2)) * cross| + |((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ| :=
      abs_add_le _ _
    have t4 : |(a2 * (X - x2) + b2 * (Y - y2)) * cross| = |a2 * (X - x2) + b2 * (Y - y2)| * |cross| := abs_mul _ _
    have t5 : |((-b2) * (X - x2) + a2 * (Y - y2)) * cosφ| = |(-b2) * (X - x2) + a2 * (Y - y2)| * |cosφ| := abs_mul _ _
    nlinarith [t2, t3, t4, t5, hu', hv', e2.1, e2.2, abs_nonneg cosφ, abs_nonneg cross]
  rcases hsep with hsep | hsep | hsep | hsep
  · clear hu hv hu' hv' h1 h2 eu ev eu1 ev1 ba2 bb2 bb1
    nlinarith [ba1]
  · clear hu hv hu' hv' h1 h2 eu ev eu1 ev1 ba2 bb2 ba1
    nlinarith [bb1]
  · clear hu hv hu' hv' h1 h2 eu ev eu1 ev1 ba1 bb1 bb2
    nlinarith [ba2]
  · clear hu hv hu' hv' h1 h2 eu ev eu1 ev1 ba1 bb1 ba2
    nlinarith [bb2]

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Taskf63f8f8e8816a7f9fd28bdac : (∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x5| ≤ x3 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x1 x5) ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x5)) → (∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |x3 x6 * (x1 x7 - x1 x6) + x4 x6 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |-x4 x6 * (x1 x7 - x1 x6) + x3 x6 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |x3 x7 * (x1 x7 - x1 x6) + x4 x7 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |-x4 x7 * (x1 x7 - x1 x6) + x3 x7 * (x2 x7 - x2 x6)|) → (0 : ℝ) ≤ (4661 / 1000 : ℝ) ∧ ∃ (x7 : Fin (17 : ℕ) → ℝ) (x8 : Fin (17 : ℕ) → ℝ) (x9 : Fin (17 : ℕ) → ℝ) (x10 : Fin (17 : ℕ) → ℝ), (∀ (x11 : Fin (17 : ℕ)), x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * x7 x11 ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x11) ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * x8 x11 ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x8 x11)) ∧ ∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → ∀ (x14 x15 : ℝ), |x9 x11 * (x14 - x7 x11) + x10 x11 * (x15 - x8 x11)| < (1 / 2 : ℝ) ∧ |-x10 x11 * (x14 - x7 x11) + x9 x11 * (x15 - x8 x11)| < (1 / 2 : ℝ) → ¬(|x9 x12 * (x14 - x7 x12) + x10 x12 * (x15 - x8 x12)| < (1 / 2 : ℝ) ∧ |-x10 x12 * (x14 - x7 x12) + x9 x12 * (x15 - x8 x12)| < (1 / 2 : ℝ))) := by
  intro x1 x2 x3 x4 hbox hsep
  refine ⟨by norm_num, x1, x2, x3, x4, ?_, ?_⟩
  · intro i
    have h0 : (0:ℝ) ≤ x3 i := by
      have hz : (0:ℝ) ≤ |x4 i| := abs_nonneg _
      linarith [hbox i |>.2.1, hz]
    have hx3 : |x3 i| = x3 i := abs_of_nonneg h0
    refine ⟨(hbox i).1, ?_, ?_, ?_, ?_⟩
    · rw [hx3]; exact (hbox i).2.2.1
    · rw [hx3]; exact (hbox i).2.2.2.1
    · rw [hx3]; exact (hbox i).2.2.2.2.1
    · rw [hx3]; exact (hbox i).2.2.2.2.2
  · intro i j hij
    exact inside_disjoint_of_x5sep (x1 i) (x2 i) (x3 i) (x4 i) (x1 j) (x2 j) (x3 j) (x4 j)
      (hbox i).1 (hbox j).1 (hsep i j hij)
