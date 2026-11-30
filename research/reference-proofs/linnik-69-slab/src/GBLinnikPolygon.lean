import GBLinnikMinor

namespace GBLinnikPolygon

/-- The clipped product used by the finite rational polygon validator. -/
noncomputable def clip (p q : ℕ) (x y : ℝ) : ℝ :=
  min 1 (x^2+y^2)^p * min 1 (((x-1/5)^2+y^2)/(4/5)^2)^q

theorem clip_mono_y (p q : ℕ) (x y z : ℝ) (h : y^2 ≤ z^2) :
    clip p q x y ≤ clip p q x z := by
  unfold clip
  have h₁ : min 1 (x^2+y^2) ≤ min 1 (x^2+z^2) :=
    min_le_min_left 1 (add_le_add_right h _)
  have h₂ : min 1 (((x-1/5)^2+y^2)/(4/5)^2) ≤
      min 1 (((x-1/5)^2+z^2)/(4/5)^2) := by
    apply min_le_min_left
    exact div_le_div_of_nonneg_right (add_le_add_right h _) (sq_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (le_min (by norm_num) (by positivity)) h₁ _)
    (pow_le_pow_left₀ (le_min (by norm_num) (by positivity)) h₂ _)
    (by positivity) (by positivity)

/-- Every point in a vertical interval is dominated by one of its endpoints. -/
theorem clip_vertical (p q : ℕ) (x y a b : ℝ) (ha : a ≤ y) (hb : y ≤ b) :
    clip p q x y ≤ max (clip p q x a) (clip p q x b) := by
  by_cases hy : 0 ≤ y
  · apply (clip_mono_y p q x y b ?_).trans (le_max_right _ _)
    exact pow_le_pow_left₀ hy hb 2
  · apply (clip_mono_y p q x y a ?_).trans (le_max_left _ _)
    have h := pow_le_pow_left₀ (show 0 ≤ -y by linarith) (show -y ≤ -a by linarith) 2
    simpa only [neg_sq] using h

/-- Convexity of a squared distance supplies an exact rational edge bound. -/
theorem segment_square (t x y u v c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1-t)*x+t*u)-c)^2+((1-t)*y+t*v)^2 ≤
      max ((x-c)^2+y^2) ((u-c)^2+v^2) := by
  calc
    _ ≤ (1-t)*((x-c)^2+y^2)+t*((u-c)^2+v^2) := by
      have hnon : 0 ≤ t*(1-t)*((x-u)^2+(y-v)^2) := by
        exact mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (by positivity)
      nlinarith only [hnon]
    _ ≤ (1-t)*max ((x-c)^2+y^2) ((u-c)^2+v^2) +
          t*max ((x-c)^2+y^2) ((u-c)^2+v^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    _ = _ := by ring

end GBLinnikPolygon
