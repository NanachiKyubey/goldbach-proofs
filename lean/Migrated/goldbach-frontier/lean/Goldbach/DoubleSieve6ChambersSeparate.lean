import Goldbach.DoubleSieve6ChambersCover

/-! Closed separating planes for two simplices of a chamber. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory Set
open DS5Score (Lanes)

structure Separator (n : ℕ) where
  coeff : Fin n → Lanes
  threshold : Lanes

/-- Cross-multiplied test of the two opposite closed halfspaces in grid
coordinates. -/
def Separator.pointCheck {n : ℕ} (P : Separator n) (p : Point (n + 1)) (left : Bool) : Bool :=
  let a := (∑ i, (P.coeff i).pos * p.num i.castSucc) + P.threshold.neg * p.den
  let b := (∑ i, (P.coeff i).neg * p.num i.castSucc) + P.threshold.pos * p.den
  if left then decide (a ≤ b) else decide (b ≤ a)

def Separator.check {n : ℕ} (P : Separator n) (A B : Simplex n) : Bool :=
  (List.finRange n).any (fun i => decide ((P.coeff i).pos ≠ (P.coeff i).neg)) &&
    (List.finRange (n + 1)).all (fun j => P.pointCheck (A j) true && P.pointCheck (B j) false)

noncomputable section

private def Separator.linear {n : ℕ} (P : Separator n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ((P.coeff i).value : ℝ) • LinearMap.proj i

private theorem Separator.linear_apply {n : ℕ} (P : Separator n) (x : Fin n → ℝ) :
    P.linear x = ∑ i, ((P.coeff i).value : ℝ) * x i := by
  simp [Separator.linear, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem Separator.point_sound {n : ℕ} {P : Separator n} {p : Point (n + 1)}
    {g : Grid} (hg : 0 < g.denominator) (hp : 0 < p.den) {left : Bool}
    (h : P.pointCheck p left = true) :
    if left then g.denominator * P.linear (fun i => p.coordinates g i.castSucc) ≤ (P.threshold.value : ℝ)
    else (P.threshold.value : ℝ) ≤ g.denominator * P.linear (fun i => p.coordinates g i.castSucc) := by
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hp
  have he : (g.denominator : ℝ) * P.linear (fun i => p.coordinates g i.castSucc) =
      ((∑ i, ((P.coeff i).pos : ℝ) * p.num i.castSucc) -
        (∑ i, ((P.coeff i).neg : ℝ) * p.num i.castSucc)) / p.den := by
    simp only [Separator.linear_apply, Lanes.value, Int.cast_sub, Int.cast_natCast, Point.coordinates,
      ← mul_div_assoc, ← sum_div, sub_mul, sum_sub_distrib]
    field_simp
  rw [he]
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, Separator.pointCheck, decide_eq_true_eq] at h ⊢
  · rw [le_div_iff₀ hd]
    have hh : (∑ i, ((P.coeff i).neg : ℝ) * p.num i.castSucc) + (P.threshold.pos : ℝ) * p.den ≤
        (∑ i, ((P.coeff i).pos : ℝ) * p.num i.castSucc) + (P.threshold.neg : ℝ) * p.den := by exact_mod_cast h
    simp only [Lanes.value, Int.cast_sub, Int.cast_natCast, sub_mul]
    linarith only [hh]
  · rw [div_le_iff₀ hd]
    have hh : (∑ i, ((P.coeff i).pos : ℝ) * p.num i.castSucc) + (P.threshold.neg : ℝ) * p.den ≤
        (∑ i, ((P.coeff i).neg : ℝ) * p.num i.castSucc) + (P.threshold.pos : ℝ) * p.den := by exact_mod_cast h
    simp only [Lanes.value, Int.cast_sub, Int.cast_natCast, sub_mul]
    linarith only [hh]

private theorem Separator.combination {n : ℕ} (P : Separator n) (g : Grid)
    (T : Simplex n) {x : Fin n → ℝ} {w : Fin (n + 1) → ℝ}
    (hx : ∀ i, x i = ∑ j, w j * T.free g j i) :
    (g.denominator : ℝ) * P.linear x = ∑ j, w j * (g.denominator * P.linear (T.free g j)) := by
  simp only [Separator.linear_apply, hx]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- Vertices on opposite sides of a nonconstant checked plane give null
overlap in eliminated-coordinate measure. -/
theorem Separator.aedisjoint_of_check {n : ℕ} {P : Separator n} {g : Grid} {A B : Simplex n}
    (hg : 0 < g.denominator) (ha : ∀ j, 0 < (A j).den) (hb : ∀ j, 0 < (B j).den)
    (h : P.check A B = true) : AEDisjoint volume (A.hull g) (B.hull g) := by
  let M : (Fin n → ℝ) →ₗ[ℝ] ℝ := (g.denominator : ℝ) • P.linear
  simp only [Separator.check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq] at h
  obtain ⟨⟨i, hi⟩, hside⟩ := h
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg
  have hi' : ((P.coeff i).value : ℝ) ≠ 0 := by
    simp only [Lanes.value, Int.cast_sub, Int.cast_natCast, sub_ne_zero]
    exact_mod_cast hi
  have hN : ∃ x y, M.toAffineMap x ≠ M.toAffineMap y := by
    refine ⟨Pi.single i 1, 0, ?_⟩
    have hval : P.linear (Pi.single i 1) = ((P.coeff i).value : ℝ) := by
      classical
      simp only [Separator.linear_apply, Pi.single_apply]
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    simpa [M, hval] using mul_ne_zero hG.ne' hi'
  have hz := volume_affine_level M.toAffineMap (P.threshold.value : ℝ) hN
  change volume (A.hull g ∩ B.hull g) = 0
  apply measure_mono_null _ hz
  rintro x ⟨⟨w, hw, hws, hx⟩, ⟨v, hv, hvs, hy⟩⟩
  have hleft : (g.denominator : ℝ) * P.linear x ≤ (P.threshold.value : ℝ) := by
    rw [P.combination g A hx]
    calc
      _ ≤ ∑ j, w j * (P.threshold.value : ℝ) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (P.point_sound hg (ha j) (hside j).1) (hw j)
      _ = _ := by rw [← sum_mul, hws, one_mul]
  have hright : (P.threshold.value : ℝ) ≤ (g.denominator : ℝ) * P.linear x := by
    rw [P.combination g B hy]
    calc
      _ = ∑ j, v j * (P.threshold.value : ℝ) := by rw [← sum_mul, hvs, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (P.point_sound hg (hb j) (hside j).2) (hv j)
  exact le_antisymm hleft hright

end
end Goldbach.DS6.Finite
