import Goldbach.DoubleSieve5TypeI2Shell
import Goldbach.SieveRangePiecesAuxBasic

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

theorem retained_reduced_modulus {X q V : ℕ} {r : ℝ} (hx : 1 ≤ x X)
    (hq : x X ^ (1 / 2 - r) < (q : ℝ)) (hqQ : q ≤ Q X) (hV : 0 < V)
    (hV' : (V : ℝ) ≤ x X ^ r) :
    let h := q / q.gcd V
    x X ^ (1 / 2 - 2 * r) < (h : ℝ) ∧ (h : ℝ) ≤ Real.sqrt (x X) ∧ h ∣ q := by
  dsimp only
  have hx₀ := zero_lt_one.trans_le hx
  have hQ : (q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  let g := q.gcd V
  let h := q / g
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hh : g * h = q := Nat.mul_div_cancel_left' hgq
  have hdiv : h ∣ q := ⟨g, by rw [← hh, Nat.mul_comm]⟩
  have hgn : (g : ℝ) ≤ x X ^ r :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hV (Nat.gcd_dvd_right q V))).trans hV'
  have hp : (0 : ℝ) < q := (Real.rpow_pos_of_pos hx₀ _).trans hq
  have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hh.symm
  have h₁ : x X ^ (1 / 2 - r) < (h : ℝ) * x X ^ r := calc
    _ < (q : ℝ) := hq
    _ ≤ _ := by
      rw [hqR, mul_comm (h : ℝ)]
      exact mul_le_mul_of_nonneg_right hgn (Nat.cast_nonneg _)
  have hre : x X ^ (1 / 2 - r) = x X ^ (1 / 2 - 2 * r) * x X ^ r := by
    rw [← Real.rpow_add hx₀]
    congr 1
    ring
  exact ⟨lt_of_mul_lt_mul_right (by rwa [← hre]) (Real.rpow_nonneg hx₀.le _),
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.cast_pos.mp hp) hdiv)).trans hQ, hdiv⟩

theorem retained_divided_scales {X d e₁ e₂ : ℕ} {b : TwoSmoothBox} {K r : ℝ}
    (hx : 1 ≤ x X) (hK : 1 ≤ K) (hr : 0 < r) (hBox : FixedBox X b K)
    (hsides : RetainedSides X b r) (hd : 0 < d) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hV : (d * e₁ * e₂ : ℝ) ≤ x X ^ r) :
    let A := b.left / e₁
    let B := b.right / e₂
    let F := b.short / d
    let V : ℝ := d * e₁ * e₂
    x X ^ (19 * r) ≤ A ∧ x X ^ (19 * r) ≤ B ∧ x X ^ (9 * r) / K ≤ F ∧
      A ≤ x X ∧ B ≤ x X ∧ F ≤ K * x X ∧
      x X / K ≤ V * A * B * F ∧ V * A * B * F ≤ K * x X := by
  dsimp only
  have hx₀ := zero_lt_one.trans_le hx
  have hK₀ := zero_lt_one.trans_le hK
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h₁R : (0 : ℝ) < e₁ := Nat.cast_pos.mpr he₁
  have h₂R : (0 : ℝ) < e₂ := Nat.cast_pos.mpr he₂
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have he₁1 : (1 : ℝ) ≤ e₁ := Nat.one_le_cast.mpr he₁
  have he₂1 : (1 : ℝ) ≤ e₂ := Nat.one_le_cast.mpr he₂
  have hdV : (d : ℝ) ≤ x X ^ r := (calc
    (d : ℝ) = (d : ℝ) * 1 * 1 := by ring
    _ ≤ (d : ℝ) * e₁ * e₂ := by gcongr).trans hV
  have h₁V : (e₁ : ℝ) ≤ x X ^ r := (calc
    (e₁ : ℝ) = (1 : ℝ) * e₁ * 1 := by ring
    _ ≤ (d : ℝ) * e₁ * e₂ := by gcongr).trans hV
  have h₂V : (e₂ : ℝ) ≤ x X ^ r := (calc
    (e₂ : ℝ) = (1 : ℝ) * 1 * e₂ := by ring
    _ ≤ (d : ℝ) * e₁ * e₂ := by gcongr).trans hV
  obtain ⟨hLeft, hRight, hMin⟩ := hsides
  have hlo := (le_min_iff.mp hMin)
  have hl₀ := zero_lt_one.trans_le hBox.2.1
  have hr₀ := zero_lt_one.trans_le hBox.2.2.1
  have hA : x X ^ (19 * r) ≤ b.left / e₁ := by
    apply (le_div_iff₀ h₁R).2
    calc
      _ ≤ x X ^ (19 * r) * x X ^ r := by gcongr
      _ = x X ^ (20 * r) := by rw [← Real.rpow_add hx₀]; congr 1; ring
      _ ≤ _ := hlo.1
  have hB : x X ^ (19 * r) ≤ b.right / e₂ := by
    apply (le_div_iff₀ h₂R).2
    calc
      _ ≤ x X ^ (19 * r) * x X ^ r := by gcongr
      _ = x X ^ (20 * r) := by rw [← Real.rpow_add hx₀]; congr 1; ring
      _ ≤ _ := hlo.2
  have hmax : x X ^ (1 / 2 - 5 * r) ≤ x X :=
    (Real.rpow_le_rpow_of_exponent_le hx (show 1 / 2 - 5 * r ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hF : x X ^ (9 * r) / K ≤ b.short / d := by
    apply (le_div_iff₀ hdR).2
    apply le_of_mul_le_mul_right _ (mul_pos hl₀ hr₀)
    calc
      _ ≤ x X ^ (9 * r) / K * x X ^ r * (x X ^ (1 / 2 - 5 * r) * x X ^ (1 / 2 - 5 * r)) := by gcongr
      _ = x X / K := by
        rw [show x X ^ (9 * r) / K * x X ^ r *
          (x X ^ (1 / 2 - 5 * r) * x X ^ (1 / 2 - 5 * r)) =
          (x X ^ (9 * r) * x X ^ r *
            (x X ^ (1 / 2 - 5 * r) * x X ^ (1 / 2 - 5 * r))) / K by ring]
        have he : x X ^ (9 * r) * x X ^ r *
            (x X ^ (1 / 2 - 5 * r) * x X ^ (1 / 2 - 5 * r)) = x X := by
          simp only [← Real.rpow_add hx₀]
          rw [show 9 * r + r + ((1 / 2 - 5 * r) + (1 / 2 - 5 * r)) = (1 : ℝ) by ring,
            Real.rpow_one]
        rw [he]
      _ ≤ _ := by rw [← mul_assoc b.short]; exact hBox.2.2.2.1
  have hshort : b.short ≤ K * x X := calc
    _ = b.short * 1 * 1 := by ring
    _ ≤ b.short * b.left * b.right :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBox.2.1 (zero_le_one.trans hBox.1)) hBox.2.2.1
        zero_le_one (mul_nonneg (zero_le_one.trans hBox.1) hl₀.le)
    _ ≤ _ := hBox.2.2.2.2.1
  have heq : (d : ℝ) * e₁ * e₂ * (b.left / e₁) * (b.right / e₂) * (b.short / d) =
      b.short * b.left * b.right := by field_simp
  rw [heq]
  exact ⟨hA, hB, hF, (div_le_self hl₀.le he₁1).trans (hLeft.trans hmax),
    (div_le_self hr₀.le he₂1).trans (hRight.trans hmax),
    (div_le_self (zero_le_one.trans hBox.1) hd1).trans hshort, hBox.2.2.2.1, hBox.2.2.2.2.1⟩

theorem retained_rectangle_product {X h : ℕ} {r K A B F V : ℝ} (hx : 1 ≤ x X)
    (hK : 0 < K) (hA : 0 < A) (hB : 0 < B) (hF : 0 < F) (hh : 0 < (h : ℝ))
    (hh' : (h : ℝ) ≤ Real.sqrt (x X)) (hV : V ≤ x X ^ r)
    (hprod : x X / K ≤ V * A * B * F)
    {p : ℤ × ℤ}
    (hp : p ∈ dualRectangle (x X ^ (12 * r) / (A / h)) (x X ^ (12 * r) / (B / h))) :
    |((p.1 * p.2 : ℤ) : ℝ)| ≤ K * F * x X ^ (25 * r) := by
  obtain ⟨hp₁, hp₂⟩ := mem_dualRectangle.mp hp
  have hx₀ := zero_lt_one.trans_le hx
  have hAB : 0 < A * B := mul_pos hA hB
  have hV' : x X / (A * B) ≤ K * V * F := by
    apply (div_le_iff₀ hAB).2
    nlinarith only [(div_le_iff₀ hK).mp hprod]
  have hs : (h : ℝ) ^ 2 ≤ x X :=
    (pow_le_pow_left₀ hh.le hh' 2).trans_eq (Real.sq_sqrt hx₀.le)
  calc
    _ = |(p.1 : ℝ)| * |(p.2 : ℝ)| := by rw [Int.cast_mul, abs_mul]
    _ ≤ (x X ^ (12 * r) / (A / h)) * (x X ^ (12 * r) / (B / h)) :=
      mul_le_mul hp₁ hp₂ (abs_nonneg _) (by positivity)
    _ = (x X ^ (12 * r)) ^ 2 * ((h : ℝ) ^ 2 / (A * B)) := by
      field_simp
    _ ≤ (x X ^ (12 * r)) ^ 2 * (K * V * F) := by
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hs hAB.le).trans hV') (sq_nonneg _)
    _ ≤ (x X ^ (12 * r)) ^ 2 * (K * x X ^ r * F) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx₀.le]
      push_cast
      rw [show (12 * r * 2 : ℝ) = 24 * r by ring]
      rw [show x X ^ (24 * r) * (K * x X ^ r * F) =
        (K * F) * (x X ^ (24 * r) * x X ^ r) by ring, ← Real.rpow_add hx₀]
      congr 2
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
