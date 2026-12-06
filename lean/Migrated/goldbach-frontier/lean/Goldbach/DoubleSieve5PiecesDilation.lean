import Goldbach.DoubleSieve5Defs

/-! Dilation by the product of the two unstopped prefixes. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

theorem mask_divisor_dilation {j l d : ℕ} (hj : 0 < j) :
    j ∣ l * d ↔ j / j.gcd l ∣ d := by
  let b := j.gcd l
  have hb : 0 < b := Nat.gcd_pos_of_pos_left l hj
  have hcop : (j / b).Coprime (l / b) := Nat.coprime_div_gcd_div_gcd hb
  have hcancel : j ∣ l * d ↔ j / b ∣ (l / b) * d := by
    rw [← Nat.mul_dvd_mul_iff_left (b := j / b) (c := (l / b) * d) hb, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left j l), Nat.mul_div_cancel' (Nat.gcd_dvd_right j l)]
  exact hcancel.trans ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem mask_quotient_dilation {j l d : ℕ} (hj : 0 < j) (h : j ∣ l * d) :
    l * d / j = (l / j.gcd l) * (d / (j / j.gcd l)) := by
  let b := j.gcd l
  have hred : j / b ∣ d := (mask_divisor_dilation hj).1 h
  have heq : j * ((l / b) * (d / (j / b))) = l * d := by
    calc
      _ = (b * (j / b)) * ((l / b) * (d / (j / b))) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left j l)]
      _ = (b * (l / b)) * ((j / b) * (d / (j / b))) := by ac_rfl
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right j l), Nat.mul_div_cancel' hred]
  rw [← heq, Nat.mul_div_cancel_left _ hj]

theorem mask_coprime_dilation {j l d v : ℕ} (hj : 0 < j) (h : j ∣ l * d) :
    (l * d / j).Coprime v ↔ (l / j.gcd l).Coprime v ∧ (d / (j / j.gcd l)).Coprime v := by
  rw [mask_quotient_dilation hj h, Nat.coprime_mul_iff_left]

theorem mask_character_dilation {q j l d : ℕ} (χ : DirichletCharacter ℂ q)
    (hj : 0 < j) (h : j ∣ l * d) :
    χ ((l * d / j : ℕ) : ZMod q) =
      χ ((l / j.gcd l : ℕ) : ZMod q) * χ ((d / (j / j.gcd l) : ℕ) : ZMod q) := by
  rw [mask_quotient_dilation hj h, Nat.cast_mul, map_mul]

/-- A nontrivial reduced divisor mask either selects a unique prime or has empty support. -/
theorem mask_prime_eq {j l p : ℕ} (hj : 0 < j) (hp : p.Prime)
    (hdiv : j ∣ l * p) (hne : j / j.gcd l ≠ 1) :
    p = j / j.gcd l :=
  ((Nat.dvd_prime hp).mp ((mask_divisor_dilation hj).mp hdiv)).resolve_left hne |>.symm

/-- The short coefficient is zero off the multiples of the dilation. -/
def dilatedCoefficient (l : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if l ∣ n then c (n / l) else 0

def undilatedDyad (X l : ℕ) (D : ℝ) : Finset ℕ :=
  ((dyad X D).filter (l ∣ ·)).image fun n => n / l

theorem mem_undilatedDyad {X l d : ℕ} {D : ℝ} (hl : 0 < l) :
    d ∈ undilatedDyad X l D ↔ l * d ∈ dyad X D := by
  constructor
  · intro hd
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
    obtain ⟨hnD, hnDiv⟩ := mem_filter.mp hn
    rwa [Nat.mul_div_cancel' hnDiv]
  · intro hd
    exact mem_image.mpr ⟨l * d, mem_filter.mpr ⟨hd, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hl⟩

/-- Dilation moves both prefixes into the short index, keeping the product cut exact. -/
theorem boxSum_dilation (X l : ℕ) (hl : 0 < l) (b : TwoSmoothBox) (c : ℕ → ℂ) (α : ℝ) :
    boxSum X {b with c := dilatedCoefficient l c} α =
      ∑ d ∈ undilatedDyad X l b.short, ∑ u ∈ dyad X b.left, ∑ v ∈ dyad X b.right,
        if ((l * d : ℕ) : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧
          ((l * d * u * v : ℕ) : ℝ) ∈ b.productCut ∧ l * d * u * v ≤ Y X then
          c d * smooth b.leftLog u * smooth b.rightLog v * e ((l * d * u * v : ℕ) * α)
        else 0 := by
  simp only [boxSum, boxSumWith, and_true]
  rw [← sum_filter_add_sum_filter_not (dyad X b.short) (l ∣ ·)]
  have hzero : (∑ n ∈ (dyad X b.short).filter (fun n => ¬ l ∣ n),
      ∑ u ∈ dyad X b.left, ∑ v ∈ dyad X b.right,
        if (n : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧
          ((n * u * v : ℕ) : ℝ) ∈ b.productCut ∧ n * u * v ≤ Y X then
          dilatedCoefficient l c n * smooth b.leftLog u * smooth b.rightLog v *
            e ((n * u * v : ℕ) * α)
        else 0) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp [dilatedCoefficient, (mem_filter.mp hn).2]
  rw [hzero, add_zero]
  apply sum_nbij' (fun n => n / l) (fun d => l * d)
  · intro n hn
    exact mem_image.mpr ⟨n, hn, rfl⟩
  · intro d hd
    exact mem_filter.mpr ⟨(mem_undilatedDyad hl).mp hd, dvd_mul_right _ _⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro d _
    exact Nat.mul_div_cancel_left _ hl
  · intro n hn
    have hdvd := (mem_filter.mp hn).2
    simp only [Nat.mul_div_cancel' hdvd, dilatedCoefficient, if_pos hdvd]

end
end Goldbach.DS5Pieces
