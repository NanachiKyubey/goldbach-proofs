import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private theorem split_range (J L : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ range (J*L), f t) = ∑ i ∈ range J, ∑ t ∈ range L, f (i*L+t) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem difference_sum (J : ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ range J, ∑ j ∈ range J, (u i-u j)*(v i-v j)) =
      2*((J:ℝ)*(∑ i ∈ range J, u i*v i) - (∑ i ∈ range J,u i)*(∑ i ∈ range J,v i)) := by
  have h (i j : ℕ) : (u i-u j)*(v i-v j) =
      u i*v i-u i*v j-v i*u j+u j*v j := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

theorem Conjectures.Cuts.Taskff85c3769498e47804e14c09 : (have x1 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun (x1 x2 : ℕ) (x3 x4 : ℕ → ℝ) => ∑ x5 ∈ Finset.range x1, x3 (x2 + x5) * x4 (x2 + x5) - ((∑ x5 ∈ Finset.range x1, x3 (x2 + x5)) * ∑ x5 ∈ Finset.range x1, x4 (x2 + x5)) / ↑x1; ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → ∀ (x6 x7 : ℕ → ℝ) (x8 : ℝ), (0 : ℝ) ≤ x8 → (∀ x10 ∈ Finset.range x2, |∑ x12 ∈ Finset.range x3, x6 (x10 * x3 + x12) - ↑x3| ≤ x8 * ↑x3 ∧ |∑ x12 ∈ Finset.range x3, x7 (x10 * x3 + x12) - ↑x3| ≤ x8 * ↑x3) → ∑ x11 ∈ Finset.range x2, x1 x3 (x11 * x3) x6 x7 - (2 : ℝ) * x8 ^ (2 : ℕ) * ↑(x2 * x3) ≤ x1 (x2 * x3) (0 : ℕ) x6 x7) := by
  intro cov J L hJ hL a b δ hδ hm
  let u := fun i : ℕ => ∑ t ∈ range L, a (i*L+t)
  let v := fun i : ℕ => ∑ t ∈ range L, b (i*L+t)
  let z := fun i : ℕ => ∑ t ∈ range L, a (i*L+t)*b (i*L+t)
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have dif {s t : ℝ} (hs : |s-(L:ℝ)| ≤ δ*L) (ht : |t-(L:ℝ)| ≤ δ*L) :
      |s-t| ≤ 2*δ*L := by
    obtain ⟨hs1,hs2⟩ := abs_le.mp hs
    obtain ⟨ht1,ht2⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have pair (i : ℕ) (hi : i ∈ range J) (j : ℕ) (hj' : j ∈ range J) :
      -((2*δ*L)^2) ≤ (u i-u j)*(v i-v j) := by
    have hu := dif (hm i hi).1 (hm j hj').1
    have hv := dif (hm i hi).2 (hm j hj').2
    have hab : |(u i-u j)*(v i-v j)| ≤ (2*δ*L)^2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hu hv (abs_nonneg _) (by positivity)
    exact (abs_le.mp hab).1
  have lower := sum_le_sum fun i hi => sum_le_sum (pair i hi)
  simp only [sum_const, card_range, nsmul_eq_mul] at lower
  rw [difference_sum] at lower
  have masses : -(2*δ^2)*((J:ℝ)*L)^2 ≤
      (J:ℝ)*(∑ i ∈ range J,u i*v i) - (∑ i ∈ range J,u i)*(∑ i ∈ range J,v i) := by
    linarith only [lower]
  have covFine : (∑ i ∈ range J, cov L (i*L) a b) =
      (∑ i ∈ range J, z i) - (∑ i ∈ range J,u i*v i)/L := by
    change (∑ i ∈ range J, (z i-u i*v i/(L:ℝ))) = _
    rw [sum_sub_distrib, sum_div]
  have covAll : cov (J*L) 0 a b = (∑ i ∈ range J,z i) -
      (∑ i ∈ range J,u i)*(∑ i ∈ range J,v i)/((J:ℝ)*L) := by
    simp only [cov, Nat.zero_add, Nat.cast_mul]
    rw [split_range J L (fun t => a t*b t), split_range J L a, split_range J L b]
  rw [covFine, covAll, Nat.cast_mul]
  have hc : (0:ℝ) < (J:ℝ)*L := mul_pos hj hl
  apply (le_of_sub_nonneg ?_)
  calc
    0 ≤ ((J:ℝ)*(∑ i ∈ range J,u i*v i) - (∑ i ∈ range J,u i)*(∑ i ∈ range J,v i) +
        (2*δ^2)*((J:ℝ)*L)^2) / ((J:ℝ)*L) := div_nonneg (by linarith only [masses]) hc.le
    _ = _ := by field_simp; ring
