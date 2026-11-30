import Mathlib

namespace Conjectures.Goldbach.ConvolutionBasics_aux

/-- Additive convolution of two weights at `n`. -/
noncomputable def conv (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))

lemma sum_range_reflect' (f : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun k => f (n - k)) =
      Finset.sum (Finset.range (n + 1)) (fun k => f k) := by
  have h := Finset.sum_range_reflect f (n + 1)
  simpa only [Nat.add_sub_cancel] using h

lemma conv_symm (u v : ℕ → ℝ) (n : ℕ) : conv u v n = conv v u n := by
  unfold conv
  calc Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
      = Finset.sum (Finset.range (n + 1)) (fun k => v (n - k) * u k) :=
        Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    _ = Finset.sum (Finset.range (n + 1)) (fun k => v k * u (n - k)) := by
        have h := sum_range_reflect' (fun k => v k * u (n - k)) n
        rw [← h]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
        rw [Nat.sub_sub_self hk']

lemma sum_sq_reflect (u : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun k => (u (n - k)) ^ 2) =
      Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2) :=
  sum_range_reflect' (fun k => (u k) ^ 2) n

/-- Cauchy–Schwarz for the additive convolution of arbitrary weights. -/
lemma conv_le_sqrt_mul_sqrt (u v : ℕ → ℝ) (n : ℕ) :
    conv u v n ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)) *
      Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2)) := by
  have hcs : (Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))) ^ 2 ≤
      (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)) *
        (Finset.sum (Finset.range (n + 1)) (fun k => (v (n - k)) ^ 2)) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (fun k => u k) (fun k => v (n - k))
  rw [sum_sq_reflect v n] at hcs
  have hA : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqA : (Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2))) ^ 2 =
      Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2) := Real.sq_sqrt hA
  have hsqB : (Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2))) ^ 2 =
      Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2) := Real.sq_sqrt hB
  have hprod : 0 ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)) *
      Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold conv
  by_cases h : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
  · nlinarith
  · linarith

/-- A single non-negative term is bounded by the convolution. -/
lemma term_le_conv {u v : ℕ → ℝ} {n p : ℕ} (hp : p ≤ n)
    (h : ∀ k ∈ Finset.range (n + 1), 0 ≤ u k * v (n - k)) :
    u p * v (n - p) ≤ conv u v n := by
  unfold conv
  exact Finset.single_le_sum h (Finset.mem_range.mpr (by omega))

lemma conv_nonneg {u v : ℕ → ℝ} (n : ℕ) (h : ∀ k, 0 ≤ u k) (h' : ∀ k, 0 ≤ v k) :
    0 ≤ conv u v n := by
  unfold conv
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (h k) (h' (n - k)))

/-- If `u` vanishes above `K` the convolution only sees the first `K + 1` terms. -/
lemma conv_eq_sum_of_support {u v : ℕ → ℝ} {n K : ℕ} (hK : K ≤ n)
    (hu : ∀ k, K < k → u k = 0) :
    conv u v n = Finset.sum (Finset.range (K + 1)) (fun k => u k * v (n - k)) := by
  unfold conv
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k hk2 hk1
  have hk1' : K + 1 ≤ k := by simpa [Finset.mem_range] using hk1
  have hz : u k = 0 := hu k (by omega)
  rw [hz, zero_mul]

end Conjectures.Goldbach.ConvolutionBasics_aux

theorem Conjectures.Goldbach.ConvolutionBasics :
    ∀ (u v : ℕ → ℝ) (n : ℕ),
      let conv := fun (u v : ℕ → ℝ) (n : ℕ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
      conv u v n = conv v u n ∧
      conv u v n ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)) *
        Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2)) ∧
      Finset.sum (Finset.range (n + 1)) (fun k => (u (n - k)) ^ 2) =
        Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2) := by
  intro u v n
  dsimp only
  change Conjectures.Goldbach.ConvolutionBasics_aux.conv u v n =
      Conjectures.Goldbach.ConvolutionBasics_aux.conv v u n ∧
    Conjectures.Goldbach.ConvolutionBasics_aux.conv u v n ≤
      Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)) *
        Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (v k) ^ 2)) ∧
    Finset.sum (Finset.range (n + 1)) (fun k => (u (n - k)) ^ 2) =
      Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2)
  exact ⟨Conjectures.Goldbach.ConvolutionBasics_aux.conv_symm u v n,
    Conjectures.Goldbach.ConvolutionBasics_aux.conv_le_sqrt_mul_sqrt u v n,
    Conjectures.Goldbach.ConvolutionBasics_aux.sum_sq_reflect u n⟩
