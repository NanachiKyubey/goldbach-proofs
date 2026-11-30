import Mathlib

/-!
# Algebra of the additive convolution of arbitrary real weights

This module collects purely algebraic facts about the additive convolution

`conv u v n = ∑ k ∈ Finset.range (n + 1), u k * v (n - k)`

of two arbitrary real weights `u v : ℕ → ℝ`: linearity in each argument, vanishing of the
convolution with the zero weight, scalar multiples, truncation to a finite support in either
argument, and the full bilinear expansion of a difference of weights in both arguments.

Everything here is elementary and depends on Mathlib only.
-/

namespace Conjectures.Goldbach.ConvolutionAlgebra_aux

/-- Additive convolution of two weights at `n`. -/
noncomputable def conv (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))

/-- Reindexing a sum over `range (n + 1)` by the reflection `k ↦ n - k`. -/
lemma sum_range_reflect' (f : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun k => f (n - k)) =
      Finset.sum (Finset.range (n + 1)) (fun k => f k) := by
  have h := Finset.sum_range_reflect f (n + 1)
  simpa only [Nat.add_sub_cancel] using h

/-- The additive convolution is symmetric in its two arguments. -/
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

/-- Linearity of the convolution in the left argument, additive form. -/
lemma conv_add_left (u₁ u₂ v : ℕ → ℝ) (n : ℕ) :
    conv (fun k => u₁ k + u₂ k) v n = conv u₁ v n + conv u₂ v n := by
  unfold conv
  simp only [add_mul, Finset.sum_add_distrib]

/-- Linearity of the convolution in the right argument, additive form. -/
lemma conv_add_right (u v₁ v₂ : ℕ → ℝ) (n : ℕ) :
    conv u (fun k => v₁ k + v₂ k) n = conv u v₁ n + conv u v₂ n := by
  unfold conv
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of the convolution in the left argument, subtractive form. -/
lemma conv_sub_left (u₁ u₂ v : ℕ → ℝ) (n : ℕ) :
    conv (fun k => u₁ k - u₂ k) v n = conv u₁ v n - conv u₂ v n := by
  unfold conv
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- Linearity of the convolution in the right argument, subtractive form. -/
lemma conv_sub_right (u v₁ v₂ : ℕ → ℝ) (n : ℕ) :
    conv u (fun k => v₁ k - v₂ k) n = conv u v₁ n - conv u v₂ n := by
  unfold conv
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Convolution with the zero weight on the left is zero. -/
lemma conv_zero_left (v : ℕ → ℝ) (n : ℕ) : conv (fun _ => 0) v n = 0 := by
  unfold conv
  simp only [zero_mul, Finset.sum_const_zero]

/-- Convolution with the zero weight on the right is zero. -/
lemma conv_zero_right (u : ℕ → ℝ) (n : ℕ) : conv u (fun _ => 0) n = 0 := by
  unfold conv
  simp only [mul_zero, Finset.sum_const_zero]

/-- A real scalar can be pulled out of the left argument. -/
lemma conv_smul_left (r : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    conv (fun k => r * u k) v n = r * conv u v n := by
  unfold conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- A real scalar can be pulled out of the right argument. -/
lemma conv_smul_right (r : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    conv u (fun k => r * v k) n = r * conv u v n := by
  unfold conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- If the left weight vanishes above `K`, the convolution only sees the first `K + 1` terms. -/
lemma conv_eq_sum_of_support_left {u v : ℕ → ℝ} {n K : ℕ} (hK : K ≤ n)
    (hu : ∀ k, K < k → u k = 0) :
    conv u v n = Finset.sum (Finset.range (K + 1)) (fun k => u k * v (n - k)) := by
  unfold conv
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k hk2 hk1
  have hk1' : K + 1 ≤ k := by simpa [Finset.mem_range] using hk1
  have hz : u k = 0 := hu k (by omega)
  rw [hz, zero_mul]

/-- If the right weight vanishes above `K`, the convolution only sees the last `K + 1` terms of
the left weight, that is the terms `u (n - k)` with `k ≤ K`. -/
lemma conv_eq_sum_of_support_right {u v : ℕ → ℝ} {n K : ℕ} (hK : K ≤ n)
    (hv : ∀ k, K < k → v k = 0) :
    conv u v n = Finset.sum (Finset.range (K + 1)) (fun k => u (n - k) * v k) := by
  have h := conv_eq_sum_of_support_left hK hv (u := v) (v := u)
  rw [conv_symm, h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Full bilinear expansion of a difference in both arguments. -/
lemma conv_sub_sub (a b c d : ℕ → ℝ) (n : ℕ) :
    conv (fun k => a k - b k) (fun k => c k - d k) n =
      conv a c n - conv a d n - conv b c n + conv b d n := by
  rw [conv_sub_left, conv_sub_right, conv_sub_right]
  ring

end Conjectures.Goldbach.ConvolutionAlgebra_aux

/-- Algebraic toolkit for the additive convolution of arbitrary real weights: linearity in each
argument, vanishing with the zero weight, scalar multiples, truncation to a finite support in
either argument, and the bilinear expansion of a difference in both arguments. -/
theorem Conjectures.Goldbach.ConvolutionAlgebra :
    ∀ (u v u₁ u₂ v₁ v₂ a b c d : ℕ → ℝ) (r : ℝ) (n : ℕ),
      let conv := fun (u v : ℕ → ℝ) (n : ℕ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
      conv (fun k => u₁ k + u₂ k) v n = conv u₁ v n + conv u₂ v n ∧
      conv u (fun k => v₁ k + v₂ k) n = conv u v₁ n + conv u v₂ n ∧
      conv (fun k => u₁ k - u₂ k) v n = conv u₁ v n - conv u₂ v n ∧
      conv u (fun k => v₁ k - v₂ k) n = conv u v₁ n - conv u v₂ n ∧
      conv (fun _ => 0) v n = 0 ∧
      conv u (fun _ => 0) n = 0 ∧
      conv (fun k => r * u k) v n = r * conv u v n ∧
      conv u (fun k => r * v k) n = r * conv u v n ∧
      conv (fun k => a k - b k) (fun k => c k - d k) n =
        conv a c n - conv a d n - conv b c n + conv b d n ∧
      (∀ K : ℕ, K ≤ n → (∀ k, K < k → u k = 0) →
        conv u v n = Finset.sum (Finset.range (K + 1)) (fun k => u k * v (n - k))) ∧
      (∀ K : ℕ, K ≤ n → (∀ k, K < k → v k = 0) →
        conv u v n = Finset.sum (Finset.range (K + 1)) (fun k => u (n - k) * v k)) := by
  intro u v u₁ u₂ v₁ v₂ a b c d r n
  dsimp only
  change Conjectures.Goldbach.ConvolutionAlgebra_aux.conv (fun k => u₁ k + u₂ k) v n =
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u₁ v n +
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u₂ v n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u (fun k => v₁ k + v₂ k) n =
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v₁ n +
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v₂ n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv (fun k => u₁ k - u₂ k) v n =
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u₁ v n -
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u₂ v n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u (fun k => v₁ k - v₂ k) n =
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v₁ n -
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v₂ n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv (fun _ => 0) v n = 0 ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u (fun _ => 0) n = 0 ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv (fun k => r * u k) v n =
      r * Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u (fun k => r * v k) n =
      r * Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v n ∧
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv (fun k => a k - b k) (fun k => c k - d k) n =
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv a c n -
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv a d n -
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv b c n +
        Conjectures.Goldbach.ConvolutionAlgebra_aux.conv b d n ∧
    (∀ K : ℕ, K ≤ n → (∀ k, K < k → u k = 0) →
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v n =
        Finset.sum (Finset.range (K + 1)) (fun k => u k * v (n - k))) ∧
    (∀ K : ℕ, K ≤ n → (∀ k, K < k → v k = 0) →
      Conjectures.Goldbach.ConvolutionAlgebra_aux.conv u v n =
        Finset.sum (Finset.range (K + 1)) (fun k => u (n - k) * v k))
  exact ⟨Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_add_left u₁ u₂ v n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_add_right u v₁ v₂ n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_sub_left u₁ u₂ v n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_sub_right u v₁ v₂ n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_zero_left v n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_zero_right u n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_smul_left r u v n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_smul_right r u v n,
    Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_sub_sub a b c d n,
    fun K hK hu => Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_eq_sum_of_support_left hK hu,
    fun K hK hv => Conjectures.Goldbach.ConvolutionAlgebra_aux.conv_eq_sum_of_support_right hK hv⟩
