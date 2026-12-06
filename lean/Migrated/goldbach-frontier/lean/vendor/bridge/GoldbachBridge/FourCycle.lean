import GoldbachBridge.AllCofactors

namespace GoldbachBridge.RoughReflection
open Finset

/-- Gram energy of a rectangular real array; expanding the squares counts signed cycles. -/
def gramEnergy {ι κ : Type*} (s : Finset ι) (t : Finset κ) (M : ι → κ → ℝ) : ℝ :=
  ∑ w ∈ t ×ˢ t, (∑ i ∈ s, M i w.1 * M i w.2)^2

theorem gram_expansion {ι κ : Type*} (s : Finset ι) (t : Finset κ) (M : ι → κ → ℝ)
    (b : κ → ℝ) :
    (∑ i ∈ s, (∑ j ∈ t, M i j*b j)^2) =
    ∑ w ∈ t ×ˢ t, (b w.1*b w.2) * ∑ i ∈ s, M i w.1 * M i w.2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A coefficient-independent sufficient condition, in fourth powers. -/
theorem bilinear_four_cycle {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (M : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i ∈ s, a i * ∑ j ∈ t, M i j*b j)^4 ≤
    (∑ i ∈ s, (a i)^2)^2 * (∑ j ∈ t, (b j)^2)^2 * gramEnergy s t M := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s a (fun i => ∑ j ∈ t, M i j*b j)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (t ×ˢ t)
    (fun w => b w.1*b w.2) (fun w => ∑ i ∈ s, M i w.1 * M i w.2)
  have hpair : (∑ w ∈ t ×ˢ t, (b w.1*b w.2)^2) = (∑ j ∈ t, (b j)^2)^2 := by
    rw [Finset.sum_product, sq (∑ j ∈ t, (b j)^2), Finset.sum_mul]
    simp_rw [mul_pow, Finset.mul_sum]
  rw [← gram_expansion, hpair] at h2
  calc
    _ = ((∑ i ∈ s, a i * ∑ j ∈ t, M i j*b j)^2)^2 := by ring
    _ ≤ ((∑ i ∈ s, (a i)^2) * (∑ i ∈ s, (∑ j ∈ t, M i j*b j)^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
/-- Exact row and column cancellation can coexist with maximal rectangle energy. -/
theorem checkerboard_obstruction :
    let M : Fin 2 → Fin 2 → ℝ := fun i j => if i=j then 1 else -1
    (∀ i, (∑ j, M i j) = 0) ∧ (∀ j, (∑ i, M i j) = 0) ∧
    gramEnergy univ univ M = 16 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  · unfold gramEnergy
    rw [Finset.sum_product]
    norm_num [Fin.sum_univ_two]

/-- Spacing among solutions on a line of the determinant variety. The
loss in spacing divides the fixed target, even for composite moduli. -/
theorem corner_spacing {N u v w g : ℕ} (hg : 0 < g)
    (hv : u*v ≡ N [MOD g]) (hw : u*w ≡ N [MOD g]) :
    v ≡ w [MOD g/(g.gcd u)] ∧ g.gcd u ∣ g.gcd N := by
  refine ⟨(hv.trans hw.symm).cancel_left_div_gcd hg, Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_⟩
  have he := hv.of_dvd (Nat.gcd_dvd_left g u)
  have h0 : u*v ≡ 0 [MOD g.gcd u] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right g u).trans (dvd_mul_right u v))
  exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans h0)

theorem translated_determinant (N r s k l : ℤ) :
    (N-r*k)*(N-s*l) - (N-r*l)*(N-s*k) = -N*(r-s)*(k-l) := by ring

end GoldbachBridge.RoughReflection
