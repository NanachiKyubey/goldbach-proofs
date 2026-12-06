import Goldbach.LinnikDefs

/-!
# Module H, part 3: orthogonality on the circle

`haar` is Lebesgue measure on `[0,1)`. For an integer `k`, `∫ e(kα) dα = [k = 0]`. Hence a
finite exponential sum integrates to the sum of its coefficients at frequency zero. The main
consequence is the inversion formula

  `∫ F(α)² G(α)^j e(-Nα) dα = Σ_{t : Fin j → Fin l} addCount a a N (N - powSum t)`,

including overshooting tuples, where both sides of each term vanish.
-/

namespace Goldbach

open Finset MeasureTheory Linnik

namespace LinnikAssembly

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma continuous_e_mul (k : ℝ) : Continuous fun α : ℝ => e (k * α) :=
  continuous_e.comp (continuous_const.mul continuous_id)

lemma integrable_haar {f : ℝ → ℂ} (hf : Continuous f) : Integrable f haar := by
  unfold haar circle
  exact (hf.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Set.Ico_subset_Icc_self

/-- Orthogonality of the characters on `[0,1)`. -/
lemma integral_e_int (k : ℤ) :
    ∫ α, e ((k : ℝ) * α) ∂haar = if k = 0 then 1 else 0 := by
  unfold haar circle
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk
    simp [e]
  · have hc : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hk') Complex.I_ne_zero
    have hfun : (fun α : ℝ => e ((k : ℝ) * α)) =
        fun α : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (α : ℂ)) := by
      funext α
      unfold e
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    rw [h1]
    simp

/-- A finite exponential sum integrates to its zero-frequency coefficients. -/
lemma integral_sum_e {ι : Type*} (S : Finset ι) (c : ι → ℂ) (k : ι → ℤ) :
    ∫ α, ∑ i ∈ S, c i * e ((k i : ℝ) * α) ∂haar = ∑ i ∈ S, if k i = 0 then c i else 0 := by
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_e_int]
    split_ifs <;> simp
  · intro i _
    exact integrable_haar (continuous_const.mul (continuous_e_mul _))

lemma integral_sum_sum_e {ι κ : Type*} (S : Finset ι) (T : Finset κ) (c : ι → κ → ℂ)
    (k : ι → κ → ℤ) :
    ∫ α, ∑ i ∈ S, ∑ j ∈ T, c i j * e ((k i j : ℝ) * α) ∂haar =
      ∑ i ∈ S, ∑ j ∈ T, if k i j = 0 then c i j else 0 := by
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => integral_sum_e T (c i) (k i)
  · intro i _
    exact integrable_haar
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_e_mul _))

lemma e_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    e (∑ i ∈ s, x i) = ∏ i ∈ s, e (x i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

lemma G_eq_fin (l : ℕ) (α : ℝ) : G l α = ∑ k : Fin l, e ((2 : ℝ) ^ (k.val + 1) * α) := by
  unfold G
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Fin.sum_univ_eq_sum_range (fun k => e ((2 : ℝ) ^ (1 + k) * α)) l]
  refine sum_congr rfl fun k _ => ?_
  rw [add_comm]

lemma G_pow (l j : ℕ) (α : ℝ) :
    G l α ^ j = ∑ t : Fin j → Fin l, e ((powSum t : ℝ) * α) := by
  rw [G_eq_fin, Finset.sum_pow', Fintype.piFinset_univ]
  refine sum_congr rfl fun t _ => ?_
  rw [← e_sum]
  congr 1
  unfold powSum
  push_cast
  rw [sum_mul]

lemma continuous_expSum (a : ℕ → ℂ) (N : ℕ) : Continuous (expSum a N) := by
  unfold expSum
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_e_mul _)

lemma continuous_G (l : ℕ) : Continuous (G l) := by
  unfold G
  exact continuous_finsetSum _ fun m _ => continuous_e_mul _

lemma expSum_sq (a : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum a N α ^ 2 =
      ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N, a m₁ * a m₂ * e (((m₁ + m₂ : ℕ) : ℝ) * α) := by
  rw [sq, expSum, sum_mul_sum]
  refine sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ => ?_
  rw [show (((m₁ + m₂ : ℕ) : ℝ) * α) = (m₁ : ℝ) * α + (m₂ : ℝ) * α by push_cast; ring,
    Fourier.e_add]
  ring

/-- The frequency-zero selection in a double sum is an additive count. -/
lemma sum_sum_ite_eq_addCount (a b : ℕ → ℂ) (N s : ℕ) :
    ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (N : ℤ)) = 0 then a m₁ * b m₂ else 0) =
      addCount a b N (N - s) := by
  unfold addCount
  rw [sum_filter]
  refine sum_congr rfl fun m₁ hm₁ => ?_
  have hm₁' := mem_Icc.mp hm₁
  have hinner : ∀ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (N : ℤ)) = 0 then a m₁ * b m₂ else 0) =
        if m₂ = N - s - m₁ then a m₁ * b m₂ else 0 := by
    intro m₂ hm₂
    have hm₂' := mem_Icc.mp hm₂
    by_cases h : m₂ = N - s - m₁
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [sum_congr rfl hinner, sum_ite_eq']
  by_cases hc : m₁ < N - s ∧ N - s - m₁ ≤ N
  · rw [if_pos hc, if_pos (mem_Icc.mpr ⟨by omega, by omega⟩)]
  · rw [if_neg hc, if_neg (fun h => hc ⟨by have := mem_Icc.mp h; omega, by omega⟩)]

/-- One power-of-two frequency: inversion for the square. -/
lemma integral_sq_e (a : ℕ → ℂ) (N s : ℕ) :
    ∫ α, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(N : ℝ) * α) ∂haar =
      addCount a a N (N - s) := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(N : ℝ) * α) =
      ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N, (a m₁ * a m₂) *
        e (((((m₁ + m₂ + s : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [expSum_sq, mul_assoc, sum_mul]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [mul_assoc, ← Fourier.e_add, ← Fourier.e_add]
    congr 2
    push_cast
    ring
  simp only [hpt]
  rw [integral_sum_sum_e, sum_sum_ite_eq_addCount]

/-- Inversion for the square against the `j`-th power of the powers-of-two sum. -/
lemma integral_sq_G_pow (a : ℕ → ℂ) (N l j : ℕ) :
    ∫ α, expSum a N α ^ 2 * G l α ^ j * e (-(N : ℝ) * α) ∂haar =
      ∑ t : Fin j → Fin l, addCount a a N (N - powSum t) := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * G l α ^ j * e (-(N : ℝ) * α) =
      ∑ t : Fin j → Fin l, expSum a N α ^ 2 * e ((powSum t : ℝ) * α) * e (-(N : ℝ) * α) := by
    intro α
    rw [G_pow, mul_sum, sum_mul]
  simp only [hpt]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun t _ => integral_sq_e a N (powSum t)
  · intro t _
    exact integrable_haar
      ((((continuous_expSum a N).pow 2).mul (continuous_e_mul _)).mul (continuous_e_mul _))

end LinnikAssembly

end Goldbach
