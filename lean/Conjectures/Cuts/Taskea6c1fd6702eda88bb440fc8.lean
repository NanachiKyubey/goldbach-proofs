import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory

namespace TaskEa6cAux

noncomputable def E (x : ℝ) : ℂ := Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

theorem E_cont : Continuous E := by
  unfold E; fun_prop

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_E_int (k : ℤ) :
    (∫ β in (0 : ℝ)..1, E (k * β)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    norm_num [E]
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk']
    have hfun : (fun β : ℝ => E (k * β)) =
        fun β : ℝ => Complex.exp ((2 * Real.pi * k * Complex.I) * β) := by
      funext β
      unfold E
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : (2 * Real.pi * k * Complex.I) * ((1 : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem ortho (n : ℕ) (hn : 6 ≤ n) (θ : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1,
      ((∑ x ∈ {x ∈ Finset.range (n + 1) | 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x}, (θ x : ℂ) * E ((x : ℝ) * α)) *
        ∑ y ∈ Finset.range (n + 3), (θ y : ℂ) * E ((y : ℝ) * α)) *
        ∑ j ∈ Finset.range 3, E (-(((n + 2 * j - 2 : ℕ) : ℝ) * α))) =
      ((∑ j ∈ Finset.range 3, ∑ x ∈ {x ∈ Finset.range (n + 1) | 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x},
        θ x * θ (n + 2 * j - 2 - x) : ℝ) : ℂ) := by
  set S : Finset ℕ := {x ∈ Finset.range (n + 1) | 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x} with hSdef
  have hS : ∀ x ∈ S, 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x := by
    intro x hx
    rw [hSdef, Finset.mem_filter] at hx
    exact hx.2
  have hEc : ∀ c : ℝ, Continuous (fun β : ℝ => E (c * β)) :=
    fun c => E_cont.comp (continuous_const.mul continuous_id)
  have hexp : ∀ α : ℝ, ((∑ x ∈ S, (θ x : ℂ) * E ((x : ℝ) * α)) *
        ∑ y ∈ Finset.range (n + 3), (θ y : ℂ) * E ((y : ℝ) * α)) *
        ∑ j ∈ Finset.range 3, E (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)) =
      ∑ j ∈ Finset.range 3, ∑ x ∈ S, ∑ y ∈ Finset.range (n + 3),
        ((θ x : ℂ) * θ y) * E ((((x : ℤ) + y - ((n + 2 * j - 2 : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    have : E ((((x : ℤ) + y - ((n + 2 * j - 2 : ℕ) : ℤ) : ℤ) : ℝ) * α) =
        E ((x : ℝ) * α) * E ((y : ℝ) * α) * E (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)) := by
      rw [← E_add, ← E_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      Continuous.mul continuous_const (hEc _)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj3 := Finset.mem_range.mp hj
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro x _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun y _ => Continuous.mul continuous_const (hEc _)
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, hx2⟩ := hS x hx
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro y _
    apply Continuous.intervalIntegrable
    exact Continuous.mul continuous_const (hEc _)
  simp_rw [intervalIntegral.integral_const_mul, integral_E_int]
  rw [Finset.sum_congr rfl (g := fun y => if n + 2 * j - 2 - x = y then ((θ x : ℂ) * θ (n + 2 * j - 2 - x)) else 0)]
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  · intro y hy
    have hy' := Finset.mem_range.mp hy
    by_cases h : n + 2 * j - 2 - x = y
    · rw [if_pos h, if_pos (by omega), mul_one, h]
    · rw [if_neg h, if_neg (by omega), mul_zero]

end TaskEa6cAux

open TaskEa6cAux in
theorem Conjectures.Cuts.Taskea6c1fd6702eda88bb440fc8 : (∀ (x1 : ℕ),   (6 : ℕ) ≤ x1 →     have x3 : ℕ → ℝ := fun (x3 : ℕ) => if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ);     have x4 : ℝ → ℂ := fun (x4 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x4) * Complex.I);     have x5 : Finset ℕ := {x5 ∈ Finset.range (x1 + (1 : ℕ)) | (3 : ℕ) * x5 ≤ (2 : ℕ) * x1 ∧ (2 : ℕ) * x1 ≤ (6 : ℕ) * x5};     have x6 : ℝ → ℂ := fun (x6 : ℝ) => ((∑ x7 ∈ x5, ↑(x3 x7) * x4 (↑x7 * x6)) * ∑ x7 ∈ Finset.range (x1 + (3 : ℕ)), ↑(x3 x7) * x4 (↑x7 * x6)) * ∑ x7 ∈ Finset.range (3 : ℕ), x4 (-(↑(x1 + (2 : ℕ) * x7 - (2 : ℕ)) * x6));     (∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), x6 x7).re = ∑ x7 ∈ Finset.range (3 : ℕ), ∑ x8 ∈ x5, x3 x8 * x3 (x1 + (2 : ℕ) * x7 - (2 : ℕ) - x8)) := by
  intro n hn
  dsimp only
  have h := ortho n hn (fun k => if Nat.Prime k then Real.log ↑k else (0 : ℝ))
  beta_reduce at h
  unfold E at h
  rw [h, Complex.ofReal_re]
