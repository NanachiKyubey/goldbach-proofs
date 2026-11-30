import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b
import Conjectures.Cuts.Task15427979739773da697a0459

theorem Conjectures.Cuts.Taskf79442d8527c9633a939f1af :
have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → (1 : ℝ) < x4 → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x7 * ↑x8 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
  classical
  intro S P hP ε hε hε1
  obtain ⟨C, hC, hbound⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b
    P (by omega) (ε - 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  let k : ℝ := A.card
  have hk : 0 ≤ k := by positivity
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hcard : k ≤ (M : ℝ) := by
    have h := Finset.card_le_card hA
    simpa [k] using (show (A.card : ℝ) ≤ ((Finset.Icc 1 M).card : ℝ) by exact_mod_cast h)
  have hc : Continuous (S P A) := by
    dsimp [S]
    fun_prop
  have hn (t : ℝ) : ‖S P A t‖ ≤ k := by
    dsimp [S, k]
    exact (norm_sum_le _ _).trans (by simp [Complex.norm_exp])
  have hfour : (∫ t : ℝ in (0 : ℝ)..1, ‖S P A t‖^4) ≤
      C * (M : ℝ)^(ε - 1) * k^2 := by
    have hm := Conjectures.Cuts.Task15427979739773da697a0459
      (fun j => P.eval (j : ℤ)) A 2
    calc
      _ = _ := by simpa [S] using hm
      _ ≤ _ := hbound M hM A hA
  have hp (t : ℝ) :
      max 0 (‖S P A t‖^6 - k^2 * ‖S P A t‖^2) ≤ k^2 * ‖S P A t‖^4 := by
    apply max_le (by positivity)
    calc
      _ ≤ ‖S P A t‖^6 := sub_le_self _ (by positivity)
      _ = ‖S P A t‖^2 * ‖S P A t‖^4 := by ring
      _ ≤ k^2 * ‖S P A t‖^4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn t) 2) (by positivity)
  have hr : (M : ℝ)^(ε - 1) * (M : ℝ) = (M : ℝ)^ε := by
    calc
      _ = (M : ℝ)^(ε - 1) * (M : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ)^((ε - 1) + 1) := (Real.rpow_add hMpos _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ ∫ t : ℝ in (0 : ℝ)..1, k^2 * ‖S P A t‖^4 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (continuous_const.max (hc.norm.pow 6 |>.sub (continuous_const.mul (hc.norm.pow 2)))).intervalIntegrable _ _
      · exact (continuous_const.mul (hc.norm.pow 4)).intervalIntegrable _ _
      · intro t ht
        exact hp t
    _ = k^2 * (∫ t : ℝ in (0 : ℝ)..1, ‖S P A t‖^4) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ k^2 * (C * (M : ℝ)^(ε - 1) * k^2) :=
      mul_le_mul_of_nonneg_left hfour (sq_nonneg k)
    _ = (C * (M : ℝ)^(ε - 1)) * k * k^3 := by ring
    _ ≤ (C * (M : ℝ)^(ε - 1)) * (M : ℝ) * k^3 := by
      gcongr

    _ = C * (M : ℝ)^ε * k^3 := by
      rw [mul_assoc C, hr]
