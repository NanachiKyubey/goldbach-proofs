import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators

private theorem shifted_nonprime_weight_le (X shift : ℕ) :
    (∑ m ∈ Finset.Ico X (2 * X) with ¬Nat.Prime (m - shift),
      ArithmeticFunction.vonMangoldt (m - shift)) ≤
      Chebyshev.psi (2 * (X : ℝ)) - Chebyshev.theta (2 * (X : ℝ)) := by
  let nonprimes := (Finset.Ico X (2 * X)).filter (fun m => ¬Nat.Prime (m - shift))
  let positiveShift := nonprimes.filter (fun m => shift < m)
  change (∑ m ∈ nonprimes, ArithmeticFunction.vonMangoldt (m - shift)) ≤ _
  -- Truncated subtraction is injective after the zero arguments have been removed.
  have hshift : (∑ m ∈ nonprimes, ArithmeticFunction.vonMangoldt (m - shift)) =
      ∑ m ∈ positiveShift, ArithmeticFunction.vonMangoldt (m - shift) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hmiss
    have hle : m ≤ shift :=
      le_of_not_gt (fun hlt => hmiss (Finset.mem_filter.mpr ⟨hm, hlt⟩))
    simp [Nat.sub_eq_zero_of_le hle]
  have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by
    rw [show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rw [hshift, Chebyshev.psi_sub_theta_eq_sum_not_prime, hfloor]
  refine Finset.sum_le_sum_of_injOn (fun m : ℕ => m - shift) ?_ ?_ ?_ ?_
  · intro m hm n hn hmn
    change m - shift = n - shift at hmn
    have hmshift := (Finset.mem_filter.mp hm).2
    have hnshift := (Finset.mem_filter.mp hn).2
    omega
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm, hmshift⟩ := Finset.mem_filter.mp hm
    obtain ⟨hwindow, hnonprime⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by omega, (Nat.sub_le m shift).trans (Finset.mem_Ico.mp hwindow).2.le⟩, hnonprime⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem Conjectures.Cuts.Task6c72dac7717bdce35a07c598 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (1000000 : ℕ) < x4 → ∀ (x7 : ℕ), ∑ x8 ∈ Finset.Ico x4 ((2 : ℕ) * x4) with ¬Nat.Prime (x8 - x7), ArithmeticFunction.vonMangoldt (x8 - x7) * Real.log ((2 : ℝ) * ↑x4) ≤ x1 * ↑x4) := by
  intro ε hε
  have eventuallyLog := (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ))
    (2 : ℝ) (by norm_num)).def (c := ε / 4) (by positivity)
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp eventuallyLog
  refine ⟨⌈cutoff⌉₊, ?_⟩
  intro X hX hlarge shift
  let Y : ℝ := 2 * (X : ℝ)
  have hY : cutoff ≤ Y := calc
    _ ≤ (⌈cutoff⌉₊ : ℝ) := Nat.le_ceil cutoff
    _ ≤ (X : ℝ) := by exact_mod_cast hX
    _ ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hXpos : (1 : ℝ) ≤ X := by
    exact_mod_cast (show 1 ≤ X by omega)
  have hYpos : 1 ≤ Y := by dsimp [Y]; linarith
  have hlog_nonneg := Real.log_nonneg hYpos
  have hlog := hcutoff Y hY
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  change (∑ m ∈ Finset.Ico X (2 * X) with ¬Nat.Prime (m - shift),
    ArithmeticFunction.vonMangoldt (m - shift) * Real.log Y) ≤ ε * (X : ℝ)
  rw [← Finset.sum_mul]
  calc
    _ ≤ (Chebyshev.psi Y - Chebyshev.theta Y) * Real.log Y :=
      mul_le_mul_of_nonneg_right (shifted_nonprime_weight_le X shift) hlog_nonneg
    _ ≤ (2 * √Y * Real.log Y) * Real.log Y :=
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le hYpos) hlog_nonneg
    _ = 2 * √Y * (Real.log Y) ^ 2 := by ring
    _ ≤ 2 * √Y * ((ε / 4) * √Y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε * (X : ℝ) := by
      calc
        _ = (ε / 2) * (√Y * √Y) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]; dsimp [Y]; ring
