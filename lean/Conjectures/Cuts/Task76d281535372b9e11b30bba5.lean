import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

private theorem reflectedPrimePowerBudget (N M : ℕ) (hN : 2 ≤ N) (hM : M ≤ N) :
    let gap : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n -
      (if Nat.Prime n then Real.log (n : ℝ) else 0)
    (∑ n ∈ Finset.Ico 1 M, (gap n + gap (M-n))) ≤
      2 * (Real.log 4 * Real.sqrt (N : ℝ) +
        2 * (N : ℝ)^(1/3 : ℝ) * Real.log (N : ℝ)) := by
  classical
  dsimp only
  let gap : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n -
    (if Nat.Prime n then Real.log (n : ℝ) else 0)
  change (∑ n ∈ Finset.Ico 1 M, (gap n + gap (M-n))) ≤ _
  have hgap (n : ℕ) : 0 ≤ gap n := by
    by_cases hp : Nat.Prime n
    · simp [gap, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa [gap, hp] using (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  have hreflect :
      (∑ n ∈ Finset.Ico 1 M, gap (M-n)) = ∑ n ∈ Finset.Ico 1 M, gap n := by
    have h := Finset.sum_Ico_reflect gap 1 (m := M) (n := M) (Nat.le_succ M)
    simpa only [show M + 1 - M = 1 by omega, show M + 1 - 1 = M by omega] using h
  have hsub : Finset.Ico 1 M ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr ⟨h1, h2.le.trans hM⟩
  have htotal : (∑ n ∈ Finset.Ico 1 M, gap n) ≤ ∑ n ∈ Finset.Icc 1 N, gap n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hgap n)
  have hpsi := (Conjectures.Goldbach.ExplicitPsiSubTheta (N : ℝ) (by exact_mod_cast hN)).2
  have hbound : (∑ n ∈ Finset.Icc 1 N, gap n) ≤
      Real.log 4 * Real.sqrt (N : ℝ) + 2 * (N : ℝ)^(1/3 : ℝ) * Real.log (N : ℝ) := by
    simpa only [gap, Finset.sum_sub_distrib, Nat.floor_natCast, Finset.sum_filter] using hpsi
  rw [Finset.sum_add_distrib, hreflect]
  linarith only [htotal, hbound]

private theorem primePowerTermBound (N M n : ℕ) (hN : 2 ≤ N) (hM : M ≤ N)
    (hn : n ∈ Finset.Ico 1 M) :
    let A : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k
    let t : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let w : ℕ → ℝ := fun k => Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2
    |A n * A (M-n) * w n * w (M-n) - t n * t (M-n) * w n * w (M-n)| ≤
      Real.log (N : ℝ) * ((A n - t n) + (A (M-n) - t (M-n))) := by
  intro A t w
  let m := M - n
  let L := Real.log (N : ℝ)
  have hbounds (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
      0 ≤ t k ∧ t k ≤ A k ∧ A k ≤ L := by
    have hupper : A k ≤ L :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkN))
    have hnonneg : 0 ≤ A k := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : k.Prime
    · have heq : t k = A k := by
        simp [t, A, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [heq]
      exact ⟨hnonneg, le_rfl, hupper⟩
    · have heq : t k = 0 := by simp [t, hp]
      rw [heq]
      exact ⟨le_rfl, hnonneg, hupper⟩
  obtain ⟨hn₁, hnM⟩ := Finset.mem_Ico.mp hn
  obtain ⟨hnt, hnA, hnL⟩ := hbounds n hn₁ (by omega)
  obtain ⟨hmt, hmA, hmL⟩ := hbounds m (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hw₀ (k : ℕ) : 0 ≤ w k := sq_nonneg _
  have hw₁ (k : ℕ) : w k ≤ 1 := Real.sin_sq_le_one _
  have hpos : 0 ≤ A n * A m - t n * t m :=
    sub_nonneg.mpr (mul_le_mul hnA hmA hmt (hnt.trans hnA))
  have hprod : A n * A m - t n * t m ≤ L * ((A n - t n) + (A m - t m)) := calc
    _ = (A n - t n) * A m + t n * (A m - t m) := by ring
    _ ≤ (A n - t n) * L + L * (A m - t m) := by
      have hleft := mul_le_mul_of_nonneg_left hmL (sub_nonneg.mpr hnA)
      have hright := mul_le_mul_of_nonneg_right (hnA.trans hnL) (sub_nonneg.mpr hmA)
      linarith only [hleft, hright]
    _ = _ := by ring
  rw [← sub_mul, ← sub_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hpos (hw₀ n)) (hw₀ m))]
  exact (mul_le_of_le_one_right (mul_nonneg hpos (hw₀ n)) (hw₁ m)).trans
    ((mul_le_of_le_one_right hpos (hw₁ n)).trans hprod)

theorem Conjectures.Cuts.Task76d281535372b9e11b30bba5 : (∀ (x1 x2 : ℕ),   (2 : ℕ) ≤ x1 →     x2 ≤ x1 →       have x5 : ℕ → ℝ := fun (x5 : ℕ) => if Nat.Prime x5 then Real.log ↑x5 else (0 : ℝ);       have x6 : ℕ → ℝ := fun (x6 : ℕ) => Real.sin (Real.pi * ↑x6 / ↑x1) ^ (2 : ℕ);       have x7 : (ℕ → ℝ) → ℕ → ℝ := fun (x7 : ℕ → ℝ) (x8 : ℕ) => ∑ x9 ∈ Finset.Ico (1 : ℕ) x8, x7 x9 * x7 (x8 - x9) * x6 x9 * x6 (x8 - x9);       |x7 (fun (x8 : ℕ) => ArithmeticFunction.vonMangoldt x8) x2 - x7 x5 x2| ≤ (2 : ℝ) * Real.log ↑x1 * (Real.log (4 : ℝ) * √↑x1 + (2 : ℝ) * ↑x1 ^ (1 / 3 : ℝ) * Real.log ↑x1)) := by
  intro N M hN hM
  let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let θ : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
  let term (a : ℕ → ℝ) (n : ℕ) := a n * a (M-n) * w n * w (M-n)
  let gap (n : ℕ) := Λ n - θ n
  let bound := Real.log 4 * Real.sqrt (N : ℝ) + 2 * (N : ℝ)^(1/3 : ℝ) * Real.log (N : ℝ)
  let S := Finset.Ico 1 M
  change |(∑ n ∈ S, term Λ n) - (∑ n ∈ S, term θ n)| ≤ 2 * Real.log (N:ℝ) * bound
  rw [← Finset.sum_sub_distrib]
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    _ ≤ ∑ n ∈ S, |term Λ n - term θ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, Real.log (N:ℝ) * (gap n + gap (M-n)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact primePowerTermBound N M n hN hM hn
    _ = Real.log (N:ℝ) * ∑ n ∈ S, (gap n + gap (M-n)) := (Finset.mul_sum ..).symm
    _ ≤ Real.log (N:ℝ) * (2 * bound) :=
      mul_le_mul_of_nonneg_left (reflectedPrimePowerBudget N M hN hM) hlog
    _ = 2 * Real.log (N:ℝ) * bound := by ring
