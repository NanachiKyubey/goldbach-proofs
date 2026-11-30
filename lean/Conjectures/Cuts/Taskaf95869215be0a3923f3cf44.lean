import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem ResidueBlockIncrement : let D := fun (q a t : ℕ) =>
    (∑ j ∈ (Finset.range (t+1)).filter (fun j => j % q = a % q), ArithmeticFunction.vonMangoldt j) -
      (∑ j ∈ Finset.range (t+1), ArithmeticFunction.vonMangoldt j) / (q.totient:ℝ)
  ∀ q a y x : ℕ, 3 ≤ q → y ≤ x → x-y ≤ 1023 → x ≤ 10^12 →
    |D q a x - D q a y| ≤ (1023:ℝ)*Real.log (10^12:ℝ) := by
  intro D q a y x hq hy hw hx
  let L := Real.log (10^12:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10^12)
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hφ0 : 0 < (q.totient:ℝ) := by linarith
  have hstep (i : ℕ) (hi : i+1 ≤ 10^12) : |D q a (i+1) - D q a i| ≤ L := by
    let v := ArithmeticFunction.vonMangoldt (i+1)
    have hv : 0 ≤ v := ArithmeticFunction.vonMangoldt_nonneg
    have hvL : v ≤ L := by
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply Real.log_le_log (by positivity)
      exact_mod_cast hi
    have hz : 0 ≤ v / (q.totient:ℝ) := div_nonneg hv hφ0.le
    have hzv : v / (q.totient:ℝ) ≤ v := by
      apply (div_le_iff₀ hφ0).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ hv
    have heq : D q a (i+1) - D q a i =
        (if (i+1) % q = a % q then v else 0) - v / (q.totient:ℝ) := by
      dsimp [D,v]
      simp only [Finset.sum_filter, Finset.sum_range_succ _ (i+1), add_div]
      ring
    rw [heq, abs_le]
    split <;> constructor <;> linarith
  have hsum (k : ℕ) (hk : y+k ≤ x) : |D q a (y+k) - D q a y| ≤ (k:ℝ)*L := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := ih (by omega)
      have ht := hstep (y+k) (by omega)
      have ht' : |D q a (y+(k+1)) - D q a (y+k)| ≤ L := by
        simpa only [Nat.add_assoc] using ht
      calc |D q a (y+(k+1)) - D q a y|
            = |(D q a (y+(k+1)) - D q a (y+k)) + (D q a (y+k) - D q a y)| := by congr 1; ring
           _ ≤ |D q a (y+(k+1)) - D q a (y+k)| + |D q a (y+k) - D q a y| := abs_add_le _ _
           _ ≤ ((k+1:ℕ):ℝ)*L := by push_cast; linarith
  have h := hsum (x-y) (by omega)
  rw [show y+(x-y)=x by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hL)

theorem Conjectures.Cuts.Taskaf95869215be0a3923f3cf44 :
  (have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4 - (∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4) / ↑x1.totient; ∀ (x2 x3 x4 x5 : ℕ), (3 : ℕ) ≤ x2 → x4 ≤ x5 → x5 - x4 ≤ (1023 : ℕ) → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → |x1 x2 x3 x5 - x1 x2 x3 x4| ≤ (1023 : ℝ) * Real.log ((10 : ℝ) ^ (12 : ℕ))) := ResidueBlockIncrement
