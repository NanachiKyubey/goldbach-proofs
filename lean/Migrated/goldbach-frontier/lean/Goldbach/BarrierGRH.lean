import GRHCharacterSum
import Goldbach.BarrierDefs

/-!
# B5 (`Goldbach.BarrierGRH`): the dilution barrier under GRH

`barrier_grh_of : BarrierStatement → BarrierGRHStatement`.

Assume `DirichletLZerosOnLine`.  Let `K` be the constant of
`GoldbachBridge.GRHTransfer.vonMangoldt_character_bound`, and take `C = 16 K + 39`.  For `N ≥ 17`
use the weight `w` of `BarrierStatement`: its support, its majorant `0 ≤ w ≤ 3 Λ₁`, the absence of
a Goldbach pair and the bound for `e(n k / N³)` are exactly the first two parts of
`BarrierGRHStatement`.  For `χ` mod `q ≤ N²` and `2 ≤ y ≤ N`,

`∑ wχ − [χ = 1] y = (∑ Λχ − [χ = 1] y) − ∑ (Λ − Λ₁) χ + D(w, χ, y)`,

summing over `1 ≤ n ≤ y`.  The three terms are bounded as follows.

* `∑ Λχ − [χ = 1] y`: the character-sum bound at `u = y` gives `K √y log²(2qy)`, and
  `2qy ≤ 2N³ ≤ N⁴`, so `log(2qy) ≤ 4 log N`: at most `16 K √y log² N`.
* `∑ (Λ − Λ₁) χ`: only prime powers contribute, with `Λ − Λ₁ ≥ 0` and
  `∑ (Λ − Λ₁) = ψ(y) − θ(y) ≤ 2 √y log y ≤ 2 √y log² N` (Mathlib `Chebyshev.psi_sub_theta_le`).
* `D(w, χ, y)`: the frozen bound `26 √(y+1) log N ≤ 37 √y log² N`, since `y + 1 ≤ (37/26)² y` for
  `y ≥ 2` and `log N ≥ 1` for `N ≥ 17`.

Contents:
* `barrierGRH_vonMangoldt_sub_primeLog_nonneg`: `0 ≤ Λ n − Λ₁ n`;
* `barrierGRH_sum_vonMangoldt_sub_primeLog`: `∑_{1 ≤ n ≤ y} (Λ n − Λ₁ n) = ψ(y) − θ(y)`;
* `barrierGRH_prime_power_part`: the prime-power term is at most `2 √y log y`;
* `barrierGRH_split`: the triangle inequality for the three-term decomposition;
* `barrierGRH_constants`: the arithmetic of the constants;
* `barrier_grh_of`: the theorem.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

/-- Pointwise `Λ₁ ≤ Λ`: they agree on primes, and `Λ₁ = 0 ≤ Λ` elsewhere. -/
theorem barrierGRH_vonMangoldt_sub_primeLog_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n - primeLog n := by
  by_cases hp : n.Prime
  · simp [primeLog, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [primeLog, hp, if_false, sub_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- `∑_{1 ≤ n ≤ y} (Λ n − Λ₁ n) = ψ(y) − θ(y)`. -/
theorem barrierGRH_sum_vonMangoldt_sub_primeLog (y : ℕ) :
    ∑ n ∈ Icc 1 y, (ArithmeticFunction.vonMangoldt n - primeLog n) =
      Chebyshev.psi (y : ℝ) - Chebyshev.theta (y : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hI : Icc 1 y = Ioc 0 y := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [primeLog, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeLog, hp]

/-- The prime-power term: `‖∑_{n ≤ y} (Λ n − Λ₁ n) χ(n)‖ ≤ ψ(y) − θ(y) ≤ 2 √y log y`. -/
theorem barrierGRH_prime_power_part (q : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) (hy : 1 ≤ y) :
    ‖∑ n ∈ Icc 1 y, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - ((primeLog n : ℝ) : ℂ)) *
        χ (n : ZMod q)‖ ≤ 2 * Real.sqrt y * Real.log y := by
  have hterm : ∀ n ∈ Icc 1 y,
      ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - ((primeLog n : ℝ) : ℂ)) *
          χ (n : ZMod q)‖ ≤ ArithmeticFunction.vonMangoldt n - primeLog n := by
    intro n _
    have h0 := barrierGRH_vonMangoldt_sub_primeLog_nonneg n
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc (ArithmeticFunction.vonMangoldt n - primeLog n) * ‖χ (n : ZMod q)‖
        ≤ (ArithmeticFunction.vonMangoldt n - primeLog n) * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) h0
      _ = ArithmeticFunction.vonMangoldt n - primeLog n := mul_one _
  calc ‖∑ n ∈ Icc 1 y, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - ((primeLog n : ℝ) : ℂ)) *
          χ (n : ZMod q)‖
      ≤ ∑ n ∈ Icc 1 y, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
          ((primeLog n : ℝ) : ℂ)) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 y, (ArithmeticFunction.vonMangoldt n - primeLog n) :=
        Finset.sum_le_sum hterm
    _ = Chebyshev.psi (y : ℝ) - Chebyshev.theta (y : ℝ) :=
        barrierGRH_sum_vonMangoldt_sub_primeLog y
    _ ≤ 2 * Real.sqrt y * Real.log y := Chebyshev.psi_sub_theta_le (by exact_mod_cast hy)

/-- The decomposition `∑ wχ − main = (∑ Λχ − main) − ∑ (Λ − Λ₁) χ + D(w, χ, y)` and the triangle
inequality. -/
theorem barrierGRH_split (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ) (y : ℕ) (main : ℂ) :
    ‖(∑ n ∈ Icc 1 y, ((w n : ℝ) : ℂ) * χ (n : ZMod q)) - main‖ ≤
      ‖(∑ n ∈ Icc 1 y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) - main‖ +
        ‖∑ n ∈ Icc 1 y, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - ((primeLog n : ℝ) : ℂ)) *
            χ (n : ZMod q)‖ +
        ‖barrierDev w (charTest q χ) y‖ := by
  have h : (∑ n ∈ Icc 1 y, ((w n : ℝ) : ℂ) * χ (n : ZMod q)) - main =
      ((∑ n ∈ Icc 1 y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) - main) -
        (∑ n ∈ Icc 1 y, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - ((primeLog n : ℝ) : ℂ)) *
            χ (n : ZMod q)) +
        barrierDev w (charTest q χ) y := by
    simp only [barrierDev, charTest, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add (norm_sub_le _ _) le_rfl

/-- The arithmetic of the constants: the three bounds `16 K`, `2` and `37` add up to `16 K + 39`. -/
theorem barrierGRH_constants {K : ℝ} (hK : 0 < K) {N q y : ℕ} (hN : 17 ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N ^ 2) (hy2 : 2 ≤ y) (hyN : y ≤ N) :
    K * Real.sqrt y * Real.log (2 * (q : ℝ) * y) ^ 2 + 2 * Real.sqrt y * Real.log y +
      26 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤
        (16 * K + 39) * Real.sqrt y * Real.log N ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN17 : (17 : ℝ) ≤ N := by exact_mod_cast hN
  have hy2R : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hyN' : (y : ℝ) ≤ N := by exact_mod_cast hyN
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqN' : (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqN
  have hy0 : (0 : ℝ) < y := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ Real.log N := by linarith
  -- `log (2 q y) ≤ 4 log N`, since `2 q y ≤ 2 N³ ≤ N⁴`
  have h2qy : 2 * (q : ℝ) * y ≤ (N : ℝ) ^ 4 := by
    have e1 : 2 * (q : ℝ) * y ≤ 2 * (N : ℝ) ^ 2 * N :=
      mul_le_mul (mul_le_mul_of_nonneg_left hqN' (by norm_num)) hyN' hy0.le (by positivity)
    have e2 : 2 * (N : ℝ) ^ 2 * N ≤ (N : ℝ) ^ 4 := by
      nlinarith [mul_nonneg (pow_nonneg hN0.le 3) (by linarith : (0 : ℝ) ≤ N - 2)]
    exact e1.trans e2
  have hlog4 : Real.log (2 * (q : ℝ) * y) ≤ 4 * Real.log N := by
    calc Real.log (2 * (q : ℝ) * y) ≤ Real.log ((N : ℝ) ^ 4) :=
          Real.log_le_log (mul_pos (mul_pos two_pos hq0) hy0) h2qy
      _ = 4 * Real.log N := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * y) := Real.log_nonneg (by nlinarith)
  have hlog2 : Real.log (2 * (q : ℝ) * y) ^ 2 ≤ (4 * Real.log N) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog4 2
  have hE1 : K * Real.sqrt y * Real.log (2 * (q : ℝ) * y) ^ 2 ≤
      16 * K * Real.sqrt y * Real.log N ^ 2 := by
    calc K * Real.sqrt y * Real.log (2 * (q : ℝ) * y) ^ 2
        ≤ K * Real.sqrt y * (4 * Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hK.le hs0)
      _ = 16 * K * Real.sqrt y * Real.log N ^ 2 := by ring
  -- the prime powers: `log y ≤ log N ≤ log² N`
  have hlogy : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN'
  have hE2 : 2 * Real.sqrt y * Real.log y ≤ 2 * Real.sqrt y * Real.log N ^ 2 := by
    have hLL : Real.log N ≤ Real.log N ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (hlogy.trans hLL) (by positivity)
  -- the barrier term: `26 √(y+1) ≤ 37 √y`
  have hsq1 : Real.sqrt ((y : ℝ) + 1) ≤ 37 / 26 * Real.sqrt y := by
    rw [Real.sqrt_le_left (by positivity)]
    have h : (37 / 26 * Real.sqrt y) ^ 2 = 1369 / 676 * y := by
      rw [mul_pow, Real.sq_sqrt hy0.le]
      norm_num
    rw [h]
    linarith
  have hE3 : 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤
      37 * Real.sqrt y * Real.log N ^ 2 := by
    have h1 : 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤
        26 * (37 / 26 * Real.sqrt y) * Real.log N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) hL0
    have h2 : 0 ≤ 37 * Real.sqrt y * Real.log N * (Real.log N - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) hL0) (by linarith)
    nlinarith
  nlinarith

/-- **B5.** The dilution barrier under GRH for Dirichlet `L`-functions: the mimic weight of
`BarrierStatement` also has the character sums of the primes to within `C √y log² N`. -/
theorem barrier_grh_of (hB : BarrierStatement) : BarrierGRHStatement := by
  intro H
  obtain ⟨K, hK, hχ⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_character_bound H
  refine ⟨16 * K + 39, by positivity, ?_⟩
  intro N hN
  obtain ⟨w, hw, hchar, hexp⟩ := hB N hN
  refine ⟨w, hw, hexp, ?_⟩
  intro q hq1 hqN χ y hy2 hyN
  have : NeZero q := ⟨by omega⟩
  have hK1 := hχ q χ (y : ℝ) (by exact_mod_cast hy2)
  rw [Nat.floor_natCast] at hK1
  simp only [Complex.ofReal_natCast] at hK1
  have hpp := barrierGRH_prime_power_part q χ y (by omega)
  have hdev : ‖barrierDev w (charTest q χ) y‖ ≤ 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N :=
    hchar q hq1 hqN χ y hyN
  -- the decidability instance of `if χ = 1` differs between the two statements (the frozen
  -- statement uses `Classical.propDecidable`, `GRHCharacterSum` brings another instance)
  have hmain : (if χ = 1 then (y : ℂ) else 0) =
      @ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) (y : ℂ) 0 := by
    by_cases h : χ = 1 <;> simp [h]
  rw [hmain] at hK1
  exact le_trans (barrierGRH_split q χ w y _)
    (le_trans (add_le_add (add_le_add hK1 hpp) hdev)
      (barrierGRH_constants hK hN hq1 hqN hy2 hyN))

end

end Goldbach
