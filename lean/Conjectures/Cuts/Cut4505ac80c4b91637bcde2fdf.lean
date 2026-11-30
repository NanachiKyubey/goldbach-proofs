import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.DirichletContinuation

-- child 1 zh: 较大模数的无条件上界：当 q 至少为 √x 的三分之二时，同余类项数和主项相减即可得到原单侧常数。
-- child 1 en: The unconditional upper bound for q at least two thirds of sqrt x, retaining the original constants and main term.
-- child 2 zh: 较小模数的整数检查点：给定 GRH，只需 100 ≤ m < 10^8、q² ≤ m 且 9q² < 4(m+1) 的整数 m。可将区间内的实数 x 向下取整。
-- child 2 en: The remaining integer checkpoints under GRH, with 100 ≤ m < 10^8, q² ≤ m and 9q² < 4(m+1). The real assertion follows by flooring x.
theorem Conjectures.Cuts.Cut4505ac80c4b91637bcde2fdf
    (largeModulus : ∀ (x : ℝ) (q a : ℕ), 100 ≤ x → 3 ≤ q →
      (2 / 3 : ℝ) * √x ≤ (q : ℝ) →
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a),
        ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ) ≤
        √x * (Real.log x ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (integerCheckpoints :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (m q a : ℕ), 100 ≤ m → m < 10 ^ 8 → 3 ≤ q → a.Coprime q →
        q ^ 2 ≤ m → 9 * q ^ 2 < 4 * (m + 1) →
        (∑ n ∈ (Finset.Icc 1 m).filter (fun n => Nat.ModEq q n a),
          ArithmeticFunction.vonMangoldt n) - (m : ℝ) / (q.totient : ℝ) ≤
          √(m : ℝ) * (Real.log (m : ℝ) ^ 2 / (8 * Real.pi) +
            Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → x2 < (10 : ℝ) ^ (8 : ℕ) → ∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x10 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x10 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro grh x q a hx hq ha hqx hupper
  by_cases hLarge : (2 / 3 : ℝ) * √x ≤ (q : ℝ)
  · exact largeModulus x q a hx hq hLarge
  have hnonneg : 0 ≤ x := by linarith
  have hmLo : 100 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hmHi : ⌊x⌋₊ < (10 : ℕ) ^ 8 := by
    apply (Nat.floor_lt hnonneg).mpr
    exact_mod_cast hupper
  have hqM : q ^ 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hqx.le)
  have hScaled : 3 * (q : ℝ) < 2 * √x := by
    have := lt_of_not_ge hLarge
    linarith
  have hSquared : (3 * (q : ℝ)) ^ 2 < (2 * √x) ^ 2 :=
    pow_lt_pow_left₀ hScaled (by positivity) (by decide)
  have hNext : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hSmall : 9 * q ^ 2 < 4 * (⌊x⌋₊ + 1) := by
    exact_mod_cast (show (9 : ℝ) * (q : ℝ) ^ 2 < 4 * ((⌊x⌋₊ : ℝ) + 1) by
      nlinarith [Real.sq_sqrt hnonneg])
  let leftHandSide (t : ℝ) :=
    (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq q n a),
      ArithmeticFunction.vonMangoldt n) - t / (q.totient : ℝ)
  let rightHandSide (t : ℝ) := √t * (Real.log t ^ 2 / (8 * Real.pi) +
    Real.log (q : ℝ) * Real.log t / (2 * Real.pi) +
    (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (q : ℝ))
  change leftHandSide x ≤ rightHandSide x
  have hFloorLe : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hnonneg
  have hFloorOne : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)
  have hLeft : leftHandSide x ≤ leftHandSide (⌊x⌋₊ : ℝ) := by
    unfold leftHandSide
    simp only [Nat.floor_natCast]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hFloorLe (by positivity)) _
  have hRight : rightHandSide (⌊x⌋₊ : ℝ) ≤ rightHandSide x := by
    have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by linarith) hFloorLe
    have hfloorLog : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg hFloorOne
    have hqLog : 0 ≤ Real.log (q : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hπ : 0 < Real.pi := Real.pi_pos
    unfold rightHandSide
    gcongr
  have hCheckpoint : leftHandSide (⌊x⌋₊ : ℝ) ≤ rightHandSide (⌊x⌋₊ : ℝ) := by
    simpa [leftHandSide, rightHandSide] using
      integerCheckpoints grh ⌊x⌋₊ q a hmLo hmHi hq ha hqM hSmall
  exact hLeft.trans (hCheckpoint.trans hRight)
