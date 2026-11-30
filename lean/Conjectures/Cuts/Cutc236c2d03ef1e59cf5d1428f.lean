import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

-- child 1 zh: 复用已验收的大模数无条件界，模数至少为横坐标平方根的三分之二。
-- child 1 en: Reuse the verified unconditional upper bound for moduli at least two thirds of the square root of the argument.
-- child 2 zh: 无条件检查起点 100，仅需模数 3 至 6 的既约剩余类。
-- child 2 en: Check the endpoint 100 unconditionally for the reduced classes modulo 3, 4, 5, and 6.
-- child 3 zh: 给定 GRH，仅在剩余范围内且位于指定既约类的素数幂处检查原单侧上界。
-- child 3 en: Under GRH, check the original upper bound only at prime powers in the chosen reduced class in the remaining range.

theorem Conjectures.Cuts.Cutc236c2d03ef1e59cf5d1428f
    (largeModulus : ∀ (x : ℝ) (q a : ℕ), 100 ≤ x → 3 ≤ q →
      (2 / 3 : ℝ) * √x ≤ (q : ℝ) →
      (∑ t ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun t => Nat.ModEq q t a),
        ArithmeticFunction.vonMangoldt t) - x / (q.totient : ℝ) ≤
        √x * (Real.log x ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (atStart : ∀ q a : ℕ, 3 ≤ q → a.Coprime q → 9 * q ^ 2 < 404 →
      (∑ t ∈ (Finset.Icc 1 100).filter (fun t => Nat.ModEq q t a),
        ArithmeticFunction.vonMangoldt t) - 100 / (q.totient : ℝ) ≤
        √(100 : ℝ) * (Real.log 100 ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log 100 / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log 100 + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (atJump :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (m q a : ℕ), 100 < m → m < 10 ^ 8 → 3 ≤ q → a.Coprime q →
        q ^ 2 ≤ m → 9 * q ^ 2 < 4 * (m + 1) → Nat.ModEq q m a → IsPrimePow m →
        (∑ t ∈ (Finset.Icc 1 m).filter (fun t => Nat.ModEq q t a),
          ArithmeticFunction.vonMangoldt t) - (m : ℝ) / (q.totient : ℝ) ≤
          √(m : ℝ) * (Real.log (m : ℝ) ^ 2 / (8 * Real.pi) +
            Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 x3 x4 : ℕ), (100 : ℕ) ≤ x2 → x2 < (10 : ℕ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → x4.Coprime x3 → x3 ^ (2 : ℕ) ≤ x2 → (9 : ℕ) * x3 ^ (2 : ℕ) < (4 : ℕ) * (x2 + (1 : ℕ)) → ∑ x11 ∈ Finset.Icc (1 : ℕ) x2 with x11 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x11 - ↑x2 / ↑x3.totient ≤ √↑x2 * (Real.log ↑x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log ↑x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log ↑x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  classical
  intro grh n q a hnLo hnHi hq ha _ _
  let S (t : ℕ) := (Finset.Icc 1 t).filter (fun j => Nat.ModEq q j a)
  let leftHandSide (t : ℕ) :=
    (∑ j ∈ S t, ArithmeticFunction.vonMangoldt j) - (t : ℝ) / (q.totient : ℝ)
  let rightHandSide (t : ℕ) := √(t : ℝ) * (Real.log (t : ℝ) ^ 2 / (8 * Real.pi) +
    Real.log (q : ℝ) * Real.log (t : ℝ) / (2 * Real.pi) +
    (3 / 4 : ℝ) * Real.log (t : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ))
  change leftHandSide n ≤ rightHandSide n
  let jumps := (Finset.Ioc 100 n).filter (fun j => Nat.ModEq q j a ∧ IsPrimePow j)
  let stops := insert 100 jumps
  have hStartMem : 100 ∈ stops := Finset.mem_insert_self 100 jumps
  have hne : stops.Nonempty := ⟨100, hStartMem⟩
  let m := stops.max' hne
  have hmMem : m ∈ stops := Finset.max'_mem stops hne
  have hmLo : 100 ≤ m := Finset.le_max' stops 100 hStartMem
  have hmCases : m = 100 ∨ m ∈ jumps := Finset.mem_insert.mp hmMem
  have hmN : m ≤ n := by
    rcases hmCases with hEq | hmem
    · simpa only [hEq] using hnLo
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2
  have hAtM : leftHandSide m ≤ rightHandSide m := by
    by_cases hRange : q ^ 2 ≤ m ∧ 9 * q ^ 2 < 4 * (m + 1)
    · rcases hmCases with hEq | hmem
      · have hqCap : 9 * q ^ 2 < 404 := by simpa [hEq] using hRange.2
        simpa [leftHandSide, rightHandSide, S, hEq] using atStart q a hq ha hqCap
      · obtain ⟨hIoc, hMod, hPrimePower⟩ := Finset.mem_filter.mp hmem
        exact atJump grh m q a (Finset.mem_Ioc.mp hIoc).1 (hmN.trans_lt hnHi) hq ha
          hRange.1 hRange.2 hMod hPrimePower
    · have hModulus : (2 / 3 : ℝ) * √(m : ℝ) ≤ (q : ℝ) := by
        apply le_of_not_gt
        intro hlt
        have hScaled : 3 * (q : ℝ) < 2 * √(m : ℝ) := by linarith
        have hSquared : (3 * (q : ℝ)) ^ 2 < (2 * √(m : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hScaled (by positivity) (by decide)
        have hmNonneg : 0 ≤ (m : ℝ) := by positivity
        have hqSquare : (q : ℝ) ^ 2 ≤ (m : ℝ) := by
          nlinarith [Real.sq_sqrt hmNonneg]
        have hCap : (9 : ℝ) * (q : ℝ) ^ 2 < 4 * ((m : ℝ) + 1) := by
          nlinarith [Real.sq_sqrt hmNonneg]
        exact hRange ⟨by exact_mod_cast hqSquare, by exact_mod_cast hCap⟩
      simpa [leftHandSide, rightHandSide, S] using
        largeModulus (m : ℝ) q a (by exact_mod_cast hmLo) hq hModulus
  have hPrefix : (∑ t ∈ S m, ArithmeticFunction.vonMangoldt t) =
      ∑ t ∈ S n, ArithmeticFunction.vonMangoldt t := by
    apply Finset.sum_subset
    · intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2.trans hmN⟩, ht.2⟩
    · intro t ht hNot
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht hNot
      have hmT : m < t := by
        by_contra h
        exact hNot ⟨⟨ht.1.1, le_of_not_gt h⟩, ht.2⟩
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      intro hPrimePower
      have htJump : t ∈ jumps :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmLo.trans_lt hmT, ht.1.2⟩, ht.2, hPrimePower⟩
      have htMem : t ∈ stops := Finset.mem_insert_of_mem htJump
      exact (not_le_of_gt hmT) (Finset.le_max' stops t htMem)
  have hmNReal : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmN
  have hmOne : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hLog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) hmNReal
  have hmLog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmOne
  have hqLog : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hπ : 0 < Real.pi := Real.pi_pos
  calc
    leftHandSide n ≤ leftHandSide m := by
      unfold leftHandSide
      rw [hPrefix]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hmNReal (by positivity)) _
    _ ≤ rightHandSide m := hAtM
    _ ≤ rightHandSide n := by
      unfold rightHandSide
      gcongr
