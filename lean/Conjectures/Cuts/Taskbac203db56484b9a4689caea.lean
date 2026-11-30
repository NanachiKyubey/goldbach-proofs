import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace GoldbachExplicitPsiStart100

private def primePowerBase (n : ℕ) : ℕ :=
  if IsPrimePow n then n.minFac else 1

private lemma primePowerBase_pos (n : ℕ) : 0 < primePowerBase n := by
  unfold primePowerBase
  split
  · exact Nat.minFac_pos n
  · exact Nat.zero_lt_one

private lemma vonMangoldt_eq_log_base (n : ℕ) :
    ArithmeticFunction.vonMangoldt n = Real.log (primePowerBase n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  simp only [primePowerBase]
  split_ifs <;> simp

private def progression (q a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 100).filter (fun n => n ≡ a [MOD q])

private def baseProduct (q a : ℕ) : ℕ :=
  ∏ n ∈ progression q a, primePowerBase n

private def certificateBase (n : ℕ) : ℕ :=
  if n.Prime then n
  else if n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 then 2
  else if n = 9 ∨ n = 27 ∨ n = 81 then 3
  else if n = 25 then 5
  else if n = 49 then 7 else 1

private lemma isPrimePow_iff_small_power (n : ℕ) (hn : n ≤ 100) :
    IsPrimePow n ↔ ∃ k : Fin 7, 0 < k.val ∧ n = n.minFac ^ k.val ∧ n.minFac.Prime := by
  constructor
  · intro h
    obtain ⟨k, hkle, hk0, hkn⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp h
    have hlog : Nat.log 2 n < 7 := Nat.log_lt_of_lt_pow' (by norm_num)
      (by norm_num; omega)
    have hprime : n.minFac.Prime := Nat.minFac_prime (by have := h.two_le; omega)
    exact ⟨⟨k, hkle.trans_lt hlog⟩, hk0, hkn, hprime⟩
  · rintro ⟨k, hk0, hkn, hprime⟩
    exact (isPrimePow_nat_iff n).mpr ⟨n.minFac, k.val, hprime, hk0, hkn.symm⟩

set_option maxHeartbeats 3000000 in
private lemma certificateBase_eq (n : ℕ) (hn : n ≤ 100) :
    certificateBase n = primePowerBase n := by
  calc
    _ = (if ∃ k : Fin 7, 0 < k.val ∧ n = n.minFac ^ k.val ∧ n.minFac.Prime then
      n.minFac else 1) := by
      interval_cases n <;> norm_num [certificateBase, Fin.exists_fin_succ]
    _ = _ := by
      simp only [primePowerBase, isPrimePow_iff_small_power n hn]

private def runningProduct (q a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => runningProduct q a n * (if n ≡ a [MOD q] then certificateBase n else 1)

private lemma runningProduct_eq_range (q a n : ℕ) :
    runningProduct q a n =
      ∏ j ∈ Finset.range n, if j ≡ a [MOD q] then certificateBase j else 1 := by
  induction n with
  | zero => simp [runningProduct]
  | succ n ih => rw [runningProduct, Finset.prod_range_succ, ih]

private lemma baseProduct_eq_running (q a : ℕ) :
    baseProduct q a = runningProduct q a 101 := by
  unfold baseProduct progression
  rw [Finset.prod_filter, runningProduct_eq_range]
  calc
    _ = ∏ n ∈ Finset.Icc 1 100, if n ≡ a [MOD q] then certificateBase n else 1 := by
      apply Finset.prod_congr rfl
      intro n hn
      rw [certificateBase_eq n (Finset.mem_Icc.mp hn).2]
    _ = _ := by
      apply Finset.prod_subset
      · intro n hn
        have hn100 := (Finset.mem_Icc.mp hn).2
        exact Finset.mem_range.mpr (by omega)
      · intro n hn hn'
        have hn100 := Finset.mem_range.mp hn
        have hn0 : n = 0 := by
          simp only [Finset.mem_Icc] at hn'
          omega
        subst n
        have hbase : certificateBase 0 = 1 := by decide
        simp only [hbase, ite_self]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma baseProduct_certificate (q a : ℕ)
    (hq : 3 ≤ q) (hq6 : q ≤ 6) (ha : a < q) :
    baseProduct q a * 3 ^ (100 / q.totient) ≤ 8 ^ (100 / q.totient) := by
  rw [baseProduct_eq_running]
  interval_cases q <;> interval_cases a <;> decide

private lemma totient_division (q : ℕ) (hq : 3 ≤ q) (hq6 : q ≤ 6) :
    ((100 / q.totient : ℕ) : ℝ) = (100 : ℝ) / q.totient := by
  have hphi : q.totient = 2 ∨ q.totient = 4 := by interval_cases q <;> decide
  rcases hphi with h | h <;> norm_num [h]

/-- At the first grid point, the progression sum is bounded by the main term.
The certificate is a finite product comparison in natural numbers. -/
theorem sum_le_main (q a : ℕ) (hq : 3 ≤ q) (hsmall : 9 * q ^ 2 < 404) :
    (∑ n ∈ Finset.Icc 1 100 with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n) ≤
      (100 : ℝ) / q.totient := by
  have hq6 : q ≤ 6 := by
    by_contra! h
    have hp : (7 : ℕ) ^ 2 ≤ q ^ 2 := pow_le_pow_left' (by omega : 7 ≤ q) 2
    omega
  let r := Nat.mod a q
  have hr : r < q := Nat.mod_lt _ (by omega)
  have hra : r ≡ a [MOD q] := Nat.mod_modEq _ _
  have hagreement : progression q a = progression q r := by
    apply Finset.filter_congr
    intro n _
    exact ⟨fun h => h.trans hra.symm, fun h => h.trans hra⟩
  change (∑ n ∈ progression q a, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [hagreement]
  have hpos : 0 < baseProduct q r := Finset.prod_pos (fun n _ => primePowerBase_pos n)
  have hrewrite :
      (∑ n ∈ progression q r, ArithmeticFunction.vonMangoldt n) =
        Real.log (baseProduct q r : ℝ) := by
    change _ = Real.log ((↑(∏ n ∈ progression q r, primePowerBase n) : ℝ))
    rw [Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl (fun n _ => vonMangoldt_eq_log_base n)
    · intro n _
      exact_mod_cast (primePowerBase_pos n).ne'
  rw [hrewrite, ← totient_division q hq hq6]
  let k : ℕ := 100 / q.totient
  change Real.log (baseProduct q r : ℝ) ≤ (k : ℝ)
  have hcert := baseProduct_certificate q r hq hq6 hr
  change baseProduct q r * 3 ^ k ≤ 8 ^ k at hcert
  have hcast : (baseProduct q r : ℝ) * (3 : ℝ) ^ k ≤ (8 : ℝ) ^ k := by
    exact_mod_cast hcert
  have hp : (baseProduct q r : ℝ) ≤ (8 / 3 : ℝ) ^ k := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).2 hcast
  have hratio : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.exp_one_gt_d9]
  have he : (8 / 3 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) hratio k
      _ = _ := by rw [← Real.exp_nat_mul 1 k, mul_one]
  simpa only [Real.log_exp] using
    Real.log_le_log (by exact_mod_cast hpos) (hp.trans he)

/-- The one-sided explicit bound at the first integer point. -/
theorem upper_bound (q a : ℕ) (hq : 3 ≤ q) (hsmall : 9 * q ^ 2 < 404) :
    (∑ n ∈ Finset.Icc 1 ⌊(100 : ℝ)⌋₊ with n ≡ a [MOD q],
      ArithmeticFunction.vonMangoldt n) - (100 : ℝ) / (q.totient : ℝ) ≤
    Real.sqrt (100 : ℝ) * (Real.log (100 : ℝ) ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log (100 : ℝ) / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log (100 : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
  rw [show ⌊(100 : ℝ)⌋₊ = 100 by norm_num]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  exact (sub_nonpos.mpr (sum_le_main q a hq hsmall)).trans (by positivity)

end GoldbachExplicitPsiStart100

theorem Conjectures.Cuts.Taskbac203db56484b9a4689caea : (∀ (x1 x2 : ℕ), (3 : ℕ) ≤ x1 → x2.Coprime x1 → (9 : ℕ) * x1 ^ (2 : ℕ) < (404 : ℕ) → ∑ x6 ∈ Finset.Icc (1 : ℕ) (100 : ℕ) with x6 ≡ x2 [MOD x1], ArithmeticFunction.vonMangoldt x6 - (100 : ℝ) / ↑x1.totient ≤ √(100 : ℝ) * (Real.log (100 : ℝ) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x1 * Real.log (100 : ℝ) / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log (100 : ℝ) + (1 / 2 : ℝ) * Real.log ↑x1)) := by
  intro q a hq _ hsmall
  have hFloor : ⌊(100 : ℝ)⌋₊ = 100 := by norm_num
  simpa only [hFloor] using GoldbachExplicitPsiStart100.upper_bound q a hq hsmall
