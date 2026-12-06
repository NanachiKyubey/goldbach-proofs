import Goldbach.Defs3
import Goldbach.ExceptionalAuxReal
import Goldbach.ExceptionalAuxArith

/-!
# Goldbach.Exceptional: the exceptional-set theorems, from the interface statements

Mathlib only (plus the definition files `Goldbach.Defs`, `Goldbach.Defs2`, `Goldbach.Defs3`); every
interface statement is an explicit hypothesis.

Parameters: `N = 2X` for sums; for differences `N = Y` (exponents `3/4`, `2/3`) or `N = 4X`
on the window `[X, 2X]` followed by a dyadic decomposition (exponent `1/2`);
`t = N^(1/12)` (`Exc.tpar`); `Q0 = ⌊t^4/2⌋ ≈ N^(1/3)/2` (`Exc.Q0par`); `Wm = 8t ≥ 8 Q0^(1/4)`;
everything is proved for `N ≥ 16^12` and smaller `N` are absorbed into the constant.

Two regimes for the sup bound `sup_α ‖S(α) − S*(α)‖` (both through the parameter-free
`Exc.sup_bound_of_pieces`, Dirichlet approximation of order `Q`):

* `Exc.sup_bound`: `Q = ⌈t^8⌉ ≈ N^(2/3)`, from `MajorArcBound` and `ModelMajorArcBound`:
  `sup ≤ C t^10 log² N = C N^(5/6) log² N`.  Gives the exponents `3/4` (with the crude bound
  `G(Q0) ≤ 8 Q0^(1/4)`) and `2/3` (with `SelbergGLog`).
* `Exc.sup_bound_half`: `Q = ⌈t^6⌉ ≈ N^(1/2)`, from the square-root major-arc bound and the
  sharp model bound (written out inline): `sup ≤ C t^9 log^A N = C N^(3/4) log^A N`.
  Gives the exponent `1/2`.

The Parseval-plus-counting step (`Exc.add_card_mul_le`, `Exc.sub_card_mul_le`) is
independent of the regime and of the model.

Main results:

* exponent `3/4`: `sum_exceptional_of`, `diff_exceptional_of`, `signed_exceptional_of`,
  `signed_exceptional_of_diff`;
* exponent `2/3`: `sum_exceptional_of_log`, `diff_exceptional_of_log`,
  `signed_exceptional_of_log`, `signed_exceptional_of_diff_log`;
* the circle-method packages of `Goldbach.Defs3`: `sumPackage_of`, `diffPackage_of`;
* exponent `1/2`, from the packages: `sum_exceptional_half_of_package`,
  `diff_exceptional_half_of_package` (the window `diffFailuresAt X`),
  `diff_exceptional_half_of_package_range` (`diffFailures X Y`, by dyadic decomposition),
  `signed_exceptional_half_of_package`;
* exponent `1/2`, from the interface statements (through the packages):
  `sum_exceptional_half_of`, `diffAt_exceptional_half_of`, `diff_exceptional_half_range_of`,
  `diff_exceptional_half_of`, `signed_exceptional_half_of`, `signed_exceptional_half_of_diff`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Exc

/-! ### Parameter facts that involve the interface -/

theorem weights_le (hW : ModelWeightBound) {N : ℕ} (hN : 16 ^ 12 ≤ N) (d : ℕ) :
    |modelWeight (Q0par N) d| ≤ 8 * tpar N := by
  obtain ⟨_, _, _, _, hQ2, _, _, hQq⟩ := par_facts hN
  exact (hW (Q0par N) d (by omega)).trans (by linarith)

/-- `(Q0 · Wm)² ≤ 16 t^10` for `Wm = 8 t`. -/
theorem model_term_le {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    ((Q0par N : ℝ) * (8 * tpar N)) ^ 2 ≤ 16 * tpar N ^ 10 := by
  obtain ⟨ht, _, _, _, _, hQle, _, _⟩ := par_facts hN
  have ht0 : 0 < tpar N := by linarith
  have h : (Q0par N : ℝ) * (8 * tpar N) ≤ 4 * tpar N ^ 5 := by
    calc (Q0par N : ℝ) * (8 * tpar N) ≤ (tpar N ^ 4 / 2) * (8 * tpar N) :=
          mul_le_mul_of_nonneg_right hQle (by positivity)
      _ = 4 * tpar N ^ 5 := by ring
  calc ((Q0par N : ℝ) * (8 * tpar N)) ^ 2 ≤ (4 * tpar N ^ 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = 16 * tpar N ^ 10 := by ring

/-- `∑ Λ² + ∑ Λ*² ≤ (log 4 + 4) N log N + N G(Q0) + 32 t^10`. -/
theorem l2_bound (hW : ModelWeightBound) (hL2 : ModelL2Bound) {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖model (Q0par N) m‖ ^ 2 ≤
      (Real.log 4 + 4) * tpar N ^ 12 * Real.log N + tpar N ^ 12 * selbergG (Q0par N) +
        32 * tpar N ^ 10 := by
  obtain ⟨_, hNt, _, _, hQ2, _, _, _⟩ := par_facts hN
  have h1 := sum_vM_sq_le N
  have h2 := hL2 (Q0par N) N (8 * tpar N) (by omega) (weights_le hW hN)
  have h3 := model_term_le hN
  rw [← hNt]
  linarith

/-- The margin `2 (Q0 Wm)² + 4 √N log² N ≤ N/4` of the counting step. -/
theorem margin {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    2 * ((Q0par N : ℝ) * (8 * tpar N)) ^ 2 +
        4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 4 := by
  obtain ⟨ht, hNt, hL1, hLt, _, hQle, _, _⟩ := par_facts hN
  have hs : Real.sqrt (N : ℝ) ≤ tpar N ^ 6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, le_of_eq ?_⟩
    rw [hNt]
    ring
  have h := dev_margin ht (by linarith) hLt hs (Nat.cast_nonneg _) hQle
  linarith

/-! ### The sup bound, regime `Q ≈ N^(2/3)` -/

/-- `sup_α ‖S(α) − S*(α)‖ ≤ C₁ t^10 log² N` for `N ≥ 16^12`. -/
theorem sup_bound (hMM : ModelMajorArcBound) (hW : ModelWeightBound) (hφ : TotientLowerBound)
    (hMA : MajorArcBound) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤
        C₁ * tpar N ^ 10 * (Real.log N) ^ 2 := by
  obtain ⟨C, hC, hMM⟩ := hMM
  obtain ⟨K, hK, hMA⟩ := hMA
  refine ⟨12 * K + 56 * C + 16, by positivity, fun N hN α => ?_⟩
  obtain ⟨ht, hNt, hL1, hLt, hQ2, hQle, hQlt, hQq⟩ := par_facts hN
  have ht0 : 0 < tpar N := by linarith
  have ht1 : (1 : ℝ) ≤ tpar N := by linarith
  have ht2 : (2 : ℝ) ≤ tpar N := by linarith
  have ht8 : 0 < tpar N ^ 8 := by positivity
  have ht81 : 1 ≤ tpar N ^ 8 := one_le_pow₀ ht1
  have ht48 : tpar N ^ 4 ≤ tpar N ^ 8 := pow_le_pow_right₀ ht1 (by norm_num)
  have hL0 : 0 < Real.log N := by linarith
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hWt := weights_le hW hN
  have hQpos : 0 < ⌈tpar N ^ 8⌉₊ := Nat.ceil_pos.mpr ht8
  have hQge : tpar N ^ 8 ≤ (⌈tpar N ^ 8⌉₊ : ℝ) := Nat.le_ceil _
  have hQ0pos : (0 : ℝ) < (Q0par N : ℝ) := by
    have : (2 : ℝ) ≤ (Q0par N : ℝ) := by exact_mod_cast hQ2
    linarith
  have hfacts : ∀ (q : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 8⌉₊ →
      |β| ≤ 1 / (((⌈tpar N ^ 8⌉₊ : ℝ) + 1) * q) →
      (1 : ℝ) ≤ q ∧ (q : ℝ) ≤ 2 * tpar N ^ 8 ∧ |β| ≤ 1 / (tpar N ^ 8 * q) ∧
        |β| ≤ 1 / (2 * (q : ℝ) * (Q0par N : ℝ)) := by
    intro q β hq hqQ hβ
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hqQ' : (q : ℝ) ≤ (⌈tpar N ^ 8⌉₊ : ℝ) := by exact_mod_cast hqQ
    have hQlt' : (⌈tpar N ^ 8⌉₊ : ℝ) < tpar N ^ 8 + 1 := Nat.ceil_lt_add_one ht8.le
    refine ⟨hq1, by linarith, hβ.trans ?_, hβ.trans ?_⟩
    · apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
    · apply one_div_le_one_div_of_le (by positivity)
      calc 2 * (q : ℝ) * (Q0par N : ℝ) = (2 * (Q0par N : ℝ)) * q := by ring
        _ ≤ ((⌈tpar N ^ 8⌉₊ : ℝ) + 1) * q :=
          mul_le_mul_of_nonneg_right (by linarith) hq0.le
  have h1 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 8⌉₊ → a.Coprime q →
      |β| ≤ 1 / (((⌈tpar N ^ 8⌉₊ : ℝ) + 1) * q) →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        12 * K * tpar N ^ 10 * (Real.log N) ^ 2 := by
    intro q a β hq hqQ hcop hβ
    obtain ⟨hq1, hq2, hβ1, _⟩ := hfacts q β hq hqQ hβ
    exact (hMA q a N β hq hcop hN2).trans (est1 hK.le ht2 hNt hq1 hq2 hβ1)
  have h2 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 8⌉₊ → a.Coprime q →
      |β| ≤ 1 / (((⌈tpar N ^ 8⌉₊ : ℝ) + 1) * q) →
      ‖expSum (model (Q0par N)) N ((a : ℝ) / q + β) -
          (if q ≤ Q0par N then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        56 * C * tpar N ^ 10 * (Real.log N) ^ 2 := by
    intro q a β hq hqQ hcop hβ
    obtain ⟨hq1, hq2, hβ1, hβ2⟩ := hfacts q β hq hqQ hβ
    exact (hMM (Q0par N) q a N β (8 * tpar N) (by omega) hq hcop hN1 hWt hβ2).trans
      (est2 hC.le ht2 hNt hq1 hq2 (abs_nonneg β) hβ1 (Nat.cast_nonneg _) hQle hL1)
  have h3 : ∀ (q : ℕ) (β : ℝ), Q0par N < q → q ≤ ⌈tpar N ^ 8⌉₊ →
      ‖muOverPhi q * expSum (fun _ => 1) N β‖ ≤ 16 * tpar N ^ 10 * (Real.log N) ^ 2 := by
    intro q β hq _
    have hq1 : 1 ≤ q := by omega
    have hqr : tpar N ^ 4 / 2 ≤ (q : ℝ) := by
      have : (Q0par N : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : Q0par N + 1 ≤ q)
      linarith
    rw [norm_mul]
    have e3 := est3 ht0 hNt hqr (hφ q hq1) (norm_muOverPhi_le q) (norm_nonneg _)
      (norm_expSum_one_le N β)
    have h9 : tpar N ^ 9 ≤ tpar N ^ 10 * (Real.log N) ^ 2 := by
      have ha : tpar N ^ 9 ≤ tpar N ^ 10 := pow_le_pow_right₀ ht1 (by norm_num)
      have hb : (1 : ℝ) ≤ (Real.log N) ^ 2 := one_le_pow₀ hL1
      calc tpar N ^ 9 ≤ tpar N ^ 10 := ha
        _ = tpar N ^ 10 * 1 := (mul_one _).symm
        _ ≤ tpar N ^ 10 * (Real.log N) ^ 2 := mul_le_mul_of_nonneg_left hb (by positivity)
    linarith
  have hpos : 0 ≤ 16 * tpar N ^ 10 * (Real.log N) ^ 2 := by positivity
  have hmain := sup_bound_of_pieces hQpos h1 h2 h3 hpos α
  calc ‖expSum vM N α - expSum (model (Q0par N)) N α‖
      ≤ 12 * K * tpar N ^ 10 * (Real.log N) ^ 2 + 56 * C * tpar N ^ 10 * (Real.log N) ^ 2 +
          16 * tpar N ^ 10 * (Real.log N) ^ 2 := hmain
    _ = (12 * K + 56 * C + 16) * tpar N ^ 10 * (Real.log N) ^ 2 := by ring

/-! ### The sup bound, regime `Q ≈ N^(1/2)` -/

/-- `sup_α ‖S(α) − S*(α)‖ ≤ C₁ t^9 log^A N` for `N ≥ 16^12`, from the square-root major-arc
bound and the sharp model bound. -/
theorem sup_bound_half
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) :
    ∃ (C₁ : ℝ) (A : ℕ), 0 < C₁ ∧ ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤
        C₁ * tpar N ^ 9 * (Real.log N) ^ A := by
  obtain ⟨K, A, hK, hMA⟩ := hMAs
  obtain ⟨C, hC, hMM⟩ := hMMs
  refine ⟨K * 2 ^ (A + 1) + 600 * C + 16, A, by positivity, fun N hN α => ?_⟩
  obtain ⟨ht, hNt, hL1, hLt, hQ2, hQle, hQlt, hQq⟩ := par_facts hN
  have ht0 : 0 < tpar N := by linarith
  have ht1 : (1 : ℝ) ≤ tpar N := by linarith
  have ht2 : (2 : ℝ) ≤ tpar N := by linarith
  have ht6 : 0 < tpar N ^ 6 := by positivity
  have ht61 : 1 ≤ tpar N ^ 6 := one_le_pow₀ ht1
  have ht46 : tpar N ^ 4 ≤ tpar N ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
  have hL0 : 0 < Real.log N := by linarith
  have hLpow : (1 : ℝ) ≤ (Real.log N) ^ A := one_le_pow₀ hL1
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN
  have hWt := weights_le hW hN
  have hQpos : 0 < ⌈tpar N ^ 6⌉₊ := Nat.ceil_pos.mpr ht6
  have hQge : tpar N ^ 6 ≤ (⌈tpar N ^ 6⌉₊ : ℝ) := Nat.le_ceil _
  have hQ0pos : (0 : ℝ) < (Q0par N : ℝ) := by
    have : (2 : ℝ) ≤ (Q0par N : ℝ) := by exact_mod_cast hQ2
    linarith
  have hfacts : ∀ (q : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 6⌉₊ →
      |β| ≤ 1 / (((⌈tpar N ^ 6⌉₊ : ℝ) + 1) * q) →
      (1 : ℝ) ≤ q ∧ (q : ℝ) ≤ 2 * tpar N ^ 6 ∧ |β| ≤ 1 / (tpar N ^ 6 * q) ∧
        |β| ≤ 1 / (2 * (q : ℝ) * (Q0par N : ℝ)) ∧ |β| ≤ 1 / 2 := by
    intro q β hq hqQ hβ
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hqQ' : (q : ℝ) ≤ (⌈tpar N ^ 6⌉₊ : ℝ) := by exact_mod_cast hqQ
    have hQlt' : (⌈tpar N ^ 6⌉₊ : ℝ) < tpar N ^ 6 + 1 := Nat.ceil_lt_add_one ht6.le
    refine ⟨hq1, by linarith, hβ.trans ?_, hβ.trans ?_, hβ.trans ?_⟩
    · apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
    · apply one_div_le_one_div_of_le (by positivity)
      calc 2 * (q : ℝ) * (Q0par N : ℝ) = (2 * (Q0par N : ℝ)) * q := by ring
        _ ≤ ((⌈tpar N ^ 6⌉₊ : ℝ) + 1) * q :=
          mul_le_mul_of_nonneg_right (by linarith) hq0.le
    · apply one_div_le_one_div_of_le (by norm_num)
      have h2 : (2 : ℝ) ≤ (⌈tpar N ^ 6⌉₊ : ℝ) + 1 := by linarith
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ ((⌈tpar N ^ 6⌉₊ : ℝ) + 1) * q := mul_le_mul h2 hq1 zero_le_one (by linarith)
  have h1 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 6⌉₊ → a.Coprime q →
      |β| ≤ 1 / (((⌈tpar N ^ 6⌉₊ : ℝ) + 1) * q) →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * 2 ^ (A + 1) * tpar N ^ 9 * (Real.log N) ^ A := by
    intro q a β hq hqQ hcop hβ
    obtain ⟨hq1, hq2, hβ1, _, hβ3⟩ := hfacts q β hq hqQ hβ
    exact (hMA q a N β hq hcop hN2 hβ3).trans
      (est1h A hK.le ht2 hNt hq1 hq2 (abs_nonneg β) hβ1)
  have h2 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ ⌈tpar N ^ 6⌉₊ → a.Coprime q →
      |β| ≤ 1 / (((⌈tpar N ^ 6⌉₊ : ℝ) + 1) * q) →
      ‖expSum (model (Q0par N)) N ((a : ℝ) / q + β) -
          (if q ≤ Q0par N then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        600 * C * tpar N ^ 9 * (Real.log N) ^ A := by
    intro q a β hq hqQ hcop hβ
    obtain ⟨hq1, hq2, _, hβ2, _⟩ := hfacts q β hq hqQ hβ
    have e := (hMM (Q0par N) q a N β (8 * tpar N) (by omega) hq hcop hN1 hWt hβ2).trans
      (est2h hC.le ht hNt hq1 hq2 (Nat.cast_nonneg _) hQle hLt hL1)
    have e' : 600 * C * tpar N ^ 9 * 1 ≤ 600 * C * tpar N ^ 9 * (Real.log N) ^ A :=
      mul_le_mul_of_nonneg_left hLpow (by positivity)
    linarith
  have h3 : ∀ (q : ℕ) (β : ℝ), Q0par N < q → q ≤ ⌈tpar N ^ 6⌉₊ →
      ‖muOverPhi q * expSum (fun _ => 1) N β‖ ≤ 16 * tpar N ^ 9 * (Real.log N) ^ A := by
    intro q β hq _
    have hq1 : 1 ≤ q := by omega
    have hqr : tpar N ^ 4 / 2 ≤ (q : ℝ) := by
      have : (Q0par N : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : Q0par N + 1 ≤ q)
      linarith
    rw [norm_mul]
    have e3 := est3 ht0 hNt hqr (hφ q hq1) (norm_muOverPhi_le q) (norm_nonneg _)
      (norm_expSum_one_le N β)
    have e' : 16 * tpar N ^ 9 * 1 ≤ 16 * tpar N ^ 9 * (Real.log N) ^ A :=
      mul_le_mul_of_nonneg_left hLpow (by positivity)
    linarith
  have hpos : 0 ≤ 16 * tpar N ^ 9 * (Real.log N) ^ A := by positivity
  have hmain := sup_bound_of_pieces hQpos h1 h2 h3 hpos α
  calc ‖expSum vM N α - expSum (model (Q0par N)) N α‖
      ≤ K * 2 ^ (A + 1) * tpar N ^ 9 * (Real.log N) ^ A +
          600 * C * tpar N ^ 9 * (Real.log N) ^ A + 16 * tpar N ^ 9 * (Real.log N) ^ A := hmain
    _ = (K * 2 ^ (A + 1) + 600 * C + 16) * tpar N ^ 9 * (Real.log N) ^ A := by ring

/-! ### Parseval and counting with the parameters `Q0par`, `Wm = 8 t` -/

/-- For any sup bound `B N`: `#sumFailures X · (N/4)² ≤ 2 B(N)² (∑ Λ² + ∑ Λ*²)`, `N = 2X`. -/
theorem sum_core_gen (hF : FourierSumBound) (hW : ModelWeightBound) (hS : ModelSumLower)
    (hL2 : ModelL2Bound) {B : ℕ → ℝ}
    (hsup : ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ B N)
    {X : ℕ} (hX : 16 ^ 12 ≤ 2 * X) :
    ((sumFailures X).card : ℝ) * (((2 * X : ℕ) : ℝ) / 4) ^ 2 ≤
      2 * B (2 * X) ^ 2 *
        ((Real.log 4 + 4) * tpar (2 * X) ^ 12 * Real.log ((2 * X : ℕ) : ℝ) +
          tpar (2 * X) ^ 12 * selbergG (Q0par (2 * X)) + 32 * tpar (2 * X) ^ 10) := by
  obtain ⟨_, _, _, _, hQ2, _, _, _⟩ := par_facts hX
  have hX1 : 1 ≤ X := by
    have : (2 : ℕ) ≤ 16 ^ 12 := by norm_num
    omega
  have h1 := sum_card_mul_le hF hS hX1 hQ2 (weights_le hW hX) (hsup (2 * X) hX) (margin hX)
  exact h1.trans (mul_le_mul_of_nonneg_left (l2_bound hW hL2 hX) (by positivity))

/-- The same for differences, `N = Y ≥ 4X`. -/
theorem diff_core_gen (hF : FourierDiffBound) (hW : ModelWeightBound) (hD : ModelDiffLower)
    (hL2 : ModelL2Bound) {B : ℕ → ℝ}
    (hsup : ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ B N)
    {X Y : ℕ} (hY : 16 ^ 12 ≤ Y) (hXY : 4 * X ≤ Y) :
    ((diffFailures X Y).card : ℝ) * ((Y : ℝ) / 4) ^ 2 ≤
      2 * B Y ^ 2 *
        ((Real.log 4 + 4) * tpar Y ^ 12 * Real.log (Y : ℝ) +
          tpar Y ^ 12 * selbergG (Q0par Y) + 32 * tpar Y ^ 10) := by
  obtain ⟨_, _, _, _, hQ2, _, _, _⟩ := par_facts hY
  have h1 := diff_card_mul_le hF hD hXY hQ2 (weights_le hW hY) (hsup Y hY) (margin hY)
  exact h1.trans (mul_le_mul_of_nonneg_left (l2_bound hW hL2 hY) (by positivity))

/-- The bound that comes out of the counting step when `sup ≤ C₁ t^10 log² N`. -/
noncomputable def coreBound (C : ℝ) (N : ℕ) : ℝ :=
  C * (Real.log N) ^ 4 *
    ((Real.log 4 + 4) * tpar N ^ 8 * Real.log N + tpar N ^ 8 * selbergG (Q0par N) +
      32 * tpar N ^ 6)

theorem sum_core (hF : FourierSumBound) (hW : ModelWeightBound) (hS : ModelSumLower)
    (hL2 : ModelL2Bound) {C₁ : ℝ}
    (hsup : ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ C₁ * tpar N ^ 10 * (Real.log N) ^ 2)
    {X : ℕ} (hX : 16 ^ 12 ≤ 2 * X) :
    ((sumFailures X).card : ℝ) ≤ coreBound (32 * C₁ ^ 2) (2 * X) := by
  obtain ⟨ht, hNt, _⟩ := par_facts hX
  have h1 := sum_core_gen hF hW hS hL2
    (B := fun N => C₁ * tpar N ^ 10 * (Real.log N) ^ 2) hsup hX
  unfold coreBound
  exact core_algebra (by linarith) hNt h1 le_rfl

theorem diff_core (hF : FourierDiffBound) (hW : ModelWeightBound) (hD : ModelDiffLower)
    (hL2 : ModelL2Bound) {C₁ : ℝ}
    (hsup : ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ C₁ * tpar N ^ 10 * (Real.log N) ^ 2)
    {X Y : ℕ} (hY : 16 ^ 12 ≤ Y) (hXY : 4 * X ≤ Y) :
    ((diffFailures X Y).card : ℝ) ≤ coreBound (32 * C₁ ^ 2) Y := by
  obtain ⟨ht, hNt, _⟩ := par_facts hY
  have h1 := diff_core_gen hF hW hD hL2
    (B := fun N => C₁ * tpar N ^ 10 * (Real.log N) ^ 2) hsup hY hXY
  unfold coreBound
  exact core_algebra (by linarith) hNt h1 le_rfl

/-! ### The final shapes in the regime `Q ≈ N^(2/3)` -/

theorem log4_add_four_pos : (0 : ℝ) < Real.log 4 + 4 := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

/-- Exponent `3/4`, with `G(Q0) ≤ 8 Q0^(1/4) ≤ 8 t`. -/
theorem coreBound_le_34 (hφ : TotientLowerBound) {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hN : 16 ^ 12 ≤ N) :
    coreBound C N ≤
      C * (12 * (Real.log 4 + 4) + 40) * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ 4 := by
  obtain ⟨ht, _, _, hLt, _, _, _, hQq⟩ := par_facts hN
  have hG : selbergG (Q0par N) ≤ 8 * tpar N := by
    have h1 := selbergG_le_of_totient hφ (Q0par N)
    linarith
  rw [← tpar_pow9 N]
  unfold coreBound
  exact core34 hC log4_add_four_pos.le (by linarith) hLt hG

/-- `G(Q0) ≤ 2 C_G log N` from `SelbergGLog`. -/
theorem selbergG_le_log {CG : ℝ} (hCG : 0 < CG)
    (hG : ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ CG * (1 + Real.log Q0)) {N : ℕ}
    (hN : 16 ^ 12 ≤ N) : selbergG (Q0par N) ≤ (2 * CG) * Real.log N := by
  obtain ⟨ht, hNt, hL1, _, hQ2, hQle, _, _⟩ := par_facts hN
  have h1 := hG (Q0par N) (by omega)
  have h2 : Real.log (Q0par N) ≤ Real.log N := by
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
    have h412 : tpar N ^ 4 ≤ tpar N ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h40 : (0 : ℝ) ≤ tpar N ^ 4 := by positivity
    linarith
  calc selbergG (Q0par N) ≤ CG * (1 + Real.log (Q0par N)) := h1
    _ ≤ CG * (2 * Real.log N) := mul_le_mul_of_nonneg_left (by linarith) hCG.le
    _ = 2 * CG * Real.log N := by ring

/-- Exponent `2/3`, with `G(Q0) ≪ log N`. -/
theorem coreBound_le_23 {CG : ℝ} (hCG : 0 < CG)
    (hG : ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ CG * (1 + Real.log Q0)) {C : ℝ} (hC : 0 ≤ C)
    {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    coreBound C N ≤
      C * (Real.log 4 + 4 + 2 * CG + 32) * (N : ℝ) ^ (2 / 3 : ℝ) * (Real.log N) ^ 5 := by
  obtain ⟨ht, _, hL1, _, _, _, _, _⟩ := par_facts hN
  rw [← tpar_pow8 N]
  unfold coreBound
  exact core23 hC (by linarith) hL1 (selbergG_le_log hCG hG hN)

/-! ### The circle-method packages of `Goldbach.Defs3` -/

/-- Parts (a), (b), (c) of the packages, with `g = model (Q0par N)`. -/
theorem package_abc (hW : ModelWeightBound) (hL2 : ModelL2Bound) {CG : ℝ} (hCG : 0 < CG)
    (hG : ∀ Q0 : ℕ, 1 ≤ Q0 → selbergG Q0 ≤ CG * (1 + Real.log Q0)) {C₁ : ℝ} {A : ℕ}
    (hC₁ : 0 < C₁)
    (hsup : ∀ N : ℕ, 16 ^ 12 ≤ N → ∀ α : ℝ,
      ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ C₁ * tpar N ^ 9 * (Real.log N) ^ A)
    {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    (∀ α : ℝ, ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤
        (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ A) ∧
    (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤
        (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * N * Real.log N) ∧
    (∑ m ∈ Icc 1 N, ‖model (Q0par N) m‖ ^ 2 ≤
        (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * N * Real.log N) := by
  obtain ⟨ht, hNt, hL1, _, hQ2, _, _, _⟩ := par_facts hN
  have hc := log4_add_four_pos
  have hL0 : 0 ≤ Real.log N := by linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNL : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg hN0 hL0
  refine ⟨fun α => ?_, ?_, ?_⟩
  · have h := hsup N hN α
    rw [tpar_pow9] at h
    have hP : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ A :=
      mul_nonneg (Real.rpow_nonneg hN0 _) (pow_nonneg hL0 A)
    calc ‖expSum vM N α - expSum (model (Q0par N)) N α‖
        ≤ C₁ * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ A := h
      _ = C₁ * ((N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ A) := mul_assoc _ _ _
      _ ≤ (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith) hP
      _ = (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * (N : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log N) ^ A := (mul_assoc _ _ _).symm
  · calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := sum_vM_sq_le N
      _ = (Real.log 4 + 4) * ((N : ℝ) * Real.log N) := mul_assoc _ _ _
      _ ≤ (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * ((N : ℝ) * Real.log N) :=
          mul_le_mul_of_nonneg_right (by linarith) hNL
      _ = (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * N * Real.log N := (mul_assoc _ _ _).symm
  · have h2 := hL2 (Q0par N) N (8 * tpar N) (by omega) (weights_le hW hN)
    have hGl := selbergG_le_log hCG hG hN
    have h3 := model_term_le hN
    have h4 : (N : ℝ) * selbergG (Q0par N) ≤ (N : ℝ) * (2 * CG * Real.log N) :=
      mul_le_mul_of_nonneg_left hGl hN0
    have h5 : tpar N ^ 10 ≤ (N : ℝ) := by
      rw [hNt]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 : (N : ℝ) * 1 ≤ (N : ℝ) * Real.log N := mul_le_mul_of_nonneg_left hL1 hN0
    have p1 : 0 ≤ C₁ * ((N : ℝ) * Real.log N) := mul_nonneg hC₁.le hNL
    have p2 : 0 ≤ (Real.log 4 + 4) * ((N : ℝ) * Real.log N) := mul_nonneg hc.le hNL
    have e : (C₁ + (Real.log 4 + 4) + (2 * CG + 32)) * N * Real.log N =
        C₁ * ((N : ℝ) * Real.log N) + (Real.log 4 + 4) * ((N : ℝ) * Real.log N) +
          (N : ℝ) * (2 * CG * Real.log N) + 32 * ((N : ℝ) * Real.log N) := by ring
    rw [e]
    linarith

/-- Part (d) of `SumPackage`: the gap at an exceptional `n ∈ [N/2, N]`. -/
theorem sum_gap (hW : ModelWeightBound) (hS : ModelSumLower) {N n : ℕ} (hN : 16 ^ 12 ≤ N)
    (h2n : N ≤ 2 * n) (hnN : n ≤ N) (hev : Even n)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (N : ℝ) / 8 ≤
      ‖addCount vM vM N n - addCount (model (Q0par N)) (model (Q0par N)) N n‖ := by
  obtain ⟨_, _, _, _, hQ2, _, _, _⟩ := par_facts hN
  have hn1 : 1 ≤ n := by
    have : (2 : ℕ) ≤ 16 ^ 12 := by norm_num
    omega
  have hdev := sum_dev_lower hS hQ2 (weights_le hW hN) hn1 hnN hev hnp
  have hm := margin hN
  have h2n' : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2n
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Part (d) of `DiffPackage`: the gap at an exceptional `h ∈ [N/4, N/2]`. -/
theorem diff_gap (hW : ModelWeightBound) (hD : ModelDiffLower) {N h : ℕ} (hN : 16 ^ 12 ≤ N)
    (h4h : N ≤ 4 * h) (h2h : 2 * h ≤ N) (hev : Even h)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) :
    (N : ℝ) / 8 ≤
      ‖subCount vM vM N h - subCount (model (Q0par N)) (model (Q0par N)) N h‖ := by
  obtain ⟨_, _, _, _, hQ2, _, _, _⟩ := par_facts hN
  have hh1 : 1 ≤ h := by
    have : (4 : ℕ) ≤ 16 ^ 12 := by norm_num
    omega
  have hdev := diff_dev_lower hD hQ2 (weights_le hW hN) hh1 (by omega : h ≤ N) hev hnp
  have hm := margin hN
  have h2h' : 2 * (h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2h
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-! ### From large `N` to all `X ≥ 2` -/

/-- Sums: from a bound for `N = 2X ≥ N₀` to a bound for all `X ≥ 2`. -/
theorem finish_sum (N₀ : ℕ) {θ : ℝ} {A : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {C : ℝ} (hC : 0 < C)
    (h : ∀ X : ℕ, N₀ ≤ 2 * X → ((sumFailures X).card : ℝ) ≤
      C * ((2 * X : ℕ) : ℝ) ^ θ * (Real.log ((2 * X : ℕ) : ℝ)) ^ A) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C' * (X : ℝ) ^ θ * (Real.log X) ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2A : 0 < (Real.log 2) ^ A := pow_pos hl2 A
  have hN₀ : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  refine ⟨C * 2 ^ (A + 1) + ((N₀ : ℝ) + 1) / (Real.log 2) ^ A, by positivity,
    fun X hX => ?_⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  refine finish_real hθ0 (by positivity) (by positivity) hX2 ?_
  by_cases hbig : N₀ ≤ 2 * X
  · left
    have h1 := h X hbig
    have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by norm_num
    rw [hcast] at h1
    exact h1.trans (convert_two_mul A hC.le hX2 hθ1)
  · right
    have h1 := card_sumFailures_le X
    have h2 : (X : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : X ≤ N₀)
    linarith

/-- Differences: from a bound for `Y ≥ N₀` to a bound for all `Y ≥ 4X`, `X ≥ 2`. -/
theorem finish_diff (N₀ : ℕ) {θ : ℝ} {A : ℕ} (hθ0 : 0 ≤ θ) {C : ℝ} (hC : 0 < C)
    (h : ∀ X Y : ℕ, N₀ ≤ Y → 4 * X ≤ Y → ((diffFailures X Y).card : ℝ) ≤
      C * (Y : ℝ) ^ θ * (Real.log Y) ^ A) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C' * (Y : ℝ) ^ θ * (Real.log Y) ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2A : 0 < (Real.log 2) ^ A := pow_pos hl2 A
  have hN₀ : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  refine ⟨C + (N₀ : ℝ) / (Real.log 2) ^ A, by positivity, fun X Y hX hXY => ?_⟩
  have hY2 : (2 : ℝ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  refine finish_real hθ0 hC.le hN₀ hY2 ?_
  by_cases hbig : N₀ ≤ Y
  · left
    exact h X Y hbig hXY
  · right
    have h1 := card_diffFailures_le X Y
    have h2 : (X : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : X ≤ N₀)
    linarith

/-- Differences in the window `[X, 2X]` with primes up to `4X`: from `N = 4X ≥ N₀` to all
`X ≥ 2`. -/
theorem finish_diffAt (N₀ : ℕ) {θ : ℝ} {A : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {C : ℝ}
    (hC : 0 < C)
    (h : ∀ X : ℕ, N₀ ≤ 4 * X → ((diffFailuresAt X).card : ℝ) ≤
      C * ((4 * X : ℕ) : ℝ) ^ θ * (Real.log ((4 * X : ℕ) : ℝ)) ^ A) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 2 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C' * (X : ℝ) ^ θ * (Real.log X) ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2A : 0 < (Real.log 2) ^ A := pow_pos hl2 A
  have hN₀ : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  refine ⟨C * 2 ^ (A + 1) * 2 ^ (A + 1) + ((N₀ : ℝ) + 1) / (Real.log 2) ^ A, by positivity,
    fun X hX => ?_⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  refine finish_real hθ0 (by positivity) (by positivity) hX2 ?_
  by_cases hbig : N₀ ≤ 4 * X
  · left
    have h1 := h X hbig
    have hcast : ((4 * X : ℕ) : ℝ) = 2 * (2 * (X : ℝ)) := by
      push_cast
      ring
    rw [hcast] at h1
    have h2 := convert_two_mul (C := C) (x := 2 * (X : ℝ)) (θ := θ) A hC.le (by linarith) hθ1
    have h3 := convert_two_mul (C := C * 2 ^ (A + 1)) (x := (X : ℝ)) (θ := θ) A
      (by positivity) hX2 hθ1
    exact h1.trans (h2.trans h3)
  · right
    have h1 := card_diffFailuresAt_le X
    have h2 : (X : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : X ≤ N₀)
    linarith

/-- Signed problem through sums: `signedFailures X Y ⊆ sumFailures X`. -/
theorem finish_signed_sum {θ : ℝ} {A : ℕ} {C : ℝ}
    (h : ∀ X : ℕ, 2 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ * (Real.log X) ^ A)
    (X Y : ℕ) (hX : 2 ≤ X) :
    ((signedFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ θ * (Real.log X) ^ A := by
  have hsub := Finset.card_le_card (signedFailures_subset_sumFailures X Y)
  have h3 : ((signedFailures X Y).card : ℝ) ≤ ((sumFailures X).card : ℝ) := by
    exact_mod_cast hsub
  exact h3.trans (h X hX)

/-- Signed problem through differences: `signedFailures X (8X) ⊆ diffFailures (2X) (8X)`. -/
theorem finish_signed_diff {θ : ℝ} {A : ℕ} (hθ1 : θ ≤ 1) {C : ℝ} (hC : 0 < C)
    (h : ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y → ((diffFailures X Y).card : ℝ) ≤
      C * (Y : ℝ) ^ θ * (Real.log Y) ^ A) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C' * (X : ℝ) ^ θ * (Real.log X) ^ A := by
  refine ⟨C * 2 ^ (A + 1) * 2 ^ (A + 1) * 2 ^ (A + 1), by positivity, fun X hX => ?_⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hsub := Finset.card_le_card
    (signedFailures_subset_diffFailures (by omega : 1 ≤ X) (8 * X))
  have h1 := h (2 * X) (8 * X) (by omega) (by omega)
  have hcast : ((8 * X : ℕ) : ℝ) = 8 * (X : ℝ) := by norm_num
  rw [hcast] at h1
  have h2 := convert_eight_mul (C := C) (x := (X : ℝ)) (θ := θ) A hC.le hX2 hθ1
  have h3 : ((signedFailures X (8 * X)).card : ℝ) ≤
      ((diffFailures (2 * X) (8 * X)).card : ℝ) := by
    exact_mod_cast hsub
  exact h3.trans (h1.trans h2)

/-- Dyadic decomposition: a bound for the windows `diffFailuresAt (2^j)` gives a bound for
`diffFailures X Y` in terms of `X` alone (any `Y ≥ 4X`). -/
theorem dyadic_diff {C : ℝ} {B : ℕ} (hC : 0 ≤ C)
    (hAt : ∀ X : ℕ, 2 ≤ X → ((diffFailuresAt X).card : ℝ) ≤
      C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B)
    {X Y : ℕ} (hX : 2 ≤ X) (hXY : 4 * X ≤ Y) :
    ((diffFailures X Y).card : ℝ) ≤ 4 * C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B := by
  have hr43 := sqrt_two_ge
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hLB : 0 ≤ (Real.log X) ^ B := pow_nonneg hL0 B
  have hCL : 0 ≤ C * (Real.log X) ^ B := mul_nonneg hC hLB
  have hcard : ((diffFailures X Y).card : ℝ) ≤
      ∑ j ∈ Icc 1 (Nat.log 2 X), ((diffFailuresAt (2 ^ j)).card : ℝ) := by
    have h1 := (Finset.card_le_card (diffFailures_subset_biUnion (X := X) hXY)).trans
      Finset.card_biUnion_le
    exact_mod_cast h1
  have hterm : ∀ j ∈ Icc 1 (Nat.log 2 X), ((diffFailuresAt (2 ^ j)).card : ℝ) ≤
      C * (Real.log X) ^ B * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j := by
    intro j hj
    rw [mem_Icc] at hj
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
    have h2jX : 2 ^ j ≤ X := by
      calc 2 ^ j ≤ 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by norm_num) hj.2
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h := hAt (2 ^ j) h2j
    rw [rpow_half_two_pow] at h
    have hlog : Real.log ((2 ^ j : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2jX)
    have hlog0 : 0 ≤ Real.log ((2 ^ j : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hpow : (Real.log ((2 ^ j : ℕ) : ℝ)) ^ B ≤ (Real.log X) ^ B :=
      pow_le_pow_left₀ hlog0 hlog B
    calc ((diffFailuresAt (2 ^ j)).card : ℝ)
        ≤ C * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j * (Real.log ((2 ^ j : ℕ) : ℝ)) ^ B := h
      _ ≤ C * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j * (Real.log X) ^ B :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (pow_nonneg hr0.le j))
      _ = C * (Real.log X) ^ B * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j := by ring
  have hgeom : ∑ j ∈ Icc 1 (Nat.log 2 X), ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j ≤
      4 * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ Nat.log 2 X := by
    refine le_trans ?_ (geom_sum_le hr43 (Nat.log 2 X))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      (fun j _ _ => pow_nonneg hr0.le j)
    rw [mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  have hrJ : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ Nat.log 2 X ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← rpow_half_two_pow]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)) (by norm_num)
  calc ((diffFailures X Y).card : ℝ)
      ≤ ∑ j ∈ Icc 1 (Nat.log 2 X), ((diffFailuresAt (2 ^ j)).card : ℝ) := hcard
    _ ≤ ∑ j ∈ Icc 1 (Nat.log 2 X), C * (Real.log X) ^ B * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j :=
        Finset.sum_le_sum hterm
    _ = C * (Real.log X) ^ B * ∑ j ∈ Icc 1 (Nat.log 2 X), ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * (Real.log X) ^ B * (4 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCL
    _ = 4 * C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B := by ring

end Exc

open Exc

/-! ## Exponent 3/4 -/

/-- **T1, exponent 3/4.**  The number of even `n ∈ [X, 2X]` that are not a sum of two primes
is `≪ X^(3/4) (log X)^4`, from the interface statements. -/
theorem sum_exceptional_of
    (hF : FourierSumBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (3/4 : ℝ) * (Real.log X) ^ 4 := by
  obtain ⟨C₁, hC₁, hsup⟩ := sup_bound hMM hW hφ hMA
  have hc := log4_add_four_pos
  exact finish_sum (16 ^ 12) (θ := 3 / 4) (A := 4) (by norm_num) (by norm_num)
    (C := 32 * C₁ ^ 2 * (12 * (Real.log 4 + 4) + 40)) (by positivity)
    (fun X hX => (sum_core hF hW hS hL2 hsup hX).trans
      (coreBound_le_34 hφ (by positivity) hX))

/-- **T2, exponent 3/4.**  Even `h ≤ X` that are not a difference of two primes `≤ Y`,
`Y ≥ 4X`. -/
theorem diff_exceptional_of
    (hF : FourierDiffBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (3/4 : ℝ) * (Real.log Y) ^ 4 := by
  obtain ⟨C₁, hC₁, hsup⟩ := sup_bound hMM hW hφ hMA
  have hc := log4_add_four_pos
  exact finish_diff (16 ^ 12) (θ := 3 / 4) (A := 4) (by norm_num)
    (C := 32 * C₁ ^ 2 * (12 * (Real.log 4 + 4) + 40)) (by positivity)
    (fun X Y hY hXY => (diff_core hF hW hD hL2 hsup hY hXY).trans
      (coreBound_le_34 hφ (by positivity) hY))

/-- **T3, exponent 3/4** (through sums). -/
theorem signed_exceptional_of
    (hF : FourierSumBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (3/4 : ℝ) * (Real.log X) ^ 4 := by
  obtain ⟨C, hC, h⟩ := sum_exceptional_of hF hMM hW hφ hS hL2 hMA
  exact ⟨C, hC, fun X hX => finish_signed_sum h X (8 * X) hX⟩

/-- **T3, exponent 3/4** (through differences). -/
theorem signed_exceptional_of_diff
    (hF : FourierDiffBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (3/4 : ℝ) * (Real.log X) ^ 4 := by
  obtain ⟨C, hC, h⟩ := diff_exceptional_of hF hMM hW hφ hD hL2 hMA
  exact finish_signed_diff (by norm_num) hC h

/-! ## Exponent 2/3 -/

/-- **T1, exponent 2/3.** -/
theorem sum_exceptional_of_log
    (hF : FourierSumBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound)
    (hG : SelbergGLog) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (2/3 : ℝ) * (Real.log X) ^ 5 := by
  obtain ⟨C₁, hC₁, hsup⟩ := sup_bound hMM hW hφ hMA
  obtain ⟨CG, hCG, hG⟩ := hG
  have hc := log4_add_four_pos
  exact finish_sum (16 ^ 12) (θ := 2 / 3) (A := 5) (by norm_num) (by norm_num)
    (C := 32 * C₁ ^ 2 * (Real.log 4 + 4 + 2 * CG + 32)) (by positivity)
    (fun X hX => (sum_core hF hW hS hL2 hsup hX).trans
      (coreBound_le_23 hCG hG (by positivity) hX))

/-- **T2, exponent 2/3.** -/
theorem diff_exceptional_of_log
    (hF : FourierDiffBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound)
    (hG : SelbergGLog) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (2/3 : ℝ) * (Real.log Y) ^ 5 := by
  obtain ⟨C₁, hC₁, hsup⟩ := sup_bound hMM hW hφ hMA
  obtain ⟨CG, hCG, hG⟩ := hG
  have hc := log4_add_four_pos
  exact finish_diff (16 ^ 12) (θ := 2 / 3) (A := 5) (by norm_num)
    (C := 32 * C₁ ^ 2 * (Real.log 4 + 4 + 2 * CG + 32)) (by positivity)
    (fun X Y hY hXY => (diff_core hF hW hD hL2 hsup hY hXY).trans
      (coreBound_le_23 hCG hG (by positivity) hY))

/-- **T3, exponent 2/3** (through sums). -/
theorem signed_exceptional_of_log
    (hF : FourierSumBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound)
    (hG : SelbergGLog) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (2/3 : ℝ) * (Real.log X) ^ 5 := by
  obtain ⟨C, hC, h⟩ := sum_exceptional_of_log hF hMM hW hφ hS hL2 hMA hG
  exact ⟨C, hC, fun X hX => finish_signed_sum h X (8 * X) hX⟩

/-- **T3, exponent 2/3** (through differences). -/
theorem signed_exceptional_of_diff_log
    (hF : FourierDiffBound) (hMM : ModelMajorArcBound) (hW : ModelWeightBound)
    (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound) (hMA : MajorArcBound)
    (hG : SelbergGLog) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (2/3 : ℝ) * (Real.log X) ^ 5 := by
  obtain ⟨C, hC, h⟩ := diff_exceptional_of_log hF hMM hW hφ hD hL2 hMA hG
  exact finish_signed_diff (by norm_num) hC h

/-! ## The circle-method packages -/

/-- The package for sums (`Goldbach.SumPackage`), from the square-root major-arc bound and the
sharp model bound (written out inline: they are `Goldbach.MajorArcSqrtBound` and
`Goldbach.ModelMajorArcBoundSharp`).  The model is `g = model (Exc.Q0par N)`, the threshold is
`N₀ = 16^12`. -/
theorem sumPackage_of
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) : SumPackage := by
  obtain ⟨C₁, A, hC₁, hsup⟩ := sup_bound_half hMAs hMMs hW hφ
  obtain ⟨CG, hCG, hG⟩ := hG
  have hc := log4_add_four_pos
  unfold SumPackage
  refine ⟨C₁ + (Real.log 4 + 4) + (2 * CG + 32), A, 16 ^ 12, by positivity, fun N hN => ?_⟩
  obtain ⟨ha, hb, hc'⟩ := package_abc hW hL2 hCG hG hC₁ hsup hN
  exact ⟨model (Q0par N), ha, hb, hc',
    fun n h2n hnN hev hnp => sum_gap hW hS hN h2n hnN hev hnp⟩

/-- The package for differences (`Goldbach.DiffPackage`). -/
theorem diffPackage_of
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) : DiffPackage := by
  obtain ⟨C₁, A, hC₁, hsup⟩ := sup_bound_half hMAs hMMs hW hφ
  obtain ⟨CG, hCG, hG⟩ := hG
  have hc := log4_add_four_pos
  unfold DiffPackage
  refine ⟨C₁ + (Real.log 4 + 4) + (2 * CG + 32), A, 16 ^ 12, by positivity, fun N hN => ?_⟩
  obtain ⟨ha, hb, hc'⟩ := package_abc hW hL2 hCG hG hC₁ hsup hN
  exact ⟨model (Q0par N), ha, hb, hc',
    fun h h4h h2h hev hnp => diff_gap hW hD hN h4h h2h hev hnp⟩

/-! ## Exponent 1/2 -/

/-- **T1, exponent 1/2, from the package.**  The number of even `n ∈ [X, 2X]` that are not a
sum of two primes is `≪ X^(1/2) (log X)^B`. -/
theorem sum_exceptional_half_of_package (hF : FourierSumBound) (hP : SumPackage) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, N₀, hC, hP⟩ := hP
  have hcore : ∀ X : ℕ, max N₀ 2 ≤ 2 * X → ((sumFailures X).card : ℝ) ≤
      256 * C ^ 3 * ((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (Real.log ((2 * X : ℕ) : ℝ)) ^ (2 * B + 1) := by
    intro X hX
    have hN₀ : N₀ ≤ 2 * X := le_trans (le_max_left _ _) hX
    have hX1 : 1 ≤ X := by
      have := le_trans (le_max_right N₀ 2) hX
      omega
    obtain ⟨g, ha, hb, hc, hd⟩ := hP (2 * X) hN₀
    have hNpos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : sumFailures X ⊆ Icc 1 (2 * (2 * X)) := by
      intro n hn
      rw [mem_sumFailures] at hn
      rw [mem_Icc]
      omega
    have hgap : ∀ n ∈ sumFailures X, ((2 * X : ℕ) : ℝ) / 8 ≤
        ‖addCount vM vM (2 * X) n - addCount g g (2 * X) n‖ := by
      intro n hn
      rw [mem_sumFailures] at hn
      obtain ⟨⟨hXn, hn2X⟩, hev, hnp⟩ := hn
      exact hd n (by omega) hn2X hev hnp
    have h := add_card_mul_le hF (sumFailures X) (by positivity) hs ha hgap
    exact package_algebra_x B hNpos h hb hc
  obtain ⟨C', hC', h⟩ := finish_sum (max N₀ 2) (θ := 1 / 2) (A := 2 * B + 1) (by norm_num)
    (by norm_num) (C := 256 * C ^ 3) (by positivity) hcore
  exact ⟨C', 2 * B + 1, hC', h⟩

/-- **T2 in a dyadic window, exponent 1/2, from the package.**  The number of even
`n ∈ [X, 2X]` that are not a difference `q − p` of primes with `q ≤ 4X`
(`Goldbach.diffFailuresAt X`) is `≪ X^(1/2) (log X)^B`. -/
theorem diff_exceptional_half_of_package (hF : FourierDiffBound) (hP : DiffPackage) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, N₀, hC, hP⟩ := hP
  have hcore : ∀ X : ℕ, max N₀ 4 ≤ 4 * X → ((diffFailuresAt X).card : ℝ) ≤
      256 * C ^ 3 * ((4 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (Real.log ((4 * X : ℕ) : ℝ)) ^ (2 * B + 1) := by
    intro X hX
    have hN₀ : N₀ ≤ 4 * X := le_trans (le_max_left _ _) hX
    have hX1 : 1 ≤ X := by
      have := le_trans (le_max_right N₀ 4) hX
      omega
    obtain ⟨g, ha, hb, hc, hd⟩ := hP (4 * X) hN₀
    have hNpos : (0 : ℝ) < ((4 * X : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : diffFailuresAt X ⊆ Icc 1 (4 * X) := by
      intro n hn
      rw [mem_diffFailuresAt] at hn
      rw [mem_Icc]
      omega
    have hgap : ∀ n ∈ diffFailuresAt X, ((4 * X : ℕ) : ℝ) / 8 ≤
        ‖subCount vM vM (4 * X) n - subCount g g (4 * X) n‖ := by
      intro n hn
      rw [mem_diffFailuresAt] at hn
      obtain ⟨⟨hXn, hn2X⟩, hev, hnp⟩ := hn
      exact hd n (by omega) (by omega) hev hnp
    have h := sub_card_mul_le hF (diffFailuresAt X) (by positivity) hs ha hgap
    exact package_algebra_x B hNpos h hb hc
  obtain ⟨C', hC', h⟩ := finish_diffAt (max N₀ 4) (θ := 1 / 2) (A := 2 * B + 1) (by norm_num)
    (by norm_num) (C := 256 * C ^ 3) (by positivity) hcore
  exact ⟨C', 2 * B + 1, hC', h⟩

/-- **T2, exponent 1/2, from the package.**  The number of even `h ≤ X` that are not a
difference `q − p` of primes with `q ≤ Y` is `≪ X^(1/2) (log X)^B`, uniformly in `Y ≥ 4X`
(dyadic decomposition of `[1, X]` into the windows of `DiffPackage`). -/
theorem diff_exceptional_half_of_package_range (hF : FourierDiffBound) (hP : DiffPackage) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, hC, hAt⟩ := diff_exceptional_half_of_package hF hP
  exact ⟨4 * C, B, by positivity, fun X Y hX hXY => dyadic_diff hC.le hAt hX hXY⟩

/-- **T3, exponent 1/2, from the package** (through sums). -/
theorem signed_exceptional_half_of_package (hF : FourierSumBound) (hP : SumPackage) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, hC, h⟩ := sum_exceptional_half_of_package hF hP
  exact ⟨C, B, hC, fun X hX => finish_signed_sum h X (8 * X) hX⟩

/-- **T1, exponent 1/2**, from the interface statements (through `SumPackage`). -/
theorem sum_exceptional_half_of
    (hF : FourierSumBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  sum_exceptional_half_of_package hF (sumPackage_of hMAs hMMs hW hφ hS hL2 hG)

/-- **T2 in a dyadic window, exponent 1/2**, from the interface statements (through
`DiffPackage`). -/
theorem diffAt_exceptional_half_of
    (hF : FourierDiffBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  diff_exceptional_half_of_package hF (diffPackage_of hMAs hMMs hW hφ hD hL2 hG)

/-- **T2, exponent 1/2, bound in `X`**: the number of even `h ≤ X` that are not a difference
of two primes `≤ Y` is `≪ X^(1/2) (log X)^B`, uniformly in `Y ≥ 4X`. -/
theorem diff_exceptional_half_range_of
    (hF : FourierDiffBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B :=
  diff_exceptional_half_of_package_range hF (diffPackage_of hMAs hMMs hW hφ hD hL2 hG)

/-- **T2, exponent 1/2**: even `h ≤ X` that are not a difference of two primes `≤ Y`,
`Y ≥ 4X`, bound in `Y`. -/
theorem diff_exceptional_half_of
    (hF : FourierDiffBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (1/2 : ℝ) * (Real.log Y) ^ B := by
  obtain ⟨C, B, hC, h⟩ := diff_exceptional_half_range_of hF hMAs hMMs hW hφ hD hL2 hG
  refine ⟨C, B, hC, fun X Y hX hXY => (h X Y hX hXY).trans ?_⟩
  exact mono_bound hC.le (by exact_mod_cast hX) (by exact_mod_cast (by omega : X ≤ Y))
    (by norm_num)

/-- **T3, exponent 1/2** (through sums). -/
theorem signed_exceptional_half_of
    (hF : FourierSumBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hS : ModelSumLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, hC, h⟩ := sum_exceptional_half_of hF hMAs hMMs hW hφ hS hL2 hG
  exact ⟨C, B, hC, fun X hX => finish_signed_sum h X (8 * X) hX⟩

/-- **T3, exponent 1/2** (through differences). -/
theorem signed_exceptional_half_of_diff
    (hF : FourierDiffBound)
    (hMAs : ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          (Real.log (2 * q * N)) ^ A)
    (hMMs : ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q →
      1 ≤ N → (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
        C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)))
    (hW : ModelWeightBound) (hφ : TotientLowerBound) (hD : ModelDiffLower) (hL2 : ModelL2Bound)
    (hG : SelbergGLog) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  obtain ⟨C, B, hC, h⟩ := diff_exceptional_half_of hF hMAs hMMs hW hφ hD hL2 hG
  obtain ⟨C', hC', h'⟩ := finish_signed_diff (θ := 1 / 2) (A := B) (by norm_num) hC h
  exact ⟨C', B, hC', h'⟩

end Goldbach
