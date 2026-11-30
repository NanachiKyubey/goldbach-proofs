import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset

-- child 1 zh: 给定每位至少有两个数字的数字盒和任意有限目标集，每位可选两个原有数字，使 Fourier 配对模除以词数后至少保持原值。
-- child 1 en: For any finite target set, select two digits at each position so the Fourier pairing magnitude per word is at least that of the original box.
-- child 2 zh: 对每位恰有两个可选数字的任意 k 位盒及任意有限偶数哥德巴赫例外集，配对模除以二的 k 次幂后有一致的幂节省，常数只依赖进制。
-- child 2 en: For boxes with exactly two digits per position and finite sets of even Goldbach exceptions, the pairing per word has a power saving uniform in the box at each fixed base.

theorem Conjectures.Cuts.Cut69c672d5f88a9c09bf4675d9
    (hSelect :
      let e := fun (m : ℕ) (t : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ))
      let F := fun (b k : ℕ) (D : ℕ → Finset ℕ) (R : Finset ℕ) =>
        ∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, e (d * b ^ (i : ℕ)) t) *
          star (∑ n ∈ R, e n t)
      ∀ b k : ℕ, 2 ≤ b → ∀ D : ℕ → Finset ℕ,
        (∀ i < k, D i ⊆ range b ∧ 2 ≤ (D i).card) → ∀ R : Finset ℕ,
        ∃ A : ℕ → Finset ℕ, (∀ i < k, A i ⊆ D i ∧ (A i).card = 2) ∧
          (2 : ℝ)^k * ‖F b k D R‖ ≤
            ((∏ i : Fin k, (D i).card : ℕ) : ℝ) * ‖F b k A R‖)
    (hTwo :
      let e := fun (m : ℕ) (t : ℝ) => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ))
      let F := fun (b k : ℕ) (D : ℕ → Finset ℕ) (R : Finset ℕ) =>
        ∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, e (d * b ^ (i : ℕ)) t) *
          star (∑ n ∈ R, e n t)
      ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
        ∀ (k : ℕ) (A : ℕ → Finset ℕ), (∀ i < k, A i ⊆ range b ∧ (A i).card = 2) →
        ∀ R : Finset ℕ, (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) →
          ‖F b k A R‖ ≤ C * (2 : ℝ)^k / ((2 : ℝ)^k)^δ) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4)) := by
  classical
  intro e b hb
  obtain ⟨δ, C, hδ, hδlt, hC, hBinary⟩ := hTwo b hb
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogB : 0 < Real.log b := Real.log_pos (by linarith)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α := δ * Real.log 2 / Real.log b
  have hα : 0 < α := div_pos (mul_pos hδ hlogTwo) hlogB
  have hαlt : α < 1 := by
    apply (div_lt_one hlogB).2
    exact (mul_lt_of_lt_one_left hlogTwo hδlt).trans_le (Real.log_le_log (by norm_num) hbR)
  refine ⟨α, C, hα, hαlt, hC, ?_⟩
  intro k D hD R hR
  let F := fun (A : ℕ → Finset ℕ) =>
    ∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ A i, e (d * b ^ (i : ℕ)) t) *
      star (∑ n ∈ R, e n t)
  let M : ℝ := ((∏ i : Fin k, (D i).card : ℕ) : ℝ)
  let Z : ℝ := (2 : ℝ)^k
  obtain ⟨A, hA, hThin⟩ := hSelect b k hb D hD R
  change Z * ‖F D‖ ≤ M * ‖F A‖ at hThin
  have hA' : ∀ i < k, A i ⊆ range b ∧ (A i).card = 2 := fun i hi =>
    ⟨(hA i hi).1.trans (hD i hi).1, (hA i hi).2⟩
  have hPair : ‖F A‖ ≤ C * Z / Z^δ := hBinary k A hA' R hR
  have hM : 0 < M := by
    change 0 < ((∏ i : Fin k, (D i).card : ℕ) : ℝ)
    exact_mod_cast (Finset.prod_pos fun (i : Fin k) _ =>
      (show 0 < (D i).card from by have := (hD i i.isLt).2; omega))
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hSize : M ≤ (b : ℝ)^k := by
    have h : (∏ i : Fin k, (D i).card) ≤ ∏ _i : Fin k, b :=
      Finset.prod_le_prod fun i _ => (card_le_card (hD i i.isLt).1).trans_eq (card_range b)
    simp only [prod_const, card_univ, Fintype.card_fin] at h
    dsimp only [M]
    exact_mod_cast h
  have hScale : ((b : ℝ)^k)^α = Z^δ := by
    dsimp only [Z]
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_pow, Real.log_pow]
    congr 1
    dsimp only [α]
    field_simp [hlogB.ne']
  have hSave : M^α ≤ Z^δ := (Real.rpow_le_rpow hM.le hSize hα.le).trans_eq hScale
  change ‖F D‖ ≤ C * (1 + M)^(1 - α)
  have hScaled : Z * ‖F D‖ ≤ Z * (C * M / Z^δ) := calc
    _ ≤ M * ‖F A‖ := hThin
    _ ≤ M * (C * Z / Z^δ) := mul_le_mul_of_nonneg_left hPair hM.le
    _ = _ := by ring
  calc
    ‖F D‖ ≤ C * M / Z^δ := (mul_le_mul_iff_right₀ hZ).mp hScaled
    _ ≤ C * M / M^α :=
      div_le_div_of_nonneg_left (mul_pos hC hM).le (Real.rpow_pos_of_pos hM _) hSave
    _ = C * M^(1 - α) := by rw [Real.rpow_sub hM, Real.rpow_one]; ring
    _ ≤ C * (1 + M)^(1 - α) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hM.le (by linarith) (sub_nonneg.mpr hαlt.le)) hC.le
