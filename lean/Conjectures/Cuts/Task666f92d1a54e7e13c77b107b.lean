import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem Conjectures.Cuts.Task666f92d1a54e7e13c77b107b :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → x2 ≤ (1000 : ℕ) → (0 : ℕ) < x3 →
      (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤
          (↑x10.card : ℝ) * (↑x11.card : ℝ) *
            Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  classical
  refine ⟨11, by norm_num, ?_⟩
  intro m n M hm hm1000 hn hbool hrank
  let i0 : Fin m := ⟨0, hm⟩
  let A : Finset (Fin m) := {i0}
  let B0 : Finset (Fin n) := Finset.univ.filter (fun j => M i0 j = (0 : ℝ))
  let B1 : Finset (Fin n) := Finset.univ.filter (fun j => M i0 j = (1 : ℝ))
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ B0 ∪ B1 := by
    intro j _
    rcases hbool i0 j with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
  have hsum : n ≤ B0.card + B1.card := by
    have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le B0 B1)
    simpa only [Finset.card_univ, Fintype.card_fin] using hc
  have hrank1 : (1 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hrank
  have hrpow1 : (1 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.one_le_rpow hrank1 (by norm_num)
  have hexp : (2048 : ℝ) ≤ Real.rpow (2 : ℝ) (11 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have h11 : (11 : ℝ) ≤ 11 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by linarith
    have h2 : Real.rpow (2 : ℝ) (11 : ℝ) = (2048 : ℝ) := by
      change (2 : ℝ) ^ ((11 : ℕ) : ℝ) = (2048 : ℝ)
      rw [Real.rpow_natCast]
      norm_num
    rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h11
  have hmR : (m : ℝ) ≤ 1000 := by exact_mod_cast hm1000
  have hfinish : ∀ (B : Finset (Fin n)) (v : ℝ),
      (∀ j ∈ B, M i0 j = v) → n ≤ 2 * B.card →
      ∃ (x10 : Finset (Fin m)) (x11 : Finset (Fin n)) (x12 : ℝ),
        (∀ x13 ∈ x10, ∀ x15 ∈ x11, M x13 x15 = x12) ∧
        (↑m : ℝ) * (↑n : ℝ) ≤
          (↑x10.card : ℝ) * (↑x11.card : ℝ) *
            Real.rpow (2 : ℝ) (11 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro B v hBv hBn
    refine ⟨A, B, v, ?_, ?_⟩
    · intro i hi j hj
      have hi0 : i = i0 := Finset.mem_singleton.mp hi
      rw [hi0]
      exact hBv j hj
    · have hBnR : (n : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBn
      have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hAcard : (A.card : ℝ) = 1 := by simp [A]
      rw [hAcard, one_mul]
      calc
        (m : ℝ) * (n : ℝ) ≤ 1000 * (2 * (B.card : ℝ)) :=
          mul_le_mul hmR hBnR (Nat.cast_nonneg _) (by norm_num)
        _ ≤ (B.card : ℝ) * 2048 := by linarith
        _ ≤ (B.card : ℝ) * Real.rpow (2 : ℝ) (11 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp hBnn
  by_cases hle : B1.card ≤ B0.card
  · exact hfinish B0 0 (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
  · exact hfinish B1 1 (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
