import Goldbach.SemiprimeArithmetic
import Goldbach.SieveRangePiecesAuxModes

/-! A single product-interval expansion for each semiprime rectangle. -/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section

def rectanglePiece (X : ℕ) (γ : ℝ) (b : ℕ × ℕ) (cut : ℕ → ℕ → ℂ) : Piece where
  M := b.1
  N := b.2
  a j q := if q ∈ J_N b.1 ∧ j < U_N b.2 ∧ (q.Prime ∧ q ≤ X) then
    (Real.log q : ℂ) * (cut q j / (modeWeight b.2 j : ℂ)) else 0
  b j s := if s ∈ J_N b.2 ∧ j < U_N b.2 ∧ (s ∈ spShort X γ ∧ s ≤ X) then
    (Real.log s : ℂ) * e ((j : ℝ) * s / U_N b.2) else 0

lemma mode_pos (N j : ℕ) (hj : j < U_N N) : 0 < modeWeight N j := by
  have hj' : (j : ℝ) ≤ (U_N N : ℝ) := Nat.cast_le.mpr hj.le
  unfold modeWeight
  exact div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
    (le_min (Nat.cast_nonneg j) (sub_nonneg.mpr hj')))

private lemma rectangle_expansion {X : ℕ} {γ : ℝ} {b : ℕ × ℕ} (hM : 1 ≤ b.1)
    {cut : ℕ → ℕ → ℂ} (hcut : srCutOK X b.2 cut) (α : ℝ) :
    spRect X γ b α = (rectanglePiece X γ b cut).val α := by
  symm
  change (∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) *
    ∑ q ∈ J_N b.1, ∑ s ∈ J_N b.2,
      (rectanglePiece X γ b cut).a j q * (rectanglePiece X γ b cut).b j s *
        e ((q : ℝ) * s * α)) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases hq' : q.Prime ∧ q ≤ X
  · by_cases hs' : s ∈ spShort X γ ∧ s ≤ X
    · have hsp := (mem_short.mp hs'.1).1.pos
      have hproduct : (s ∈ spShort X γ ∧ q ∈ spSlice X s) ↔ q * s ∈ srI X := by
        simp [mem_slice hsp, hs'.1, hq'.1, Nat.mul_comm s q]
      calc
        _ = ∑ j ∈ range (U_N b.2), ((Real.log q : ℂ) * Real.log s * e ((q : ℝ) * s * α)) *
            (cut q j * e ((j : ℝ) * s / U_N b.2)) := by
          refine sum_congr rfl fun j hj => ?_
          have hw : (modeWeight b.2 j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mode_pos _ _ (mem_range.mp hj)).ne'
          simp only [rectanglePiece, hq, hs, mem_range.mp hj, hq', hs', and_self, if_true]
          field_simp [hw]
        _ = _ := by
          rw [← mul_sum, ← hcut.2 q (hM.trans (mem_Ico.mp hq).1) s hs]
          by_cases h : q * s ∈ srI X
          · simp [h, hproduct.mpr h, Complex.ofReal_mul]
          · have hn : ¬ (s ∈ spShort X γ ∧ q ∈ spSlice X s) := fun h' => h (hproduct.mp h')
            rw [if_neg h, if_neg hn, mul_zero]
    · have hn : ¬ (s ∈ spShort X γ ∧ q ∈ spSlice X s) :=
        fun h => hs' ⟨h.1, (pair_bounds h.1 h.2).1⟩
      simp [rectanglePiece, hn, hs']
  · have hn : ¬ (s ∈ spShort X γ ∧ q ∈ spSlice X s) :=
      fun h => hq' ⟨((mem_slice (mem_short.mp h.1).1.pos).mp h.2).1, (pair_bounds h.1 h.2).2⟩
    simp [rectanglePiece, hn, hq']

theorem rectangle_modes {X : ℕ} {γ : ℝ} {b : ℕ × ℕ} (hX : 3 ≤ X) (hM : 1 ≤ b.1) (hN : 1 ≤ b.2) :
    ∃ cut : ℕ → ℕ → ℂ,
      (∀ α, spRect X γ b α = (rectanglePiece X γ b cut).val α) ∧
      (∀ j u : ℕ, ‖(rectanglePiece X γ b cut).a j u‖ ≤ 2 * L X ∧
        ‖(rectanglePiece X γ b cut).b j u‖ ≤ L X) ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ 6 * (1 + Real.log (U_N b.2)) := by
  obtain ⟨cut, hcut⟩ := sr_product_modes_of X b.2 hN
  obtain ⟨_, _, _, hweights⟩ := ps_cutoff_modes_of ps_interval_geom_of 0 b.2 hN
  refine ⟨cut, rectangle_expansion hM hcut, fun j u => ⟨?_, ?_⟩, hweights⟩
  · simp only [rectanglePiece]
    split_ifs with h
    · have hlog : Real.log (u : ℝ) ≤ L X := (Real.log_le_log (Nat.cast_pos.mpr h.2.2.1.pos)
        (Nat.cast_le.mpr h.2.2.2)).trans (SieveRangePieces.log_x_le_L hX)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _),
        Complex.norm_of_nonneg (mode_pos _ _ h.2.1).le]
      have hbound := (div_le_iff₀ (mode_pos b.2 j h.2.1)).mpr
        (hcut.1 u j (hM.trans (mem_Ico.mp h.1).1) h.2.1)
      calc
        _ ≤ L X * 2 := mul_le_mul hlog hbound (div_nonneg (norm_nonneg _) (mode_pos _ _ h.2.1).le)
          (zero_le_one.trans (SieveRangePieces.one_le_L hX))
        _ = _ := mul_comm _ _
    · simp only [norm_zero]
      linarith only [SieveRangePieces.one_le_L hX]
  · simp only [rectanglePiece]
    split_ifs with h
    · rw [norm_mul, Exc.norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
      exact (Real.log_le_log (Nat.cast_pos.mpr (mem_short.mp h.2.2.1).1.pos)
        (Nat.cast_le.mpr h.2.2.2)).trans (SieveRangePieces.log_x_le_L hX)
    · rw [norm_zero]
      exact zero_le_one.trans (SieveRangePieces.one_le_L hX)

end

end Goldbach.Semiprime
