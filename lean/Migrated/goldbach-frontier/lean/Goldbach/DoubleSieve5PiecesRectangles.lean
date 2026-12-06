import Goldbach.DoubleSieve5PiecesSeparation

/-! Group the separated stopped tests on common dyads in the row engine's `Piece` format. -/

namespace Goldbach.DS5Pieces
open Finset
open scoped Classical
noncomputable section

/-- Tuple-specific output interval, roughness bound and long coefficient. -/
structure StoppedInterval where
  lo : ℕ
  hi : ℕ
  least : ℕ
  weight : ℂ

def stoppedRectangle {ι : Type*} (M N : ℕ) (tuples : ℕ → Finset ι)
    (data : ℕ → ι → StoppedInterval) (least : ℕ → ℕ) (short : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ k ∈ J_N M, ∑ s ∈ J_N N,
    (∑ t ∈ tuples k, if (data k t).lo < s ∧ s ≤ (data k t).hi ∧ least s ≤ (data k t).least
      then (data k t).weight else 0) * short s * e ((k : ℝ) * s * α)

private def stoppedLong {ι : Type*} (X N : ℕ) (tuples : ℕ → Finset ι)
    (data : ℕ → ι → StoppedInterval) (h j k : ℕ) : ℂ :=
  ∑ t ∈ tuples k, (data k t).weight * windowMode N (data k t).lo (data k t).hi j *
    srPhase X h (data k t).least

private def stoppedShort (X N : ℕ) (least : ℕ → ℕ) (h j s : ℕ) : ℂ :=
  windowPhase N j s * (starRingEnd ℂ) (srPhase X h (least s))

private theorem norm_stoppedShort (X N : ℕ) (least : ℕ → ℕ) (h j s : ℕ) :
    ‖stoppedShort X N least h j s‖ = 1 := by
  simp [stoppedShort, windowPhase, srPhase, Exc.norm_e]

private def stoppedPiece {ι : Type*} (X M N : ℕ) (tuples : ℕ → Finset ι)
    (data : ℕ → ι → StoppedInterval) (least : ℕ → ℕ) (short : ℕ → ℂ) (h : ℕ) : Piece where
  M := M
  N := N
  a j k := if k ∈ J_N M ∧ j < U_N N
    then stoppedLong X N tuples data h j k / (modeWeight N j : ℂ) else 0
  b j s := if s ∈ J_N N then short s * stoppedShort X N least h j s else 0

private theorem stoppedLong_expansion {ι : Type*} {X N k s : ℕ} (hX : 3 ≤ X)
    (tuples : ℕ → Finset ι) (data : ℕ → ι → StoppedInterval) (least : ℕ → ℕ)
    (hs : s ≤ 2 * N) (hr : least s ≤ Y X + 1) (hq : ∀ t ∈ tuples k, (data k t).least ≤ Y X + 1) :
    (∑ t ∈ tuples k, if (data k t).lo < s ∧ s ≤ (data k t).hi ∧ least s ≤ (data k t).least
      then (data k t).weight else 0) =
    ∑ h ∈ range (srCmpMod X), ∑ j ∈ range (U_N N),
      srCmpCoeff X h * (stoppedLong X N tuples data h j k * stoppedShort X N least h j s) := by
  calc
    _ = ∑ t ∈ tuples k, (data k t).weight *
        (∑ j ∈ range (U_N N), ∑ h ∈ range (srCmpMod X),
          (windowMode N (data k t).lo (data k t).hi j * srPhase X h (data k t).least) *
          stoppedShort X N least h j s * srCmpCoeff X h) := by
        refine sum_congr rfl fun t ht => ?_
        simp only [stoppedShort]
        rw [← window_compare_expansion hX hs (hq t ht) hr]
        split_ifs <;> simp
    _ = _ := by
      calc
        _ = ∑ j ∈ range (U_N N), ∑ h ∈ range (srCmpMod X), ∑ t ∈ tuples k,
            (data k t).weight * ((windowMode N (data k t).lo (data k t).hi j *
              srPhase X h (data k t).least) * stoppedShort X N least h j s * srCmpCoeff X h) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
          simp only [stoppedLong, sum_mul, mul_sum]
          refine sum_congr rfl fun t _ => ?_
          ring

private theorem stoppedPiece_expand {ι : Type*} (X M N : ℕ) (tuples : ℕ → Finset ι)
    (data : ℕ → ι → StoppedInterval) (least : ℕ → ℕ) (short : ℕ → ℂ) (h : ℕ) (α : ℝ) :
    (stoppedPiece X M N tuples data least short h).val α =
      ∑ k ∈ J_N M, ∑ s ∈ J_N N, ∑ j ∈ range (U_N N),
        (stoppedLong X N tuples data h j k * stoppedShort X N least h j s) *
          short s * e ((k : ℝ) * s * α) := by
  change (∑ j ∈ range (U_N N), (modeWeight N j : ℂ) *
    ∑ k ∈ J_N M, ∑ s ∈ J_N N,
      (stoppedPiece X M N tuples data least short h).a j k *
      (stoppedPiece X M N tuples data least short h).b j s * e ((k : ℝ) * s * α)) = _
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  refine sum_congr rfl fun j hj => ?_
  have hm := Complex.ofReal_ne_zero.mpr (modeWeight_pos (mem_range.mp hj)).ne'
  simp only [stoppedPiece, hk, mem_range.mp hj, hs, and_self, if_true]
  field_simp [hm]

/-- Factorizations of the same long index are summed inside the long coefficient.
Only the common interval and comparison frequencies enter the resulting pieces. -/
theorem stoppedRectangle_piece_modes {ι : Type*} {X M N : ℕ} (hX : 3 ≤ X) (hN : N ≤ Y X)
    (tuples : ℕ → Finset ι) (data : ℕ → ι → StoppedInterval) (least : ℕ → ℕ) (short : ℕ → ℂ)
    {E : ℝ} (hE : 12 * L X ≤ E)
    (hq : ∀ k ∈ J_N M, ∀ t ∈ tuples k, (data k t).least ≤ Y X + 1)
    (hr : ∀ s ∈ J_N N, least s ≤ Y X + 1)
    (hA : ∀ k ∈ J_N M, 2 * ∑ t ∈ tuples k, ‖(data k t).weight‖ ≤ E)
    (hB : ∀ s ∈ J_N N, ‖short s‖ ≤ E) :
    ∃ (c : Fin (srCmpMod X) → ℂ) (T : Fin (srCmpMod X) → Piece),
      (∀ α : ℝ, stoppedRectangle M N tuples data least short α = ∑ i, c i * (T i).val α) ∧
      (∀ i, (T i).M = M ∧ (T i).N = N ∧
        ∀ u v : ℕ, ‖(T i).a u v‖ ≤ E ∧ ‖(T i).b u v‖ ≤ E) ∧
      (∑ i, ‖c i‖) ≤ E ∧ ∑ j ∈ range (U_N N), modeWeight N j ≤ E := by
  let c : ℕ → ℂ := srCmpCoeff X
  let T : ℕ → Piece := stoppedPiece X M N tuples data least short
  have hE0 : 0 ≤ E := (show 0 ≤ 12 * L X by linarith [SieveRangePieces.one_le_L hX]).trans hE
  refine ⟨fun i => c i, fun i => T i, ?_, ?_, ?_, (windowMode_mass hX hN).trans hE⟩
  · intro α
    rw [Fin.sum_univ_eq_sum_range (fun h => c h * (T h).val α)]
    unfold stoppedRectangle
    symm
    calc
      _ = ∑ h ∈ range (srCmpMod X), ∑ k ∈ J_N M, ∑ s ∈ J_N N, ∑ j ∈ range (U_N N),
          c h * ((stoppedLong X N tuples data h j k * stoppedShort X N least h j s) *
            short s * e ((k : ℝ) * s * α)) := by
            simp only [T, stoppedPiece_expand, mul_sum]
      _ = ∑ k ∈ J_N M, ∑ s ∈ J_N N, ∑ h ∈ range (srCmpMod X), ∑ j ∈ range (U_N N),
          c h * ((stoppedLong X N tuples data h j k * stoppedShort X N least h j s) *
            short s * e ((k : ℝ) * s * α)) := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
        rw [stoppedLong_expansion hX tuples data least (mem_Ico.mp hs).2.le (hr s hs) (hq k hk)]
        simp only [sum_mul]
        refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
        dsimp only [c]
        ring
  · intro h
    refine ⟨rfl, rfl, fun j n => ⟨?_, ?_⟩⟩
    · by_cases hjn : n ∈ J_N M ∧ j < U_N N
      · have hw := modeWeight_pos hjn.2
        change ‖if n ∈ J_N M ∧ j < U_N N
          then stoppedLong X N tuples data h j n / (modeWeight N j : ℂ) else 0‖ ≤ E
        rw [if_pos hjn, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_le_iff₀ hw]
        calc
          _ ≤ ∑ t ∈ tuples n, ‖(data n t).weight‖ * (2 * modeWeight N j) := by
            apply norm_sum_le_of_le
            intro t _
            rw [norm_mul, norm_mul, srPhase, Exc.norm_e, mul_one]
            exact mul_le_mul_of_nonneg_left (windowMode_bound hjn.2) (norm_nonneg _)
          _ = (2 * ∑ t ∈ tuples n, ‖(data n t).weight‖) * modeWeight N j := by
            rw [← sum_mul]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hA n hjn.1) hw.le
      · simpa [T, stoppedPiece, if_neg hjn] using hE0
    · by_cases hn : n ∈ J_N N
      · simpa [T, stoppedPiece, hn, norm_mul, norm_stoppedShort] using hB n hn
      · simpa [T, stoppedPiece, hn] using hE0
  · rw [Fin.sum_univ_eq_sum_range (fun h => ‖c h‖)]
    exact (comparisonMode_mass hX).trans hE

end
end Goldbach.DS5Pieces
