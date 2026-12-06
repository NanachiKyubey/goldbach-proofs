import Goldbach.DoubleSieve6PiecesTypeI
import Goldbach.DoubleSieve6PiecesStopped
import Batteries.Tactic.OpenPrivate

/-! The stopped component for the rough constant and Type I columns. -/

namespace Goldbach.DS6.Pieces

open Finset
open DS5Pieces (StoppedInterval firstCrossing)
open scoped Classical

noncomputable section

open private phi_eq_cmp least_le from Goldbach.SieveRangePiecesAuxModes

/-- Each sharp restriction lies inside the physical product range. -/
def SharpSupport (I : ℕ → ℝ × ℝ) : Prop :=
  ∀ X, 3 ≤ X → x X / 8 ≤ (I X).1 ∧ (I X).1 ≤ (I X).2 ∧ (I X).2 ≤ 2 * x X

def singleStopTuples (D : Table) (X k : ℕ) : Finset (ℕ × Entry D) :=
  if k ∈ Icc 1 (Y X) then k.divisors ×ˢ univ else ∅

def singleStopData (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k : ℕ) (i : ℕ × Entry D) : StoppedInterval :=
  let entry := D.entries.get i.2
  let h := single_interval g entry.1 (I X) (Y := Y X) (k := k) i.1
  ⟨h.choose, h.choose_spec.choose, min (srLeast X (k / i.1)) (Y X + 1),
    ((((Real.log (x X) / D.scale) * srPhi (cutoff p X) i.1 * entry.2) : ℝ) : ℂ)⟩

theorem singleStopData_budget (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) :
    ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ k : ℕ,
      ∑ i ∈ singleStopTuples D X k, ‖(singleStopData g D p I X k i).weight‖ ≤ x X ^ ε := by
  intro ε hε
  let B := coefficientBudget D * (D.entries.length + 1 : ℝ)
  have hC := coefficientBudget_pos D
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨X₀, hX₀, hC⟩ := DS5Pieces.divisor_log_subpower hB hε 1
  refine ⟨X₀, hX₀, fun X hX k => ?_⟩
  have hX3 := hX₀.trans hX
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX3).le
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hL := (SieveRangePieces.one_le_L hX3).trans' zero_le_one
  have hcost := (div_le_self hl hscale).trans (SieveRangePieces.log_x_le_L hX3)
  by_cases hk : k ∈ Icc 1 (Y X)
  · rw [singleStopTuples, if_pos hk]
    calc
      _ ≤ ((k.divisors ×ˢ (univ : Finset (Entry D))).card : ℝ) * (coefficientBudget D * L X) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro i _
        simp only [singleStopData, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
        calc
          _ ≤ L X * 1 * coefficientBudget D := by
            gcongr
            · exact DS6.Pieces.phi_abs_le _ _
            · exact entry_abs_le D _
          _ = _ := by ring
      _ ≤ B * L X * (k.divisors.card : ℝ) ^ 1 := by
        simp only [B, card_product, card_univ, Fintype.card_fin, Nat.cast_mul, pow_one]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.divisors.card)
          (mul_nonneg (coefficientBudget_pos D).le hL)]
      _ ≤ _ := hC X hX k hk
  · simpa only [singleStopTuples, if_neg hk, sum_empty] using
      Real.rpow_nonneg (show 0 ≤ x X from Nat.cast_nonneg X) ε

private def singleStopCoeff (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (X k s : ℕ) : ℝ :=
  let n := s * k
  if outputTest (I X) n ∧ firstCrossing (cutoff p X) (x X ^ p.r) s then
    (Real.log (x X) / D.scale) * srMu s *
      ∑ d ∈ k.divisors, singleColumn g D n d * srPhi (cutoff p X) d * srPhi s.minFac (k / d)
  else 0

private theorem singleStopped_divisors (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    singleStopped g D p I X n = ∑ k ∈ n.divisors, singleStopCoeff g D p I X k (n / k) := by
  rw [← Nat.sum_divisorsAntidiagonal (fun k s => singleStopCoeff g D p I X k s),
    Nat.sum_divisorsAntidiagonal']
  rw [singleStopped]
  by_cases hOut : outputTest (I X) n
  · rw [if_pos hOut, sum_filter, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)
    by_cases hcross : firstCrossing (cutoff p X) (x X ^ p.r) s
    · simp only [hcross, if_true, singleStopCoeff, hprod, hOut, and_self, mul_assoc]
    · simp [hcross, singleStopCoeff, hprod]
  · rw [if_neg hOut]
    symm
    refine sum_eq_zero fun s hs => ?_
    simp [singleStopCoeff, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs), hOut]

private theorem singleStopData_interval (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (X k s : ℕ) (i : ℕ × Entry D) (hs : s ∈ Icc 1 (Y X)) :
    ((singleStopData g D p I X k i).lo < s ∧ s ≤ (singleStopData g D p I X k i).hi) ↔
      (outputTest (I X) (s * k : ℕ) ∧ singleTest g (D.entries.get i.2).1 (s * k : ℕ) i.1) :=
  ((single_interval g (D.entries.get i.2).1 (I X) (Y := Y X)
    (k := k) i.1).choose_spec.choose_spec.2.2 s hs).symm

private theorem singleStopData_support (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) {X : ℕ} (hX : 3 ≤ X) :
    ∀ k s i, i ∈ singleStopTuples D X k → (singleStopData g D p I X k i).lo < s →
      s ≤ (singleStopData g D p I X k i).hi →
      k ∈ Icc 1 (Y X) ∧ x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X := by
  intro k s i hi hlo hhi
  have hk : k ∈ Icc 1 (Y X) := by
    by_contra h
    simp [singleStopTuples, h] at hi
  have hs : s ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by omega,
    hhi.trans (single_interval g (D.entries.get i.2).1 (I X) (Y := Y X)
      (k := k) i.1).choose_spec.choose_spec.2.1⟩
  have hout := ((singleStopData_interval g D p I X k s i hs).mp ⟨hlo, hhi⟩).1
  have htop : (s * k : ℕ) ≤ Y X := by
    have h : ((s * k : ℕ) : ℝ) ≤ Y X := by simpa [Y, x] using hout.2.2.trans (hI X hX).2.2
    exact_mod_cast h
  exact ⟨hk, by rw [mul_comm]; exact (hI X hX).1.trans_lt hout.2.1, by rwa [mul_comm]⟩

private theorem singleStopCoeff_interval (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) {X k s : ℕ} (hk : k ∈ Icc 1 (Y X)) (hs : s ∈ Icc 1 (Y X)) :
    (singleStopCoeff g D p I X k s : ℂ) =
      stoppedCoeff p (singleStopTuples D) (singleStopData g D p I) X k s := by
  have hsmin : s.minFac ≤ Y X + 1 :=
    (Nat.minFac_le (mem_Icc.mp hs).1).trans ((mem_Icc.mp hs).2.trans (Nat.le_succ _))
  have hsleast : leastBound X s = s.minFac := min_eq_left hsmin
  rw [stoppedCoeff, singleStopTuples, if_pos hk, sum_product]
  by_cases hcross : firstCrossing (cutoff p X) (x X ^ p.r) s
  · simp only [stopShort, cutoff] at hcross ⊢
    rw [if_pos ⟨hs, hcross⟩]
    by_cases hout : outputTest (I X) (s * k : ℕ)
    · simp only [singleStopCoeff, cutoff, hout, hcross, and_self, if_true, Complex.ofReal_mul,
        Complex.ofReal_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun d hd => ?_
      have hquot0 : 1 ≤ k / d := Nat.div_pos
        (Nat.le_of_dvd (mem_Icc.mp hk).1 (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (mem_Icc.mp hk).1)
      have hquotY : k / d ≤ Y X := (Nat.div_le_self _ _).trans (mem_Icc.mp hk).2
      have hleast : srLeast X (k / d) ≤ Y X + 1 := least_le hquot0 hquotY
      rw [phi_eq_cmp hquot0 hsmin, singleColumn_eq_entries]
      simp only [Complex.ofReal_sum, sum_mul, mul_sum]
      refine sum_congr (rfl : (univ : Finset (Entry D)) = univ) fun i _ => ?_
      have hi := singleStopData_interval g D p I X k s (d, i) hs
      have he :
          ((singleStopData g D p I X k (d, i)).lo < s ∧ s ≤ (singleStopData g D p I X k (d, i)).hi ∧
            leastBound X s ≤ (singleStopData g D p I X k (d, i)).least) ↔
              singleTest g (D.entries.get i).1 (s * k : ℕ) d ∧ s.minFac ≤ srLeast X (k / d) := by
        rw [← and_assoc, hi, hsleast]
        simp only [singleStopData, min_eq_left hleast, hout, true_and]
      simp only [he]
      by_cases hi' : singleTest g (D.entries.get i).1 (s * k : ℕ) d <;>
        by_cases hL : s.minFac ≤ srLeast X (k / d) <;>
        simp only [singleStopData, hi', hL, and_self, and_false, false_and, if_false, if_true,
          mul_zero, zero_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_div, cutoff]
      ring
    · have hzero (d : ℕ) (i : Entry D) : ¬
          ((singleStopData g D p I X k (d, i)).lo < s ∧
            s ≤ (singleStopData g D p I X k (d, i)).hi ∧
            leastBound X s ≤ (singleStopData g D p I X k (d, i)).least) :=
        fun h => hout ((singleStopData_interval g D p I X k s (d, i) hs).mp ⟨h.1, h.2.1⟩).1
      simp only [singleStopCoeff, hout, false_and, if_false, Complex.ofReal_zero,
        hzero, sum_const_zero, zero_mul]
  · have hc : ¬ (s ∈ Icc 1 (Y X) ∧ firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s) :=
      fun h => hcross h.2
    simp only [singleStopCoeff, hcross, and_false, if_false, Complex.ofReal_zero,
      stopShort, if_neg hc, mul_zero]

theorem singleStopped_fourier (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) {X : ℕ} (hX : 3 ≤ X) (α : ℝ) :
    dsWhat (singleStopped g D p I) X α =
      ∑ b ∈ stoppedBoxes p X, stoppedRectangles p (singleStopTuples D) (singleStopData g D p I) X b α := by
  have hpoint : dsWhat (singleStopped g D p I) X =
      dsWhat (fun _ n => ∑ k ∈ n.divisors, singleStopCoeff g D p I X k (n / k)) X := by
    unfold dsWhat dsWC
    congr 1
    exact funext (fun n => congrArg Complex.ofReal (singleStopped_divisors g D p I X n))
  rw [hpoint]
  apply stopped_fourier p (singleStopTuples D) (singleStopData g D p I)
  · exact fun k s i hi hlo hhi _ => singleStopData_support g D p I hI hX k s i hi hlo hhi
  · exact fun k hk s hs _ => singleStopCoeff_interval g D p I hk hs

theorem singleStopped_modes (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) :
    Modes (stoppedRectangles p (singleStopTuples D) (singleStopData g D p I)) (stoppedBoxes p) p :=
  stoppedRectangles_modes p _ _ (fun _ _ _ _ => min_le_right _ _) (singleStopData_budget g D hD p I)

end

end Goldbach.DS6.Pieces
