import GBLinnikSelbergQuarterIntegral
import GBLinnikSelbergLogGoodHeight

open Complex
noncomputable section
namespace GBLinnikSelbergHorizontalGrowth
open GBLinnikMajorAnalyticRowsRepeated GBLinnikSelbergLogGoodHeight
open GBLinnikSelbergQuarterIntegral

lemma gap_range {q : ℕ} [NeZero q] {c : ℝ} (hc : 0≤c) (t : ℝ) :
    0<gap q c t ∧ gap q c t≤1 := by
  have h := rowBudget_nonneg (q:=q) t
  unfold gap
  have hP : 0<5*(rowBudget q t+c+1) := by linarith
  exact ⟨by positivity, (div_le_one hP).mpr (by linarith)⟩

theorem exists_linear {q : ℕ} [NeZero q] {c D : ℝ} (hc : 0≤c) (hD : 0≤D) :
    ∃ A : ℝ, 0≤A ∧ ∀ t : ℝ,
      (3/gap q c t)*(rowBudget q t+c)+D ≤ A*(1+|t|) := by
  let L := Real.log q+c+6
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by linarith
  have hL : 2≤L := by unfold L; linarith [Real.log_nonneg hq]
  refine ⟨30*L^2+D,by positivity,?_⟩
  intro t
  let B := rowBudget q t+c
  have hB : 0≤B := add_nonneg (rowBudget_nonneg _) hc
  have hB1 : B+1 ≤ L*(1+Real.sqrt |t|) := by
    unfold B rowBudget L
    rw [Real.log_mul hq0.ne' (by positivity)]
    have hx := log_add_four_le t
    have hr := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg |t|)
    dsimp [L] at hr
    nlinarith only [hx,hr]
  have hs : (1+Real.sqrt |t|)^2 ≤ 2*(1+|t|) := by
    nlinarith [Real.sq_sqrt (abs_nonneg t),sq_nonneg (Real.sqrt |t|-1)]
  have hBd : (B+1)*B ≤ L^2*(2*(1+|t|)) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0≤B+1) hB1 2
    rw [mul_pow] at h1
    exact (by nlinarith [hB] : (B+1)*B≤(B+1)^2).trans
      (h1.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))
  have hqgap : 3/gap q c t = 15*(B+1) := by
    unfold gap B
    rw [div_div_eq_mul_div,div_one]
    ring
  rw [hqgap]
  change 15*(B+1)*B+D ≤ _
  have hBd' := mul_le_mul_of_nonneg_left hBd (by norm_num : (0:ℝ)≤15)
  nlinarith only [hBd',mul_nonneg hD (abs_nonneg t)]
end GBLinnikSelbergHorizontalGrowth
#print axioms GBLinnikSelbergHorizontalGrowth.exists_linear
