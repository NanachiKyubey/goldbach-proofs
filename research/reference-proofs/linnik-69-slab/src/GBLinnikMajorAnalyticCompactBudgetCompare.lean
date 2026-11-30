import GBLinnikMajorAnalyticCompactL2

namespace GBLinnikMajorAnalyticCompactBudgetCompare
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticPoissonActual (D)
open GBLinnikMajorAnalyticCompactL2 (vert)
noncomputable section

lemma pref_le_two : pref ≤ 2 := by
  have hp0 := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have h4 : Real.pi≤4 := le_of_lt Real.pi_lt_four
  have hS : √Real.pi≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hS' : √(√Real.pi)≤3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hP : (2/Real.pi)^(3/4:ℝ)≤1 := by
    have hD : 2/Real.pi≤1 := (div_le_iff₀ hp0).2 (by linarith)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hD (show 0≤(3/4:ℝ) by norm_num)
  have hF : 4/(2*Real.pi)≤2/3 := (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold pref
  have h1 : 4/(2*Real.pi)*√(√Real.pi) ≤ (2/3)*(3/2:ℝ) :=
    mul_le_mul hF hS' (by positivity) (by norm_num)
  have h2 := mul_le_mul h1 (show 1+(2/Real.pi)^(3/4:ℝ)≤2 by linarith)
      (show 0≤1+(2/Real.pi)^(3/4:ℝ) by positivity) (show 0≤(2/3:ℝ)*(3/2) by norm_num)
  norm_num at h2
  exact h2

/-- Comparison with a strict lower bound for the manuscript's major vertical
budget. Its dropped nonnegative A term and true Fourier mass only add slack.
Condition qU≤Y is just a geometric scale bound, separate from the analysis. -/
theorem vert_major_budget {N q : ℕ} [NeZero q] {U Y : ℝ} (hN : 0<N)
    (hU : 60≤U) (hYU : (q:ℝ)*U≤Y) :
    vert N q U ≤
      (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log Y+5))*√U*(paramN N)^(-(1/4:ℝ)) := by
  have hU0 : 0<U := by linarith
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hqu : 0<(q:ℝ)*U := by positivity
  have hY : 1≤Y := le_trans (by nlinarith only [hU,hq,mul_nonneg (show (0:ℝ)≤q-1 by linarith) hU0.le]) hYU
  have hy := Real.log_nonneg hY
  have hD := GBLinnikMajorAnalyticPoissonActual.six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  have hD' : D q U 0 ≤ Real.log Y+2 := by
    have h := Real.log_le_log hqu hYU
    unfold D
    linarith
  have hF : 6 ≤ 6*(4*√(2:ℝ))/Real.pi := by
    have hS : 1≤√(2:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  have ha : (21/2)*pref*D q U 0*2.088 ≤ (21/2)*2*(Real.log Y+2)*2.088 := by
    have h1 := mul_le_mul_of_nonneg_left pref_le_two (show 0≤(21/2:ℝ) by norm_num)
    have h2 := mul_le_mul h1 hD' (show 0≤D q U 0 by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (by norm_num)
  have hb : (21/2)*2*(Real.log Y+2)*2.088 ≤ 6*(15*(Real.log Y+5)) := by linarith
  have hc := mul_le_mul_of_nonneg_right hF (show 0≤15*(Real.log Y+5) by linarith)
  have hL : 0≤(paramN N)^(-(1/4:ℝ))*√U := by unfold paramN; positivity
  have ht := mul_le_mul_of_nonneg_right (ha.trans (hb.trans hc)) hL
  unfold vert
  convert ht using 1 <;> ring

end
end GBLinnikMajorAnalyticCompactBudgetCompare
#print axioms GBLinnikMajorAnalyticCompactBudgetCompare.vert_major_budget
