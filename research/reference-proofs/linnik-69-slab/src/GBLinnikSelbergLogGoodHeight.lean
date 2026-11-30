import GBLinnikMajorAnalyticContourHeights
import GBLinnikMajorAnalyticRowsRepeated

open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace GBLinnikSelbergLogGoodHeight
open GBLinnikMajorAnalyticPoissonMoments GBLinnikMajorAnalyticContourHeights
open GBLinnikMajorAnalyticRowsRepeated

theorem row_good_height {ι : Type*} (γ : ι → ℝ) (B : ℝ → ℝ)
    (hB : ∀ t, 0≤B t)
    (hmove : ∀ u v, |u-v|≤1/2 → B v≤B u+1)
    (hS : ∀ t, Summable (fun i => K (t-γ i)))
    (hR : ∀ t, (∑' i, K (t-γ i)) ≤ B t) (T : ℝ) :
    ∃ u∈Icc T (T+1), ∀ i, 1/(5*(B u+1)) ≤ |u-γ i| := by
  classical
  let v := T+1/2
  let P := {i | |v-γ i|≤1}
  have hLowerBound (i : ι) (hi : i∈P) : (4/5:ℝ)≤ K (v-γ i) := by
    have h := pow_le_pow_left₀ (abs_nonneg (v-γ i)) (show |v-γ i|≤1 from hi) 2
    rw [sq_abs] at h
    unfold K
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hFinite : P.Finite := by
    have hh := (hS v).tendsto_cofinite_zero
    have hv : ∀ᶠ i in cofinite, K (v-γ i)<4/5 := (tendsto_order.mp hh).2 _ (by norm_num)
    apply (Filter.eventually_cofinite.mp hv).subset
    intro i hi
    exact not_lt_of_ge (hLowerBound i hi)
  let S := hFinite.toFinset
  have hcount : (4/5:ℝ)*S.card ≤ B v := by
    calc
      _ = ∑ i ∈ S, (4/5:ℝ) := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ S, K (v-γ i) := Finset.sum_le_sum (fun i hi => hLowerBound i (hFinite.mem_toFinset.mp hi))
      _ ≤ _ := ((hS v).sum_le_tsum S (fun _ _ => K_nonneg _)).trans (hR v)
  obtain ⟨u,hu,hN⟩ := exists_goodHeight S γ T
  refine ⟨u,hu,fun i => ?_⟩
  have huv : |u-v|≤1/2 := by
    apply abs_le.mpr
    unfold v
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hDen : 2*(1+(S.card:ℝ)) ≤ 5*(B u+1) := by
    linarith [hcount,hmove u v huv,hB u]
  have hsub : 1/(5*(B u+1)) ≤ 1/(2*(1+(S.card:ℝ))) :=
    one_div_le_one_div_of_le (by positivity) hDen
  by_cases hi : i∈P
  · exact hsub.trans (hN i (hFinite.mem_toFinset.mpr hi))
  · have hh : 1 < |v-γ i| := lt_of_not_ge hi
    have ht := abs_sub_le v u (γ i)
    rw [abs_sub_comm v u] at ht
    have hf : (1/2:ℝ)≤ |u-γ i| := by linarith
    have hmin : (1:ℝ)/(2*(1+(S.card:ℝ))) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) S.card])
    exact hsub.trans (hmin.trans hf)


lemma row_move {q : ℕ} [NeZero q] {u v : ℝ} (h : |u-v| ≤ 1/2) :
    rowBudget q v ≤ rowBudget q u+1 := by
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht := abs_add_le u (v-u)
  rw [add_sub_cancel,abs_sub_comm v u] at ht
  have hl : Real.log ((|v|+4)/(|u|+4)) ≤ 1 := by
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have hdiv : (|v|+4)/(|u|+4) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [abs_nonneg u]
    linarith
  rw [Real.log_div (by positivity) (by positivity)] at hl
  unfold rowBudget
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul hq.ne' (by positivity)]
  linarith

def gap (q : ℕ) (c t : ℝ) : ℝ := 1/(5*(rowBudget q t+c+1))

theorem row_log_height {ι : Type*} (γ : ι → ℝ) (q : ℕ) [NeZero q]
    {c : ℝ} (hc : 0≤c) (hS : ∀ t, Summable (fun i => K (t-γ i)))
    (hR : ∀ t, (∑' i, K (t-γ i)) ≤ rowBudget q t+c) (T : ℝ) :
    ∃ u∈Icc T (T+1), ∀ i, gap q c u ≤ |u-γ i| := by
  apply row_good_height γ (fun t => rowBudget q t+c) (fun t => add_nonneg (rowBudget_nonneg t) hc) ?_ hS hR T
  intro u v h
  linarith [row_move (q:=q) h]

end GBLinnikSelbergLogGoodHeight
#print axioms GBLinnikSelbergLogGoodHeight.row_log_height
