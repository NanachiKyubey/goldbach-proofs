import Goldbach.SemiprimeShell
import Goldbach.SemiprimeRows

/-! Recover prime-side mass on the good rows of one occupied rectangle. -/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section

private lemma gridMean_biUnion_le {ι : Type*} (modulus : ℕ) (I : Finset ι) (E : ι → Finset ℕ) (Z : ℝ → ℂ) :
    gridMean modulus (I.biUnion E) Z ≤ ∑ i ∈ I, gridMean modulus (E i) Z := by
  induction I using Finset.induction_on with
  | empty => simp [gridMean]
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hsplit := Rows.gridMean_sdiff_add modulus
      (subset_union_left : E i ⊆ E i ∪ I.biUnion E) Z
    have hrest : (E i ∪ I.biUnion E) \ E i ⊆ I.biUnion E := by
      intro k hk
      obtain ⟨hku, hki⟩ := mem_sdiff.mp hk
      exact (mem_union.mp hku).resolve_left hki
    linarith only [hsplit, (Rows.gridMean_mono modulus hrest Z).trans ih]

theorem good_mass (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ A : Finset ℕ, spTargets X p A →
      ∃ b ∈ spRects X p.γ, x X / L X ^ 5 ≤ gridMean (P X) (spGood X p A b) (spF₀ X p) := by
  obtain ⟨Xu, hXu, hshell⟩ := usable_shell H p
  obtain ⟨Xz, _, hZ⟩ := eventually_z_square p
  obtain ⟨Xn, _, hnorms⟩ := global_norms H p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of (20736 * 6400) (spLambda p) 18 (lambda_pos p)
  obtain ⟨Xf, _, hlarge⟩ := eventually_L_ge 76800
  refine ⟨max Xu (max Xz (max Xn (max Xl Xf))), hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  have hX3 : 3 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL₁ := SieveRangePieces.one_le_L hX3
  have hL : 0 < L X := zero_lt_one.trans_le hL₁
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hv : 0 < spV X p := Real.rpow_pos_of_pos hx _
  obtain ⟨hF, hS⟩ := hnorms X (by omega)
  let rects := spRects X p.γ
  let G := rects.biUnion (spGood X p A)
  let E := spUsable X p A \ G
  let badBound := 576 * x X * spV X p * L X ^ 6 / srEta X ^ 2
  have hb0 : 0 ≤ badBound := by dsimp [badBound]; positivity
  have hG : G ⊆ spUsable X p A := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hUgrid := usable_subset_grid X p A
  have hEspec : E ⊆ srSpec X A := sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hbad (b : ℕ × ℕ) (hb : b ∈ rects) : gridMean (P X) E (spRect X p.γ b) ≤ badBound := by
    refine bad_rectangle hX3 (hZ X (by omega)) hA hb hEspec fun k hk => ?_
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩)
  have hEbound : gridMean (P X) E (spWhat X p.γ) ≤ x X / (6400 * L X ^ 2) := by
    have hexpand : spWhat X p.γ = fun α => ∑ b ∈ rects, (1 : ℂ) * spRect X p.γ b α := by
      funext α
      simp only [one_mul]
      exact decomposition X p.γ α
    have hcard : (rects.card : ℝ) ≤ 6 := by exact_mod_cast rectangles_card X p.γ
    have hbudget : 20736 * 6400 * L X ^ 18 ≤ x X ^ spLambda p := by simpa using hlogs X (by omega)
    have hpow : 0 < x X ^ spLambda p := Real.rpow_pos_of_pos hx _
    calc
      _ ≤ (rects.card : ℝ) ^ 2 * badBound := by
        rw [hexpand]
        simpa only [Complex.ofReal_one, sum_const, nsmul_eq_mul, mul_one] using
          Rows.gridMean_weighted_sum_le (P X) E rects (fun _ => 1) (spRect X p.γ) badBound
            (fun _ _ => zero_le_one) hbad
      _ ≤ 6 ^ 2 * badBound := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hb0
      _ = (20736 * x X * L X ^ 16) / x X ^ spLambda p := by
        dsimp only [badBound, srEta, spV]
        rw [Real.rpow_neg hx.le]
        field_simp [hL.ne', hpow.ne']
        <;> ring
      _ ≤ _ := (div_le_div_iff₀ hpow (by positivity)).mpr (by
        have h := mul_le_mul_of_nonneg_right hbudget hx.le
        convert h using 1 <;> ring)
  have hEgrid : E ⊆ grid (P X) := sdiff_subset.trans hUgrid
  have hdiscard : srAvg X E (spMixed X p) ≤ x X / 40 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ gridMean (P X) E (spF₀ X p) * gridMean (P X) E (spWhat X p.γ) := mixed_cauchy E
      _ ≤ (4 * x X * L X ^ 2) * (x X / (6400 * L X ^ 2)) :=
        mul_le_mul ((Rows.gridMean_mono _ hEgrid _).trans hF) hEbound (Rows.gridMean_nonneg _ _ _) (by positivity)
      _ = _ := by field_simp [hL.ne']; ring
  have hsplit : srAvg X E (spMixed X p) + srAvg X G (spMixed X p) =
      srAvg X (spUsable X p A) (spMixed X p) := by
    unfold srAvg
    rw [← add_div, sum_sdiff hG]
  have hGmixed : x X / 40 ≤ srAvg X G (spMixed X p) := by
    linarith only [hdiscard, hsplit, (hshell X (by omega) A hA).1]
  have hGmass : x X / (6400 * L X ^ 2) ≤ gridMean (P X) G (spF₀ X p) := by
    have h := (pow_le_pow_left₀ (by positivity : 0 ≤ x X / 40) hGmixed 2).trans
      ((mixed_cauchy G).trans (mul_le_mul_of_nonneg_left
        ((Rows.gridMean_mono _ (hG.trans hUgrid) _).trans hS) (Rows.gridMean_nonneg _ _ _)))
    apply le_of_mul_le_mul_right _ (show 0 < 4 * x X * L X ^ 2 by positivity)
    calc
      _ = (x X / 40) ^ 2 := by field_simp [hL.ne']; ring
      _ ≤ _ := h
  have hpow : (76800 : ℝ) ≤ L X ^ 3 := (hlarge X (by omega)).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by decide : 1 ≤ 3))
  have hbudget : 6 * (x X / L X ^ 5) < x X / (6400 * L X ^ 2) := by
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have h : (38400 : ℝ) < L X ^ 3 := (by norm_num : (38400 : ℝ) < 76800).trans_le hpow
    have hh := mul_lt_mul_of_pos_right h (show 0 < x X * L X ^ 2 by positivity)
    linarith only [hh]
  by_contra! hnone
  have h := gridMean_biUnion_le (P X) rects (spGood X p A) (spF₀ X p)
  have hall : (∑ b ∈ rects, gridMean (P X) (spGood X p A b) (spF₀ X p)) ≤
      6 * (x X / L X ^ 5) := by
    calc
      _ ≤ ∑ _b ∈ rects, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
      _ = (rects.card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rectangles_card X p.γ)) (by positivity)
  exact (not_le_of_gt hbudget) (hGmass.trans (h.trans hall))

end

end Goldbach.Semiprime
