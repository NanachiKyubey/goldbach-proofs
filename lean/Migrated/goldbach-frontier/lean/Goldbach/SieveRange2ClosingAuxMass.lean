import Goldbach.SieveRange2ClosingAuxBad

/-! Localization to the good rows and selection of a single rectangle. -/

namespace Goldbach

open Finset SieveRange2Closing
open SieveRangeClosing (x_pos one_le_x L_pos lambda_pos eps_pos usable_subset_grid)
open scoped Classical

noncomputable section

private lemma rect_count_le {X : ℕ} {R : Finset (ℕ × ℕ)} (hX : 3 ≤ X)
    (hcard : R.card ≤ dyadicLevels (Y X) ^ 2) : (R.card : ℝ) ≤ 4 * L X ^ 2 := by
  have hy : Y X ≠ 0 := by unfold Y; omega
  have hpow : (2 : ℝ) ^ Nat.log 2 (Y X) ≤ (Y X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hy
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, PowerSavingGap.cast_Y] at hlog
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
    norm_num at h
    linarith only [h]
  have hlevels : (dyadicLevels (Y X) : ℝ) ≤ 2 * L X := by
    have h := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (Nat.log 2 (Y X)))
    rw [dyadicLevels, if_neg hy, Nat.cast_add, Nat.cast_one, L]
    linarith only [h, hlog]
  calc
    _ ≤ (dyadicLevels (Y X) : ℝ) ^ 2 := by exact_mod_cast hcard
    _ ≤ (2 * L X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlevels 2
    _ = _ := by ring

private lemma eventually_L_ge (C : ℝ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, 3 ≤ X → X₀ ≤ X → C ≤ L X := by
  obtain ⟨X₀, hlarge⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop C).natCast_atTop
  refine ⟨X₀, fun X hX hX₀ => ?_⟩
  have hlog : C ≤ Real.log (x X) := hlarge X hX₀
  have hx := x_pos hX
  have hmono := Real.log_le_log hx (show x X ≤ 2 * x X by linarith only [hx])
  unfold L
  linarith only [hlog, hmono]

private lemma typeI_budget {X : ℕ} {p : SRParams2} {A : Finset ℕ}
    (hX : 3 ≤ X) (hA : sr2Targets X p A) :
    x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (2 * srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A) ≤
      3 * x X ^ (1 - srEps p.primeSide) := by
  let p₀ := p.primeSide
  change x X ^ (1 + 4 * srEps p₀) * (x X ^ (2 * srR p₀) / m A + 1 / srBmin X p₀ + 1 / m A) ≤
    3 * x X ^ (1 - srEps p₀)
  have hx := x_pos hX
  have hr : srR p₀ ≤ 1 / 60 := by
    change (4 / 15 + min (p.a - p.t) (1 / 15) - 4 / 15) / 4 ≤ 1 / 60
    linarith only [min_le_right (p.a - p.t) (1 / 15 : ℝ)]
  have hε : srEps p₀ ≤ 1 / 60000 := by
    unfold srEps srLambda
    linarith only [hr]
  have ha : (1 / 6 : ℝ) < p.a :=
    (by norm_num [sr2T₀] : (1 / 6 : ℝ) < sr2T₀).trans (p.threshold_lt.trans p.t_lt_a)
  have hquot (u v M : ℝ) (hM : x X ^ v ≤ M) (hmargin : u - v ≤ -5 * srEps p₀) :
      x X ^ u / M ≤ x X ^ (-5 * srEps p₀) := calc
    _ ≤ x X ^ u / x X ^ v := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hM
    _ = x X ^ (u - v) := (Real.rpow_sub hx _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX) hmargin
  have hfirst := hquot (2 * srR p₀) p.a (m A) (target_card_lower hA) (by
    linarith only [hr, ha, hε])
  have hsecond : 1 / srBmin X p₀ ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 (srNu p₀ / 2) (srBmin X p₀) le_rfl (by
      change 0 - (4 / 15 / 8 / 2 : ℝ) ≤ -5 * srEps p₀
      linarith only [hε])
  have hthird : 1 / m A ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 p.a (m A) (target_card_lower hA) (by
      linarith only [ha, hε])
  calc
    _ ≤ x X ^ (1 + 4 * srEps p₀) * (3 * x X ^ (-5 * srEps p₀)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond, hthird]) (by positivity)
    _ = 3 * (x X ^ (1 + 4 * srEps p₀) * x X ^ (-5 * srEps p₀)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, show 1 + 4 * srEps p₀ + -5 * srEps p₀ = 1 - srEps p₀ by ring]

private lemma mixed_average_sq_le (X : ℕ) (p : SRParams2) (E : Finset ℕ) :
    srAvg X E (sr2Mixed X p) ^ 2 ≤
      gridMean (P X) E (srF₀ X p.primeSide) * gridMean (P X) E (sr2What X p.t) := by
  unfold srAvg sr2Mixed gridMean
  rw [div_pow, div_mul_div_comm, ← pow_two (P X : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq E
    (fun k => ‖srF₀ X p.primeSide (α_k X k)‖) (fun k => ‖sr2What X p.t (α_k X k)‖)) (sq_nonneg _)

private lemma gridMean_biUnion_le {ι : Type*} (modulus : ℕ) (I : Finset ι)
    (E : ι → Finset ℕ) (Z : ℝ → ℂ) :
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

/-- Mixed mass on the union of good rows forces one rectangle with large prime-side mass. -/
theorem sr2_good_mass_of (hPositive : sr2_positive) (hUsable : sr2_usable_mass)
    (hNorm : sr2_weight_norm) (hDecomposition : sr2_decomposition) (hSizes : sr2_rect_sizes)
    (hModes : sr2_rect_modes) (hTypeI : sr2_typeI_mass) : sr2_good_mass := by
  intro H p
  let p₀ := p.primeSide
  let c := sr2B p.t / 64
  have ht : sr2Range p.t := ⟨p.threshold_lt, p.t_lt_a.le.trans p.a_le_third⟩
  have htpos : 0 < p.t := (by norm_num [sr2T₀] : 0 < sr2T₀).trans ht.1
  have hc : 0 < c := by
    have hsign := hPositive p.t ⟨ht.1.le, ht.2⟩
    have hprod : 0 < p.t * sr2B p.t :=
      (by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ 16).trans_le hsign
    exact div_pos (pos_of_mul_pos_right hprod htpos.le) (by norm_num)
  let K := max 4 (32 / c ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xn, hXn, hnorms⟩ := sr_global_norms_of sr_signs_of p₀
  obtain ⟨Xw, _, hweight⟩ := hNorm p.t ht
  obtain ⟨Xu, _, husable⟩ := hUsable H p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xi, _, htypeI⟩ := hTypeI p
  obtain ⟨Xb, _, hbad⟩ := sr2_bad_rectangle_of hSizes hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of K (srEps p₀) 2 (eps_pos p₀)
  obtain ⟨Xf, hLlarge⟩ := eventually_L_ge (64 / c ^ 2 + 1)
  refine ⟨max Xn (max Xw (max Xu (max Xs (max Xi (max Xb (max Xl Xf)))))),
    hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxu, hxs, hxi, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (target_card_pos hX3 hA))
  let G := (sr2Rects X p).biUnion (srGood X p₀ A)
  let E := srUsable X p₀ A \ G
  have hG : G ⊆ srUsable X p₀ A := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hEupper : E ⊆ srUpper X A (srBmin X p₀) := sdiff_subset.trans (filter_subset _ _)
  have hEspec : E ⊆ srSpec X A := hEupper.trans (filter_subset _ _)
  have hF := (hnorms X hxn).1
  have hW := hweight X hxw
  have hUgrid := usable_subset_grid X p₀ A
  have hlogbudget : K * L X ^ 2 ≤ x X ^ srEps p₀ := by
    simpa only [abs_of_nonneg hK] using hlogs X hxl
  have hcard : ((sr2Rects X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((sr2Rects X p).card : ℝ) ≤ x X ^ srEps p₀ := hcard.trans
    ((mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (32 / c ^ 2)) (sq_nonneg _)).trans hlogbudget)
  have hrows (b : ℕ × ℕ) (hb : b ∈ sr2Rects X p) (k : ℕ) (hk : k ∈ E) :
      srRow X A b k ≤ srHeight X p₀ A b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ sr2Rects X p, sr2Rect X p b α
  have hrectSum : gridMean (P X) E rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((sr2Rects X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) E (sr2Rects X p) (fun _ => 1) (sr2Rect X p)
          (x X ^ (1 + 9 * srEps p₀) * srV X p₀) (fun _ _ => zero_le_one)
          (fun b hb => hbad X hxb A hA b hb E hEspec (hrows b hb))
    _ ≤ (x X ^ srEps p₀) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardpower 2)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
    _ = x X ^ (srEps p₀ * (2 : ℕ) + (1 + 9 * srEps p₀ + -srLambda p₀)) := by
      rw [srV, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (one_le_x hX3)
      unfold srEps
      norm_num
      linarith only [lambda_pos p₀]
  have htype : gridMean (P X) E (sr2TypeI X p) ≤ 3 * x X ^ (1 - srEps p₀) :=
    (Rows.gridMean_mono (P X) hEupper _).trans
      ((htypeI X hxi A hAne (targets_subset hA)).trans (typeI_budget hX3 hA))
  have hWbad : gridMean (P X) E (sr2What X p.t) ≤ 8 * x X ^ (1 - srEps p₀) := by
    have heq : sr2What X p.t = fun α => sr2TypeI X p α + rectSum α :=
      funext (hDecomposition X p hX3)
    rw [heq]
    linarith only [Rows.gridMean_add_le (P X) E (sr2TypeI X p) rectSum, htype, hrectSum]
  have hbadMixed : srAvg X E (sr2Mixed X p) ≤ c * x X := by
    have hFbad : gridMean (P X) E (srF₀ X p₀) ≤ 4 * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (srF₀ X p₀)).trans hF
    have hbudget : (32 / c ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀) ≤ x X := calc
      _ ≤ x X ^ srEps p₀ * x X ^ (1 - srEps p₀) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (32 / c ^ 2)) (sq_nonneg _)).trans hlogbudget)
          (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx, show srEps p₀ + (1 - srEps p₀) = 1 by ring, Real.rpow_one]
    have hnonneg : 0 ≤ srAvg X E (sr2Mixed X p) := by
      unfold srAvg sr2Mixed
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    apply (sq_le_sq₀ hnonneg (by positivity)).mp
    calc
      _ ≤ (4 * x X * L X ^ 2) * (8 * x X ^ (1 - srEps p₀)) :=
        (mixed_average_sq_le X p E).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) E (sr2What X p.t)) (by positivity))
      _ = (c ^ 2 * x X) * ((32 / c ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀)) := by
        field_simp [hc.ne']
        ring
      _ ≤ (c ^ 2 * x X) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X E (sr2Mixed X p) + srAvg X G (sr2Mixed X p) =
      srAvg X (srUsable X p₀ A) (sr2Mixed X p) := by
    simp only [srAvg, E, ← add_div, sum_sdiff hG]
  have hU : 2 * (c * x X) ≤ srAvg X (srUsable X p₀ A) (sr2Mixed X p) := calc
    _ = sr2B p.t * x X / 32 := by dsimp only [c]; ring
    _ ≤ _ := husable X hxu A hA
  have hgoodMixed : c * x X ≤ srAvg X G (sr2Mixed X p) := by
    linarith only [hsplit, hbadMixed, hU]
  have hprime : (c * x X) ^ 2 ≤ gridMean (P X) G (srF₀ X p₀) * (16 * x X * L X ^ 2) := calc
    _ ≤ srAvg X G (sr2Mixed X p) ^ 2 := pow_le_pow_left₀ (by positivity) hgoodMixed 2
    _ ≤ gridMean (P X) G (srF₀ X p₀) * gridMean (P X) G (sr2What X p.t) := mixed_average_sq_le X p G
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Rows.gridMean_mono (P X) (hG.trans hUgrid) _).trans hW)
      (Rows.gridMean_nonneg (P X) G (srF₀ X p₀))
  by_contra! hnone
  have hcover : gridMean (P X) G (srF₀ X p₀) ≤ (4 * L X ^ 2) * (x X / L X ^ 5) := calc
    _ ≤ ∑ b ∈ sr2Rects X p, gridMean (P X) (srGood X p₀ A b) (srF₀ X p₀) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ sr2Rects X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((sr2Rects X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig : 64 / c ^ 2 < L X := by linarith only [hLlarge X hX3 hxf]
  have hsmall : ((4 * L X ^ 2) * (x X / L X ^ 5)) * (16 * x X * L X ^ 2) < (c * x X) ^ 2 := calc
    _ = 64 * x X ^ 2 / L X := by field_simp [hL.ne']; ring
    _ < _ := (div_lt_iff₀ hL).mpr (by
      calc
        _ < (L X * c ^ 2) * x X ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hc)).mp hbig) (sq_pos_of_pos hx)
        _ = _ := by ring)
  exact (not_lt_of_ge hprime) ((mul_le_mul_of_nonneg_right hcover (by positivity)).trans_lt hsmall)

end
end Goldbach
