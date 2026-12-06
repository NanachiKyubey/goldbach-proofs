import Goldbach.SieveRangeClosingAuxBad

/-! The mixed mass on the union of good rows supplies one large prime-side square mass. -/

namespace Goldbach

open Finset SieveRangeClosing
open scoped Classical

noncomputable section

private lemma rect_count_le {X : ℕ} {p : SRParams} (hX : 3 ≤ X)
    (hcard : (srRects X p).card ≤ dyadicLevels (Y X) ^ 2) :
    ((srRects X p).card : ℝ) ≤ 4 * L X ^ 2 := by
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

private lemma typeI_budget {X : ℕ} {p : SRParams} {A : Finset ℕ}
    (hX : 3 ≤ X) (hA : srTargets X p A) :
    x X ^ (1 + 4 * srEps p) * (x X ^ (2 * srR p) / m A + 1 / srBmin X p + 1 / m A) ≤
      3 * x X ^ (1 - srEps p) := by
  have hx := x_pos hX
  have hε : srEps p < 1 / 48000 := by
    unfold srEps srLambda srR
    linarith only [p.quarter_lt, p.a_le_third]
  have hquot (u v M : ℝ) (hM : x X ^ v ≤ M) (hmargin : u - v ≤ -5 * srEps p) :
      x X ^ u / M ≤ x X ^ (-5 * srEps p) := calc
    _ ≤ x X ^ u / x X ^ v := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hM
    _ = x X ^ (u - v) := (Real.rpow_sub hx _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX) hmargin
  have hfirst := hquot (2 * srR p) p.a (m A) (target_card_lower hA) (by
    unfold srR
    linarith only [p.quarter_lt, p.t_lt_a, hε])
  have hsecond : 1 / srBmin X p ≤ x X ^ (-5 * srEps p) := by
    simpa only [Real.rpow_zero] using hquot 0 (srNu p / 2) (srBmin X p) le_rfl (by
      unfold srNu
      linarith only [p.quarter_lt, hε])
  have hthird : 1 / m A ≤ x X ^ (-5 * srEps p) := by
    simpa only [Real.rpow_zero] using hquot 0 p.a (m A) (target_card_lower hA) (by
      linarith only [p.quarter_lt, p.t_lt_a, hε])
  calc
    _ ≤ x X ^ (1 + 4 * srEps p) * (3 * x X ^ (-5 * srEps p)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond, hthird]) (by positivity)
    _ = 3 * (x X ^ (1 + 4 * srEps p) * x X ^ (-5 * srEps p)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, show 1 + 4 * srEps p + -5 * srEps p = 1 - srEps p by ring]

private lemma mixed_average_sq_le (X : ℕ) (p : SRParams) (E : Finset ℕ) :
    srAvg X E (srMixed X p) ^ 2 ≤ gridMean (P X) E (srF₀ X p) * gridMean (P X) E (srWhat X p) := by
  unfold srAvg srMixed gridMean
  rw [div_pow, div_mul_div_comm, ← pow_two (P X : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq E
    (fun k => ‖srF₀ X p (α_k X k)‖) (fun k => ‖srWhat X p (α_k X k)‖)) (sq_nonneg _)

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

/-- First recover the mixed mass on the union, then select a rectangle by its prime-side mass. -/
theorem sr_good_mass_of (hNorms : sr_global_norms) (hShell : sr_usable_shell)
    (hDecomposition : sr_decomposition) (hSizes : sr_rect_sizes) (hProduct : sr_product_modes)
    (hModes : sr_rect_modes) (hTypeI : sr_typeI_mass) : sr_good_mass := by
  intro H p
  obtain ⟨Xn, hXn, hnorms⟩ := hNorms p
  obtain ⟨Xg, _, hshell⟩ := hShell H p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xi, _, htypeI⟩ := hTypeI p
  obtain ⟨Xb, _, hbad⟩ := sr_bad_rectangle_of hSizes hProduct hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of (32 * 512 ^ 2) (srEps p) 2 (eps_pos p)
  obtain ⟨Xf, hLlarge⟩ := eventually_L_ge (32 * 512 ^ 2)
  refine ⟨max Xn (max Xg (max Xs (max Xi (max Xb (max Xl Xf))))), hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxg, hxs, hxi, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hm := target_card_pos hX3 hA
  have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  let G := (srRects X p).biUnion (srGood X p A)
  let E := srUsable X p A \ G
  have hG : G ⊆ srUsable X p A := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hEupper : E ⊆ srUpper X A (srBmin X p) := sdiff_subset.trans (filter_subset _ _)
  have hEspec : E ⊆ srSpec X A := hEupper.trans (filter_subset _ _)
  obtain ⟨hF, hW⟩ := hnorms X hxn
  have hUgrid := usable_subset_grid X p A
  have hlogbudget : (32 * 512 ^ 2 : ℝ) * L X ^ 2 ≤ x X ^ srEps p := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 32 * 512 ^ 2 by norm_num)] using hlogs X hxl
  have hcard : ((srRects X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((srRects X p).card : ℝ) ≤ x X ^ srEps p := hcard.trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 32 * 512 ^ 2) (sq_nonneg _)).trans hlogbudget)
  have hrows (b : ℕ × ℕ) (hb : b ∈ srRects X p) (k : ℕ) (hk : k ∈ E) :
      srRow X A b k ≤ srHeight X p A b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ srRects X p, srRect X p b α
  have hrectSum : gridMean (P X) E rectSum ≤ x X ^ (1 - srEps p) := calc
    _ ≤ ((srRects X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p) * srV X p) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) E (srRects X p) (fun _ => 1) (srRect X p)
          (x X ^ (1 + 9 * srEps p) * srV X p) (fun _ _ => zero_le_one)
          (fun b hb => hbad X hxb A hA b hb E hEspec (hrows b hb))
    _ ≤ (x X ^ srEps p) ^ 2 * (x X ^ (1 + 9 * srEps p) * srV X p) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardpower 2)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
    _ = x X ^ (srEps p * (2 : ℕ) + (1 + 9 * srEps p + -srLambda p)) := by
      rw [srV, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (one_le_x hX3)
      unfold srEps
      norm_num
      linarith only [lambda_pos p]
  have htype : gridMean (P X) E (srTypeI X p) ≤ 3 * x X ^ (1 - srEps p) :=
    (Rows.gridMean_mono (P X) hEupper _).trans
      ((htypeI X hxi A hAne (targets_subset hA)).trans (typeI_budget hX3 hA))
  have hWbad : gridMean (P X) E (srWhat X p) ≤ 8 * x X ^ (1 - srEps p) := by
    have heq : srWhat X p = fun α => srTypeI X p α + rectSum α :=
      funext (hDecomposition X p hX3)
    rw [heq]
    linarith only [Rows.gridMean_add_le (P X) E (srTypeI X p) rectSum, htype, hrectSum]
  have hbadMixed : srAvg X E (srMixed X p) ≤ x X / 512 := by
    have hFbad : gridMean (P X) E (srF₀ X p) ≤ 4 * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (srF₀ X p)).trans hF
    have hbudget : (32 * 512 ^ 2 : ℝ) * L X ^ 2 * x X ^ (1 - srEps p) ≤ x X := calc
      _ ≤ x X ^ srEps p * x X ^ (1 - srEps p) :=
        mul_le_mul_of_nonneg_right hlogbudget (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx, show srEps p + (1 - srEps p) = 1 by ring, Real.rpow_one]
    have hnonneg : 0 ≤ srAvg X E (srMixed X p) := by
      unfold srAvg srMixed
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    apply (sq_le_sq₀ hnonneg (by positivity)).mp
    calc
      _ ≤ (4 * x X * L X ^ 2) * (8 * x X ^ (1 - srEps p)) :=
        (mixed_average_sq_le X p E).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) E (srWhat X p)) (by positivity))
      _ = (x X / 512 ^ 2) * ((32 * 512 ^ 2 : ℝ) * L X ^ 2 * x X ^ (1 - srEps p)) := by ring
      _ ≤ (x X / 512 ^ 2) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X E (srMixed X p) + srAvg X G (srMixed X p) =
      srAvg X (srUsable X p A) (srMixed X p) := by
    simp only [srAvg, E, ← add_div, sum_sdiff hG]
  have hgoodMixed : x X / 512 ≤ srAvg X G (srMixed X p) := by
    linarith only [hsplit, hbadMixed, (hshell X hxg A hA).1]
  have hprime : (x X / 512) ^ 2 ≤ gridMean (P X) G (srF₀ X p) * (4 * x X * L X ^ 2) := calc
    _ ≤ srAvg X G (srMixed X p) ^ 2 := pow_le_pow_left₀ (by positivity) hgoodMixed 2
    _ ≤ gridMean (P X) G (srF₀ X p) * gridMean (P X) G (srWhat X p) := mixed_average_sq_le X p G
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Rows.gridMean_mono (P X) (hG.trans hUgrid) _).trans hW)
      (Rows.gridMean_nonneg (P X) G (srF₀ X p))
  by_contra! hnone
  have hcover : gridMean (P X) G (srF₀ X p) ≤ (4 * L X ^ 2) * (x X / L X ^ 5) := calc
    _ ≤ ∑ b ∈ srRects X p, gridMean (P X) (srGood X p A b) (srF₀ X p) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ srRects X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((srRects X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig : (16 * 512 ^ 2 : ℝ) < L X := by linarith only [hLlarge X hX3 hxf]
  have hsmall : ((4 * L X ^ 2) * (x X / L X ^ 5)) * (4 * x X * L X ^ 2) < (x X / 512) ^ 2 := calc
    _ = 16 * x X ^ 2 / L X := by field_simp [hL.ne']; ring
    _ < _ := (div_lt_iff₀ hL).mpr (by
      nlinarith only [mul_lt_mul_of_pos_left hbig (sq_pos_of_pos hx)])
  exact (not_lt_of_ge hprime) ((mul_le_mul_of_nonneg_right hcover (by positivity)).trans_lt hsmall)

end
end Goldbach
