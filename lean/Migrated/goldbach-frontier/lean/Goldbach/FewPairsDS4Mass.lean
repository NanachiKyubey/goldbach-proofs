import Goldbach.FewPairsDS4Rows
import Goldbach.DoubleSieve4ClosingAuxUsable

/-! The DS4 rectangle and usable-spectrum estimates on dyadic supports of sufficient size. -/

namespace Goldbach.FewPairsDS4

open Finset
open DoubleSieve4Closing (four_mul_r_le_gap r_le_cap eps_le nu_eq a_gt)
open DoubleSieveClosing (usable_subset_upper upper_subset_grid usable_subset_grid eventually_L_ge
  mixed_average_sq_le avg_le' avg_filter_add' mixed_nonneg' mixed_avg_sq_le' discarded_mixed_le'
  small_mean_le)
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos eps_pos)
open SieveRangeShell (grid_pos target_fourier_le)
open scoped Classical

noncomputable section

open private grid_no_wrap gridMean_complex_sum_le rect_count_le gridMean_biUnion_le
  from Goldbach.DoubleSieve4ClosingAuxMass

/-- Bad rows of any rectangle with mode decomposition: weighted Schur on each inner mode. -/
theorem bad_rectangle {plus : Bool} (hSizes : ds4RectSizes plus) (R : DS4Rectangle)
    (hModes : ds4Modes plus R) (p : DS4Params) :
    sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
      ∀ b ∈ ds4Rects plus X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
      (∀ k ∈ E, srRow X A b k ≤ srHeight X p.primeSide A b.2) →
      gridMean (P X) E (R X p b) ≤ x X ^ (1 + 9 * srEps p.primeSide) * srV X p.primeSide := by
  let p₀ := p.primeSide
  obtain ⟨Xs, hXs, hsizes⟩ := hSizes p
  obtain ⟨Xm, _, hmodes⟩ := hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of 8 (srEps p₀) 10 (eps_pos p₀)
  refine ⟨max Xs (max Xm Xl), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb E hE hrow
  simp only [max_le_iff] at hX
  obtain ⟨hxs, hxm, hxl⟩ := hX
  have hX3 := hXs.trans hxs
  have hx := x_pos hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hL := L_pos X
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hm := target_card_pos hX3 hA
  have hAne : (Aℤ A).Nonempty := by
    apply card_pos.mp
    simpa only [Aℤ, card_map] using (Nat.cast_pos.mp hm)
  have hgrid : E ⊆ range (P X) := hE.trans (filter_subset _ _)
  have hspec : ∀ k ∈ E, srEta X * ((Aℤ A).card : ℝ) ≤ ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k hk
    simpa only [Aℤ, card_map, m] using (mem_filter.mp (hE hk)).2
  obtain ⟨hM, hN, hprod, _, _⟩ := (hsizes X hxs).2 b hb
  obtain ⟨T, hexpand, hsides, houter, hinner⟩ := hmodes X hxm b hb
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  let B : ℝ := x X ^ srEps p₀
  have hB : 0 ≤ B := Real.rpow_nonneg hx.le _
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  let bound : ℝ := 8 * x X * B ^ 4 * srV X p₀ / srEta X ^ 2
  have hbound : 0 ≤ bound := by positivity
  let Z (h j : ℕ) (α : ℝ) := bilinSum ((T h).a j) ((T h).b j) b.1 b.2 α
  have hmode (h : ℕ) (hh : h ∈ range (srCmpMod X)) (j : ℕ) :
      gridMean (P X) E (Z h j) ≤ bound := by
    have hcoeff := (hsides h hh).2.2
    have hs := weighted_schur (Aℤ A) (D X) (P X) b.1 b.2
      (targets_support_nonneg hA) (grid_no_wrap hX3 hprod) hM hN E hgrid
      (srEta X) (srHeight X p₀ A b.2) hη (by unfold srHeight; positivity) hAne hspec hrow
      ((T h).a j) ((T h).b j) B B (fun k => (hcoeff j k).1) (fun k => (hcoeff j k).2)
    calc
      _ ≤ (4 * (b.1 : ℝ) * B ^ 2 * B ^ 2 * (P X : ℝ) * srHeight X p₀ A b.2 /
          (srEta X * m A) ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Aℤ, card_map, m, Z, gridPoint] using hs
      _ = 4 * ((b.1 : ℝ) * (b.2 : ℝ)) * B ^ 4 * srV X p₀ / srEta X ^ 2 := by
        rw [srHeight]
        field_simp [hP.ne', hη.ne', hm.ne']
      _ ≤ 4 * (2 * x X) * B ^ 4 * srV X p₀ / srEta X ^ 2 := by gcongr
      _ = bound := by dsimp only [bound]; ring
  have hweight (j : ℕ) (hj : j ∈ range (U_N b.2)) : 0 ≤ modeWeight b.2 j := by
    have hj' : (j : ℝ) ≤ (U_N b.2 : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg j) (sub_nonneg.mpr hj')))
  have hpiece (h : ℕ) (hh : h ∈ range (srCmpMod X)) :
      gridMean (P X) E (T h).val ≤ B ^ 2 * bound := by
    obtain ⟨hTM, hTN, _⟩ := hsides h hh
    have heq : (T h).val = fun α => ∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) * Z h j α := by
      funext α
      simp only [Piece.val, hTM, hTN, Z]
    calc
      _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound := by
        rw [heq]
        exact Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ (Z h) bound
          hweight (fun j _ => hmode h hh j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hbound
        exact pow_le_pow_left₀ (sum_nonneg hweight) hinner 2
  have hscale : 8 / srEta X ^ 2 ≤ B := calc
    _ = 8 * L X ^ 10 := by
      rw [srEta]
      field_simp [hL.ne']
    _ ≤ _ := by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)] using hlogs X hxl
  have hrect : R X p b = fun α =>
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α := funext hexpand
  calc
    _ ≤ (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ^ 2 * (B ^ 2 * bound) := by
      rw [hrect]
      exact gridMean_complex_sum_le (P X) E _ _ _ _ hpiece
    _ ≤ B ^ 2 * (B ^ 2 * bound) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) houter 2)
        (by positivity)
    _ = (x X * B ^ 8 * srV X p₀) * (8 / srEta X ^ 2) := by dsimp only [bound]; ring
    _ ≤ (x X * B ^ 8 * srV X p₀) * B := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (x X ^ (1 : ℝ) * (x X ^ srEps p₀) ^ (9 : ℕ)) * srV X p₀ := by
      rw [Real.rpow_one]
      dsimp only [B]
      ring
    _ = _ := by
      change _ = x X ^ (1 + 9 * srEps p₀) * srV X p₀
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      norm_num [mul_comm (srEps p₀)]

private lemma typeI_budget {X : ℕ} {p : DS4Params} {A : Finset ℕ}
    (hX : 3 ≤ X) (hA : Targets X p A) :
    x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (ds4Theta + 2 * srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A) ≤
      3 * x X ^ (1 - srEps p.primeSide) := by
  let p₀ := p.primeSide
  have hx := x_pos hX
  have hr : srR p₀ ≤ 1 / 60 := r_le_cap p
  have hgap : 4 * srR p₀ ≤ p.a - ds4Theta := four_mul_r_le_gap p
  have hε : srEps p₀ ≤ 1 / 60000 := eps_le p
  have ha : (1 / 8 : ℝ) < p.a :=
    (by norm_num [ds4Theta] : (1 / 8 : ℝ) < ds4Theta).trans p.gap
  have hquot (u v M : ℝ) (hM : x X ^ v ≤ M) (hmargin : u - v ≤ -5 * srEps p₀) :
      x X ^ u / M ≤ x X ^ (-5 * srEps p₀) := calc
    _ ≤ x X ^ u / x X ^ v := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hM
    _ = x X ^ (u - v) := (Real.rpow_sub hx _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX) hmargin
  have hfirst := hquot (ds4Theta + 2 * srR p₀) p.a (m A) hA.2 (by
    unfold srEps srLambda
    linarith only [hgap, r_pos p₀])
  have hsecond : 1 / srBmin X p₀ ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 (srNu p₀ / 2) (srBmin X p₀) le_rfl (by
      rw [nu_eq p]
      linarith only [hε])
  have hthird : 1 / m A ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 p.a (m A) hA.2 (by
      linarith only [ha, hε])
  calc
    _ ≤ x X ^ (1 + 4 * srEps p₀) * (3 * x X ^ (-5 * srEps p₀)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond, hthird]) (by positivity)
    _ = 3 * (x X ^ (1 + 4 * srEps p₀) * x X ^ (-5 * srEps p₀)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, show 1 + 4 * srEps p₀ + -5 * srEps p₀ = 1 - srEps p₀ by ring]

/-- Mixed mass `≥ 2·gap·x` on the usable set forces one rectangle whose good rows carry
factor mass `≥ x/L^5`. Generic in the factor `Fp` (norm constant `CF`), the weight `W`
(norm constant `CW`) and the decomposition `T + Σ R`. -/
theorem good_mass {plus : Bool} (hSizes : ds4RectSizes plus) (W : DSWeight) (T : DS4Type)
    (R : DS4Rectangle) (hDecomp : ds4Decomp plus W T R) (hTypeI : ds4TypeMass T)
    (hModes : ds4Modes plus R) (p : DS4Params) (Fp : ℕ → ℝ → ℂ) (e gap CF CW : ℝ)
    (hgap : 0 < gap) (hCF : 0 < CF) (hCW : 0 < CW)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2) :
    sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
      2 * (gap * x X) ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) →
      ∃ b ∈ ds4Rects plus X p,
        x X / L X ^ 5 ≤ gridMean (P X) (dsGood (Fp X) X p.primeSide e A b) (Fp X) := by
  let p₀ := p.primeSide
  let K := max 4 (8 * CF / gap ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xn, hXn, hnorms⟩ := hFn
  obtain ⟨Xw, _, hweight⟩ := hWn
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xd, _, hdecomp⟩ := hDecomp p
  obtain ⟨Xi, _, htypeI⟩ := hTypeI p
  obtain ⟨Xb, _, hbad⟩ := bad_rectangle hSizes R hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of K (srEps p₀) 2 (eps_pos p₀)
  obtain ⟨Xf, _, hLlarge⟩ := eventually_L_ge (4 * CW / gap ^ 2 + 1)
  refine ⟨max Xn (max Xw (max Xs (max Xd (max Xi (max Xb (max Xl Xf)))))),
    hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hU
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxs, hxd, hxi, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (target_card_pos hX3 hA))
  let U := dsUsable (Fp X) X p₀ e A
  let G := (ds4Rects plus X p).biUnion (dsGood (Fp X) X p₀ e A)
  let E := U \ G
  have hG : G ⊆ U := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hEupper : E ⊆ srUpper X A (srBmin X p₀) :=
    sdiff_subset.trans (usable_subset_upper _ _ _ _ _)
  have hEspec : E ⊆ srSpec X A := hEupper.trans (filter_subset _ _)
  have hF := hnorms X hxn
  have hW := hweight X hxw
  have hUgrid : U ⊆ grid (P X) := usable_subset_grid _ _ _ _ _
  have hlogbudget : K * L X ^ 2 ≤ x X ^ srEps p₀ := by
    simpa only [abs_of_nonneg hK] using hlogs X hxl
  have hcard : ((ds4Rects plus X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((ds4Rects plus X p).card : ℝ) ≤ x X ^ srEps p₀ := hcard.trans
    ((mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (8 * CF / gap ^ 2)) (sq_nonneg _)).trans
      hlogbudget)
  have hrows (b : ℕ × ℕ) (hb : b ∈ ds4Rects plus X p) (k : ℕ) (hk : k ∈ E) :
      srRow X A b k ≤ srHeight X p₀ A b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ ds4Rects plus X p, R X p b α
  have hrectSum : gridMean (P X) E rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((ds4Rects plus X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) E (ds4Rects plus X p) (fun _ => 1) (R X p)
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
  have htype : gridMean (P X) E (T X p) ≤ 3 * x X ^ (1 - srEps p₀) :=
    (Rows.gridMean_mono (P X) hEupper _).trans
      ((htypeI X hxi A hAne hA.1).trans (typeI_budget hX3 hA))
  have hWbad : gridMean (P X) E (dsWhat W X) ≤ 8 * x X ^ (1 - srEps p₀) := by
    have heq : dsWhat W X = fun α => T X p α + rectSum α :=
      funext (hdecomp X hxd)
    rw [heq]
    linarith only [Rows.gridMean_add_le (P X) E (T X p) rectSum, htype, hrectSum]
  have hbadMixed : srAvg X E (dsMixed (Fp X) W X) ≤ gap * x X := by
    have hFbad : gridMean (P X) E (Fp X) ≤ CF * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (Fp X)).trans hF
    have hbudget : (8 * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀) ≤ x X := calc
      _ ≤ x X ^ srEps p₀ * x X ^ (1 - srEps p₀) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (8 * CF / gap ^ 2))
            (sq_nonneg _)).trans hlogbudget)
          (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx, show srEps p₀ + (1 - srEps p₀) = 1 by ring, Real.rpow_one]
    have hnonneg : 0 ≤ srAvg X E (dsMixed (Fp X) W X) := by
      unfold srAvg dsMixed
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    apply (sq_le_sq₀ hnonneg (by positivity)).mp
    calc
      _ ≤ (CF * x X * L X ^ 2) * (8 * x X ^ (1 - srEps p₀)) :=
        (mixed_average_sq_le (Fp X) W X E).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) E (dsWhat W X)) (by positivity))
      _ = (gap ^ 2 * x X) * ((8 * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - srEps p₀)) := by
        field_simp [hgap.ne']
      _ ≤ (gap ^ 2 * x X) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X E (dsMixed (Fp X) W X) + srAvg X G (dsMixed (Fp X) W X) =
      srAvg X U (dsMixed (Fp X) W X) := by
    simp only [srAvg, E, ← add_div, sum_sdiff hG]
  have hgoodMixed : gap * x X ≤ srAvg X G (dsMixed (Fp X) W X) := by
    linarith only [hsplit, hbadMixed, hU]
  have hprime : (gap * x X) ^ 2 ≤ gridMean (P X) G (Fp X) * (CW * x X * L X ^ 2) := calc
    _ ≤ srAvg X G (dsMixed (Fp X) W X) ^ 2 := pow_le_pow_left₀ (by positivity) hgoodMixed 2
    _ ≤ gridMean (P X) G (Fp X) * gridMean (P X) G (dsWhat W X) :=
      mixed_average_sq_le (Fp X) W X G
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Rows.gridMean_mono (P X) (hG.trans hUgrid) _).trans hW)
      (Rows.gridMean_nonneg (P X) G (Fp X))
  by_contra! hnone
  have hcover : gridMean (P X) G (Fp X) ≤ (4 * L X ^ 2) * (x X / L X ^ 5) := calc
    _ ≤ ∑ b ∈ ds4Rects plus X p, gridMean (P X) (dsGood (Fp X) X p₀ e A b) (Fp X) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ ds4Rects plus X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((ds4Rects plus X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig : 4 * CW / gap ^ 2 < L X := by linarith only [hLlarge X hxf]
  have hsmall : ((4 * L X ^ 2) * (x X / L X ^ 5)) * (CW * x X * L X ^ 2) <
      (gap * x X) ^ 2 := calc
    _ = 4 * CW * x X ^ 2 / L X := by field_simp [hL.ne']
    _ < _ := (div_lt_iff₀ hL).mpr (by
      calc
        _ < (L X * gap ^ 2) * x X ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hgap)).mp hbig) (sq_pos_of_pos hx)
        _ = _ := by ring)
  exact (not_lt_of_ge hprime) ((mul_le_mul_of_nonneg_right hcover (by positivity)).trans_lt hsmall)

/-- After the three spectral losses the usable set of the factor keeps the mixed mass `c x/2`. -/
theorem usable_mass (W : DSWeight) (p : DS4Params) (Fp : ℕ → ℝ → ℂ) (e c CF CW : ℝ)
    (hc : 0 < c) (hCF : 0 < CF) (hCW : 0 < CW) (he : e ≤ 2 * srEps p.primeSide)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2)
    (hLow : sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (Fp X) ≤
        x X ^ (1 - (1 / 200 : ℝ))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p A →
      c * x X * m A ≤ srAvg X (grid (P X))
        (fun k => dsMixed (Fp X) W X k * ‖gridFourier (Aℤ A) (P X) k‖) →
      c * x X / 2 ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) := by
  let p₀ := p.primeSide
  let b := c / 8
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xn, hXn, hNormAt⟩ := hFn
  obtain ⟨Xw, _, hWeightAt⟩ := hWn
  obtain ⟨Xl, _, hLowAt⟩ := hLow
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (srEps p₀) (eps_pos p₀)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge ((CF + CW) / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (8 * CW / b ^ 2) (1 / 100) 12 (by norm_num)
  obtain ⟨Xc, _, hBudgetLow⟩ := ps_log_budget_of (CW / b ^ 2) (1 / 200) 2 (by norm_num)
  let X₁ := max Xn (max Xw (max Xl (max Xe (max Xg (max Xb Xc)))))
  refine ⟨X₁, hXn.trans (le_max_left _ _), fun X hX A hA hTestAt => ?_⟩
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxl, hxe, hxg, hxb, hxc⟩ := hX
  have hX3 : 3 ≤ X := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := hA.2
  have hm := target_card_pos hX3 hA
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hBmin : 1 ≤ srBmin X p₀ :=
    Real.one_le_rpow (one_le_x hX3) (by rw [nu_eq p]; norm_num)
  have hF := hNormAt X hxn
  have hWhat := hWeightAt X hxw
  let mixed := dsMixed (Fp X) W X
  let test (k : ℕ) := mixed k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : c * x X ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A := by ring
      _ ≤ _ := hTestAt
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test, mixed]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ mixed k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg' _ W X k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p₀ ≤ B_k X k
  let upper := srUpper X A (srBmin X p₀)
  let small := upper.filter fun k =>
    ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside mixed ≤ (CF + CW) * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (Fp X)).trans hF
      refine (mixed_avg_sq_le' hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans ?_)
      have hprod : CF * CW ≤ (CF + CW) ^ 2 := by nlinarith only [hCF, hCW]
      calc
        CF * x X * L X ^ 2 * (CW * x X * L X ^ 2) = (CF * CW) * (x X * L X ^ 2) ^ 2 := by ring
        _ ≤ (CF + CW) ^ 2 * (x X * L X ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = _ := by ring
    have hlog : (CF + CW) / b ≤ L X ^ 3 := (hLogAt X hxg).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * mixed k) := by
        refine avg_le' fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg' _ W X k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside mixed := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * ((CF + CW) * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = (CF + CW) * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * CW / b ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * CW / b ^ 2 by positivity)] using hBudget X hxb
  have hEnergyBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (CW * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * CW / b ^ 2) * L X ^ 12) * (b ^ 2 * x X) := by
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) := by
    have hbl : (CW / b ^ 2) * L X ^ 2 ≤ x X ^ (1 / 200 : ℝ) := by
      simpa only [abs_of_pos (show 0 < CW / b ^ 2 by positivity)] using hBudgetLow X hxc
    refine (hLowAt X hxl A hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      x X ^ (1 - (1 / 200 : ℝ)) * (CW * L X ^ 2) =
          b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * ((CW / b ^ 2) * L X ^ 2)) := by
        field_simp [hb.ne']
      _ ≤ b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * x X ^ (1 / 200 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 - (1 / 200 : ℝ) + 1 / 200 = 1 by ring, Real.rpow_one]
  have hε := eps_le p
  have hSmallEnergy : gridMean (P X) small (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) :=
    (small_mean_le (Fp X) hX3 he (by rw [nu_eq p]; linarith only [hε])
      (by linarith only [hε, a_gt p]) hCard
      (hEnergyAt X hxe A hNonempty hA.1 _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hUpperGrid) hWhat
        hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add' X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add' X _ _ (fun k => srBmin X p₀ ≤ B_k X k)
  have hSplitUsable : srAvg X (dsUsable (Fp X) X p₀ e A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add' X _ _ (fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖)
  have hUsableBound := avg_le' (X := X) (E := dsUsable (Fp X) X p₀ e A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  change _ ≤ srAvg X (dsUsable (Fp X) X p₀ e A) mixed
  have hcx : 0 < c * x X := mul_pos hc hx
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound, hcx]

end

end Goldbach.FewPairsDS4
