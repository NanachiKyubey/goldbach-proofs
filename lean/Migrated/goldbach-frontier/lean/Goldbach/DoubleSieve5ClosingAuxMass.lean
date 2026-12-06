import Goldbach.DoubleSieve5ClosingAuxRows
import Goldbach.DoubleSieveClosingAuxMass

/-! Weighted Schur for a finite box family and concentration of the whole
factor on one box's good rows, with two restricted squared-mass allowances. -/

namespace Goldbach

open Finset DS5Plan
open DoubleSieveClosing (usable_subset_upper upper_subset_grid usable_subset_grid eventually_L_ge
  mixed_average_sq_le)
open SieveRangeClosing (x_pos one_le_x L_pos lambda_pos eps_pos)
open scoped Classical

noncomputable section

namespace DoubleSieve5Closing

private lemma grid_no_wrap {X M N : ℕ} (hX : 3 ≤ X) (hprod : M * N ≤ Y X) :
    D X + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold D Y P
  push_cast
  nlinarith only [hMN, hX₁, mul_nonneg (Int.natCast_nonneg X) (sub_nonneg.mpr hX₁)]

private lemma gridMean_complex_sum_le {ι : Type*} (modulus : ℕ) (E : Finset ℕ) (I : Finset ι)
    (c : ι → ℂ) (Z : ι → ℝ → ℂ) (B : ℝ) (hZ : ∀ i ∈ I, gridMean modulus E (Z i) ≤ B) :
    gridMean modulus E (fun α => ∑ i ∈ I, c i * Z i α) ≤ (∑ i ∈ I, ‖c i‖) ^ 2 * B := by
  let phase (i : ι) : ℂ := c i / (‖c i‖ : ℂ)
  have hphase (i : ι) : ‖phase i‖ ≤ 1 := by
    dsimp only [phase]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (c i))]
    by_cases hc : ‖c i‖ = 0
    · simp [hc]
    · simp [div_self hc]
  have hterms (i : ι) : (‖c i‖ : ℂ) * phase i = c i := by
    by_cases hc : c i = 0
    · simp [phase, hc]
    · have hn : (‖c i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
      dsimp only [phase]
      rw [mul_comm, div_mul_cancel₀ _ hn]
  have hscaled (i : ι) (hi : i ∈ I) : gridMean modulus E (fun α => phase i * Z i α) ≤ B := by
    refine le_trans ?_ (hZ i hi)
    unfold gridMean
    refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hphase i)) 2
  have hsum := Rows.gridMean_weighted_sum_le modulus E I (fun i => ‖c i‖)
    (fun i α => phase i * Z i α) B (fun i _ => norm_nonneg (c i)) hscaled
  simpa only [← mul_assoc, hterms] using hsum

/-- Bad rows of any rectangle with mode decomposition: weighted Schur on each inner mode. -/
theorem ds5_bad_rectangle (p : Params) {bs : Boxes} {R : RectSum}
    (hSizes : BoxDim bs p) (hModes : Modes R bs p) :
    sr2Eventually fun X => ∀ A : Finset ℕ, DS5Plan.Targets X p A →
      ∀ b ∈ bs X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
      (∀ k ∈ E, srRow X A b k ≤ srHeight X p.primeSide A b.2) →
      gridMean (P X) E (R X p b) ≤ x X ^ (1 + 9 * srEps p.primeSide) * srV X p.primeSide := by
  let p₀ := p.primeSide
  obtain ⟨Xs, hXs, hsizes⟩ := hSizes
  obtain ⟨Xm, _, hmodes⟩ := hModes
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
  obtain ⟨J, coeff, T, hexpand, hsides, houter, hinner⟩ := hmodes X hxm b hb
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  let B : ℝ := x X ^ srEps p₀
  have hB : 0 ≤ B := Real.rpow_nonneg hx.le _
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  let bound : ℝ := 8 * x X * B ^ 4 * srV X p₀ / srEta X ^ 2
  have hbound : 0 ≤ bound := by positivity
  let Z (h : Fin J) (j : ℕ) (α : ℝ) := bilinSum ((T h).a j) ((T h).b j) b.1 b.2 α
  have hmode (h : Fin J) (j : ℕ) :
      gridMean (P X) E (Z h j) ≤ bound := by
    have hcoeff := (hsides h).2.2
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
  have hpiece (h : Fin J) :
      gridMean (P X) E (T h).val ≤ B ^ 2 * bound := by
    obtain ⟨hTM, hTN, _⟩ := hsides h
    have heq : (T h).val = fun α => ∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) * Z h j α := by
      funext α
      simp only [Piece.val, hTM, hTN, Z]
    calc
      _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound := by
        rw [heq]
        exact Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ (Z h) bound
          hweight (fun j _ => hmode h j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hbound
        exact pow_le_pow_left₀ (sum_nonneg hweight) hinner 2
  have hscale : 8 / srEta X ^ 2 ≤ B := calc
    _ = 8 * L X ^ 10 := by
      rw [srEta]
      field_simp [hL.ne']
    _ ≤ _ := by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)] using hlogs X hxl
  have hrect : R X p b = fun α =>
      ∑ h, coeff h * (T h).val α := funext hexpand
  calc
    _ ≤ (∑ h, ‖coeff h‖) ^ 2 * (B ^ 2 * bound) := by
      rw [hrect]
      exact gridMean_complex_sum_le (P X) E _ _ _ _ (fun h _ => hpiece h)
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

/-- A mixed mass of at least `2 * gap * x X` on the usable set forces one box
whose good rows carry whole-factor mass at least `x X / L X ^ 5`. The ordinary
Type I and extra residual squares both enter the Cauchy–Schwarz bound on the
complement of the good rows. -/
theorem ds5_good_mass (p : Params) {bs : Boxes} {R : RectSum} {W : DSWeight} {T E : TypeSum}
    (hSizes : BoxDim bs p) (hDecomp : Decomp W T E R bs p) (hTypeI : Thin T p)
    (hExtra : Thin E p) (hModes : Modes R bs p) (Fp : ℕ → ℝ → ℂ) (e gap CF CW : ℝ)
    (hgap : 0 < gap) (hCF : 0 < CF) (hCW : 0 < CW)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2) :
    sr2Eventually fun X => ∀ A : Finset ℕ, DS5Plan.Targets X p A →
      2 * (gap * x X) ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) →
      ∃ b ∈ bs X p,
        x X / L X ^ 5 ≤ gridMean (P X) (dsGood (Fp X) X p.primeSide e A b) (Fp X) := by
  let p₀ := p.primeSide
  obtain ⟨Xn, hXn, hnorms⟩ := hFn
  obtain ⟨Xw, _, hweight⟩ := hWn
  obtain ⟨Xb, _, hbad⟩ := ds5_bad_rectangle p hSizes hModes
  obtain ⟨Xs, _, hsizes⟩ := hSizes
  obtain ⟨Xd, _, hdecomp⟩ := hDecomp
  obtain ⟨δI, CI, hδI, hCI, Xi, _, htypeI⟩ := hTypeI
  obtain ⟨δE, CE, hδE, hCE, Xe, _, hextra⟩ := hExtra
  let δ := min (srEps p₀) (min δI δE)
  have hδ : 0 < δ := lt_min (eps_pos p₀) (lt_min hδI hδE)
  have hδε : δ ≤ srEps p₀ := min_le_left _ _
  have hδI' : δ ≤ δI := (min_le_right _ _).trans (min_le_left _ _)
  have hδE' : δ ≤ δE := (min_le_right _ _).trans (min_le_right _ _)
  let Cbad := 4 * CI + 4 + 2 * CE
  let K := max 4 (Cbad * CF / gap ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of K δ 2 hδ
  obtain ⟨Xf, _, hLlarge⟩ := eventually_L_ge (4 * CW / gap ^ 2 + 1)
  refine ⟨max Xn (max Xw (max Xs (max Xd (max Xi (max Xe (max Xb (max Xl Xf))))))),
    hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hU
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxs, hxd, hxi, hxe, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  let U := dsUsable (Fp X) X p₀ e A
  let G := (bs X p).biUnion (dsGood (Fp X) X p₀ e A)
  let bad := U \ G
  have hG : G ⊆ U := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hBadUpper : bad ⊆ srUpper X A (srBmin X p₀) :=
    sdiff_subset.trans (usable_subset_upper _ _ _ _ _)
  have hBadSpec : bad ⊆ srSpec X A := hBadUpper.trans (filter_subset _ _)
  have hF := hnorms X hxn
  have hW := hweight X hxw
  have hUgrid : U ⊆ grid (P X) := usable_subset_grid _ _ _ _ _
  have hlogbudget : K * L X ^ 2 ≤ x X ^ δ := by
    simpa only [abs_of_nonneg hK] using hlogs X hxl
  have hcard : ((bs X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((bs X p).card : ℝ) ≤ x X ^ srEps p₀ := calc
    _ ≤ 4 * L X ^ 2 := hcard
    _ ≤ K * L X ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ x X ^ δ := hlogbudget
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX3) hδε
  have hrows (b : ℕ × ℕ) (hb : b ∈ bs X p) (k : ℕ) (hk : k ∈ bad) :
      srRow X A b k ≤ srHeight X p₀ A b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ bs X p, R X p b α
  have hrectSum : gridMean (P X) bad rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((bs X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) bad (bs X p) (fun _ => 1) (R X p)
          (x X ^ (1 + 9 * srEps p₀) * srV X p₀) (fun _ _ => zero_le_one)
          (fun b hb => hbad X hxb A hA b hb bad hBadSpec (hrows b hb))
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
  have hpower (s : ℝ) (hs : δ ≤ s) : x X ^ (1 - s) ≤ x X ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_x hX3) (sub_le_sub_left hs 1)
  have htype : gridMean (P X) bad (T X p) ≤ CI * x X ^ (1 - δ) :=
    (Rows.gridMean_mono (P X) hBadUpper _).trans
      ((htypeI X hxi A hA).trans (mul_le_mul_of_nonneg_left (hpower δI hδI') hCI.le))
  have herr : gridMean (P X) bad (E X p) ≤ CE * x X ^ (1 - δ) :=
    (Rows.gridMean_mono (P X) hBadUpper _).trans
      ((hextra X hxe A hA).trans (mul_le_mul_of_nonneg_left (hpower δE hδE') hCE.le))
  have hWbad : gridMean (P X) bad (dsWhat W X) ≤ Cbad * x X ^ (1 - δ) := by
    have heq : dsWhat W X = fun α => (T X p α + rectSum α) + E X p α :=
      funext (hdecomp X hxd)
    have hsum := Rows.gridMean_add_le (P X) bad (T X p) rectSum
    have htotal := Rows.gridMean_add_le (P X) bad (fun α => T X p α + rectSum α) (E X p)
    rw [heq]
    dsimp only [Cbad]
    linarith only [htotal, hsum, htype, hrectSum.trans (hpower _ hδε), herr]
  have hbadMixed : srAvg X bad (dsMixed (Fp X) W X) ≤ gap * x X := by
    have hFbad : gridMean (P X) bad (Fp X) ≤ CF * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (Fp X)).trans hF
    have hbudget : (Cbad * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - δ) ≤ x X := calc
      _ ≤ x X ^ δ * x X ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (Cbad * CF / gap ^ 2))
            (sq_nonneg _)).trans hlogbudget)
          (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (CF * x X * L X ^ 2) * (Cbad * x X ^ (1 - δ)) :=
        (mixed_average_sq_le (Fp X) W X bad).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) bad (dsWhat W X)) (by positivity))
      _ = (gap ^ 2 * x X) * ((Cbad * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - δ)) := by
        field_simp [hgap.ne']
      _ ≤ (gap ^ 2 * x X) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X bad (dsMixed (Fp X) W X) + srAvg X G (dsMixed (Fp X) W X) =
      srAvg X U (dsMixed (Fp X) W X) := by
    simp only [srAvg, bad, ← add_div, sum_sdiff hG]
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
    _ ≤ ∑ b ∈ bs X p, gridMean (P X) (dsGood (Fp X) X p₀ e A b) (Fp X) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ bs X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((bs X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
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

end DoubleSieve5Closing

end
end Goldbach
