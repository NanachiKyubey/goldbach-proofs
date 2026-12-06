import Goldbach.DoubleSieveClosingAuxRows

/-! Module F of the double sieve: weighted Schur for abstract rectangles and concentration of the
mass of an arbitrary whole factor on the good rows of one rectangle (the stage-4 file
`SieveRange4ClosingAuxMass` for `dsRects plus`, `dsUsable` and a factor with norm constant `C_F`;
the weight norm constant is that of `dsNorm`). -/

namespace Goldbach

open Finset DoubleSieveClosing
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos eps_pos)
open scoped Classical

noncomputable section

namespace DoubleSieveClosing

lemma usable_subset_upper (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) :
    dsUsable F X p₀ e A ⊆ srUpper X A (srBmin X p₀) := filter_subset _ _

lemma upper_subset_grid (X : ℕ) (A : Finset ℕ) (b : ℝ) : srUpper X A b ⊆ grid (P X) :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma usable_subset_grid (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) :
    dsUsable F X p₀ e A ⊆ grid (P X) :=
  (usable_subset_upper F X p₀ e A).trans (upper_subset_grid X A _)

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
theorem ds_bad_rectangle {plus : Bool} (hSizes : dsRectSizes plus) (R : DSRectangle)
    (hModes : dsModes plus R) (p : DSParams) :
    sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
      ∀ b ∈ dsRects plus X p, ∀ E : Finset ℕ, E ⊆ srSpec X A →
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

lemma eventually_L_ge (C : ℝ) : sr2Eventually fun X => C ≤ L X := by
  obtain ⟨X₀, hlarge⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop C).natCast_atTop
  refine ⟨max 3 X₀, le_max_left _ _, fun X hX => ?_⟩
  have hlog : C ≤ Real.log (x X) := hlarge X ((le_max_right _ _).trans hX)
  have hx := x_pos ((le_max_left _ _).trans hX)
  have hmono := Real.log_le_log hx (show x X ≤ 2 * x X by linarith only [hx])
  unfold L
  linarith only [hlog, hmono]

private lemma typeI_budget {X : ℕ} {p : DSParams} {A : Finset ℕ}
    (hX : 3 ≤ X) (hA : dsTargets X p A) :
    x X ^ (1 + 4 * srEps p.primeSide) *
        (x X ^ (dsTheta + 2 * srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A) ≤
      3 * x X ^ (1 - srEps p.primeSide) := by
  let p₀ := p.primeSide
  have hx := x_pos hX
  have hr : srR p₀ ≤ 1 / 60 := r_le_cap p
  have hgap : 4 * srR p₀ ≤ p.a - dsTheta := four_mul_r_le_gap p
  have hε : srEps p₀ ≤ 1 / 60000 := eps_le p
  have ha : (1 / 8 : ℝ) < p.a :=
    (by norm_num [dsTheta] : (1 / 8 : ℝ) < dsTheta).trans p.gap
  have hquot (u v M : ℝ) (hM : x X ^ v ≤ M) (hmargin : u - v ≤ -5 * srEps p₀) :
      x X ^ u / M ≤ x X ^ (-5 * srEps p₀) := calc
    _ ≤ x X ^ u / x X ^ v := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hM
    _ = x X ^ (u - v) := (Real.rpow_sub hx _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX) hmargin
  have hfirst := hquot (dsTheta + 2 * srR p₀) p.a (m A) (target_card_lower hA) (by
    unfold srEps srLambda
    linarith only [hgap, r_pos p₀])
  have hsecond : 1 / srBmin X p₀ ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 (srNu p₀ / 2) (srBmin X p₀) le_rfl (by
      rw [nu_eq p]
      linarith only [hε])
  have hthird : 1 / m A ≤ x X ^ (-5 * srEps p₀) := by
    simpa only [Real.rpow_zero] using hquot 0 p.a (m A) (target_card_lower hA) (by
      linarith only [ha, hε])
  calc
    _ ≤ x X ^ (1 + 4 * srEps p₀) * (3 * x X ^ (-5 * srEps p₀)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond, hthird]) (by positivity)
    _ = 3 * (x X ^ (1 + 4 * srEps p₀) * x X ^ (-5 * srEps p₀)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, show 1 + 4 * srEps p₀ + -5 * srEps p₀ = 1 - srEps p₀ by ring]

lemma mixed_average_sq_le (F : ℝ → ℂ) (W : DSWeight) (X : ℕ) (E : Finset ℕ) :
    srAvg X E (dsMixed F W X) ^ 2 ≤
      gridMean (P X) E F * gridMean (P X) E (dsWhat W X) := by
  unfold srAvg dsMixed gridMean
  rw [div_pow, div_mul_div_comm, ← pow_two (P X : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq E
    (fun k => ‖F (α_k X k)‖) (fun k => ‖dsWhat W X (α_k X k)‖)) (sq_nonneg _)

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

/-- Mixed mass `≥ 2·gap·x` on the usable set forces one rectangle whose good rows carry
factor mass `≥ x/L^5`. Generic in the factor `Fp` (norm constant `CF`), the weight `W`
(norm constant `CW`) and the decomposition `T + Σ R`. -/
theorem ds_good_mass {plus : Bool} (hSizes : dsRectSizes plus) (W : DSWeight) (T : DSType)
    (R : DSRectangle) (hDecomp : dsDecomp plus W T R) (hTypeI : dsTypeMass T)
    (hModes : dsModes plus R) (p : DSParams) (Fp : ℕ → ℝ → ℂ) (e gap CF CW : ℝ)
    (hgap : 0 < gap) (hCF : 0 < CF) (hCW : 0 < CW)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2) :
    sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
      2 * (gap * x X) ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) →
      ∃ b ∈ dsRects plus X p,
        x X / L X ^ 5 ≤ gridMean (P X) (dsGood (Fp X) X p.primeSide e A b) (Fp X) := by
  let p₀ := p.primeSide
  let K := max 4 (8 * CF / gap ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xn, hXn, hnorms⟩ := hFn
  obtain ⟨Xw, _, hweight⟩ := hWn
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xd, _, hdecomp⟩ := hDecomp p
  obtain ⟨Xi, _, htypeI⟩ := hTypeI p
  obtain ⟨Xb, _, hbad⟩ := ds_bad_rectangle hSizes R hModes p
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
  let G := (dsRects plus X p).biUnion (dsGood (Fp X) X p₀ e A)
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
  have hcard : ((dsRects plus X p).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((dsRects plus X p).card : ℝ) ≤ x X ^ srEps p₀ := hcard.trans
    ((mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (8 * CF / gap ^ 2)) (sq_nonneg _)).trans
      hlogbudget)
  have hrows (b : ℕ × ℕ) (hb : b ∈ dsRects plus X p) (k : ℕ) (hk : k ∈ E) :
      srRow X A b k ≤ srHeight X p₀ A b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hk
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ dsRects plus X p, R X p b α
  have hrectSum : gridMean (P X) E rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((dsRects plus X p).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) E (dsRects plus X p) (fun _ => 1) (R X p)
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
      ((htypeI X hxi A hAne (targets_subset hA)).trans (typeI_budget hX3 hA))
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
    _ ≤ ∑ b ∈ dsRects plus X p, gridMean (P X) (dsGood (Fp X) X p₀ e A b) (Fp X) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ dsRects plus X p, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((dsRects plus X p).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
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

end DoubleSieveClosing

end
end Goldbach
