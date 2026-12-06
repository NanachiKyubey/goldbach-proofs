import Goldbach.DoubleSieveClosingAuxUsable
import Goldbach.SieveRange4Gap

/-! # Module F of the double sieve: the generic closing

* `ds_branch_of`: for an arbitrary whole factor `F` with the four properties (N) `dsWholeNorm`,
  (L) `dsWholeLow`, (E) `dsWholeEnv` with `ε ≤ e ≤ 2ε`, (Wn) `dsWholeWindow`, and an arbitrary
  decomposed weight `W`, the mixed integral against any target set is `< c x m`. This is the
  stage-4 chain `sr4_usable_mass_of`, `sr4_good_mass_of`, `sr4_bad_rectangle_of`,
  `sr4_fine_rows_of`, `sr4_witness_mass_of`, `sr4_no_subset_of`, run by contradiction for one
  target set. New in the last step: the window bound carries `x^{-1/8}`, absorbed since
  `2λ ≤ 1/300 < 1/8`.
* `ds_no_subset_of`, `ds_cover_of`: the two-branch test and the covering by four lower quarters.
* `ds_target_of_certificate_of`: everything else as hypotheses. -/

namespace Goldbach

open Finset DoubleSieveClosing
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos)
open scoped Classical

noncomputable section

/-- The generic branch: a whole factor with (N), (L), (E), (Wn) against a decomposed weight. -/
theorem ds_branch_of : ds_branch := by
  intro F St e plus W T R c hc he hN hLow hEnv hWin hSizes hNorm hDecomp hModes hTypeI p
  let p₀ := p.primeSide
  obtain ⟨CF, hCF, hFn⟩ := hN
  obtain ⟨CW, hCW, hWn⟩ := hNorm
  obtain ⟨Xu, hXu, husable⟩ := ds_usable_mass W p (fun X => F X p) (e p) c CF CW hc hCF hCW
    (he p).2 (hFn p) hWn (hLow p)
  obtain ⟨Xg, _, hgood⟩ := ds_good_mass hSizes W T R hDecomp hTypeI hModes p (fun X => F X p)
    (e p) (c / 4) CF CW (by positivity) hCF hCW (hFn p) hWn
  obtain ⟨Xt, _, hwitness⟩ := ds_witness_mass hSizes p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xe, _, henv⟩ := hEnv p
  obtain ⟨C, K, hC, hwindow⟩ := hWin
  have hlam : srLambda p₀ ≤ 1 / 600 := by
    have h := r_le_cap p
    unfold srLambda
    linarith only [h]
  have hgapWidth : 0 < srR p₀ - 2 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  have hgapClose : 0 < srR p₀ - 4 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  have hgapEnd : 0 < 1 / 8 - 2 * srLambda p₀ := by linarith only [hlam]
  obtain ⟨Xw, _, hwidthLarge⟩ := ps_log_budget_of 8 _ 0 hgapWidth
  obtain ⟨Xc, _, hcloseLarge⟩ := ps_log_budget_of (16 * C) _ (K + 5) hgapClose
  obtain ⟨Xd, _, hendLarge⟩ := ps_log_budget_of (4 * C) _ (K + 5) hgapEnd
  refine ⟨max Xu (max Xg (max Xt (max Xs (max Xe (max Xw (max Xc Xd)))))),
    hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxu, hxg, hxt, hxs, hxe, hxw, hxc, hxd⟩ := hX
  have hX3 := hXu.trans hxu
  have hx := x_pos hX3
  have hL := L_pos X
  by_contra hcon
  have hcon' := le_of_not_gt hcon
  have hU := husable X hxu A hA hcon'
  obtain ⟨b, hb, hmass⟩ := hgood X hxg A hA (by linarith only [hU])
  let G := dsGood (F X p) X p₀ (e p) A b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ dsUsable (F X p) X p₀ (e p) A := filter_subset _ _
  have hrows : ∀ k ∈ G, srHeight X p₀ A b.2 ≤ srRow X A b k := fun k hk => (mem_filter.mp hk).2
  have hmassPos : 0 < gridMean (P X) G (F X p) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hd, hspan, hmassW⟩ := hwitness X hxt A hA b hb (F X p) G hrows hmassPos
  let d := (tripleQuot τ).natAbs
  change 1 ≤ d at hd
  change d * b.2 ≤ X at hspan
  change srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X p) ≤
    gridMean (P X) (srWitness X G d w) (F X p) at hmassW
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  change x X ^ srR p₀ / 2 < (b.2 : ℝ) at hNlower
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hdX : d ≤ X :=
    (by simpa only [mul_one] using Nat.mul_le_mul_left d hN : d ≤ d * b.2).trans hspan
  let u := x X ^ (2 * srLambda p₀)
  have hpow : 0 < u := Real.rpow_pos_of_pos hx _
  have hΓ : srGamma X p₀ = 2 * u := by
    rw [srGamma, srDiv, srV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓone : 1 ≤ srGamma X p₀ := by
    rw [hΓ]
    have h := Real.one_le_rpow (one_le_x hX3)
      (show 0 ≤ 2 * srLambda p₀ by linarith only [lambda_pos p₀])
    linarith only [h]
  have hwidthBudget : 8 * u ≤ x X ^ srR p₀ := calc
    _ ≤ x X ^ (srR p₀ - 2 * srLambda p₀) * u :=
      mul_le_mul_of_nonneg_right (by simpa using hwidthLarge X hxw) hpow.le
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hwpos : 0 < w := by
    change 0 < srGamma X p₀ / (b.2 : ℝ)
    rw [hΓ]
    positivity
  have hwle : w ≤ 1 / 2 :=
    (div_le_iff₀ hNr).mpr (by rw [hΓ]; linarith only [hNlower, hwidthBudget])
  have hstepWidth : (d : ℝ) / x X ≤ w := calc
    _ ≤ 1 / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      rw [one_mul]
      unfold x
      exact_mod_cast hspan)
    _ ≤ w := div_le_div_of_nonneg_right hΓone hNr.le
  have hcomp (k : ℕ) (hk : k ∈ G) : ‖F X p (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖ := by
    obtain ⟨hkUpper, hSize⟩ := mem_filter.mp (hG hk)
    obtain ⟨_, hkB⟩ := mem_filter.mp hkUpper
    have hStep := henv X hxe k (usable_subset_grid _ X p₀ (e p) A (hG hk)) hkB d hd hdX
    have hTriangle := norm_add_le (F X p (α_k X k) - St X d (α_k X k)) (St X d (α_k X k))
    rw [sub_add_cancel] at hTriangle
    linarith only [hStep, hTriangle, hSize]
  have hstep := hwindow X d hX3 hd hdX w G (F X p) hwpos.le hwle
    (hG.trans (usable_subset_grid _ X p₀ (e p) A)) hcomp
  rw [max_eq_left hstepWidth] at hstep
  have hlower : x X / (2 * u * L X ^ 5) ≤ gridMean (P X) (srWitness X G d w) (F X p) := calc
    _ = srV X p₀ / (2 * srDiv X p₀) * (x X / L X ^ 5) := by
      have hinv : srV X p₀ / (2 * srDiv X p₀) = 1 / (2 * u) := by
        rw [← hΓ, srGamma, one_div_div]
      rw [hinv]
      field_simp
    _ ≤ srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X p) :=
      mul_le_mul_of_nonneg_left hmass (by unfold srV srDiv; positivity)
    _ ≤ _ := hmassW
  -- the roughness term `x^{-1/8}` costs at most half of the lower bound
  let t := x X ^ (-(1 / 8 : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have hLK : 0 < L X ^ K := pow_pos hL K
  have hL5 : 0 < L X ^ 5 := pow_pos hL 5
  have hkey : x X ^ (1 / 8 - 2 * srLambda p₀) * t * u = 1 := by
    dsimp only [t, u]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx,
      show 1 / 8 - 2 * srLambda p₀ + -(1 / 8) + 2 * srLambda p₀ = 0 by ring, Real.rpow_zero]
  have hend : 4 * C * (L X ^ K * L X ^ 5) ≤ x X ^ (1 / 8 - 2 * srLambda p₀) := by
    have h := hendLarge X hxd
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 4 * C), pow_add] at h
  have hendTerm : C * x X * L X ^ K * t ≤ x X / (4 * u * L X ^ 5) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      C * x X * L X ^ K * t * (4 * u * L X ^ 5) =
          x X * ((4 * C * (L X ^ K * L X ^ 5)) * t * u) := by ring
      _ ≤ x X * (x X ^ (1 / 8 - 2 * srLambda p₀) * t * u) := by gcongr
      _ = x X := by rw [hkey, mul_one]
  have hhalf : x X / (2 * u * L X ^ 5) = 2 * (x X / (4 * u * L X ^ 5)) := by
    field_simp
    ring
  have hmain : x X / (4 * u * L X ^ 5) ≤ C * x X * L X ^ K * w := by
    have h1 := hlower.trans hstep
    have h2 : C * x X * L X ^ K * (w + t) = C * x X * L X ^ K * w + C * x X * L X ^ K * t := by
      ring
    linarith only [h1, h2, hendTerm, hhalf]
  have hwval : w = 2 * u / (b.2 : ℝ) := by
    change srGamma X p₀ / (b.2 : ℝ) = _
    rw [hΓ]
  have hNbound : (b.2 : ℝ) ≤ 8 * C * (L X ^ K * L X ^ 5) * (u * u) := by
    rw [hwval] at hmain
    have h3 : x X * (b.2 : ℝ) ≤ x X * (8 * C * (L X ^ K * L X ^ 5) * (u * u)) := by
      have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * u * L X ^ 5)).mp hmain
      have h5 : C * x X * L X ^ K * (2 * u / (b.2 : ℝ)) * (4 * u * L X ^ 5) * (b.2 : ℝ) =
          x X * (8 * C * (L X ^ K * L X ^ 5) * (u * u)) := by
        field_simp
        ring
      have h6 := mul_le_mul_of_nonneg_right h4 hNr.le
      rw [h5] at h6
      linarith only [h6]
    exact le_of_mul_le_mul_left h3 hx
  have huu : u * u = x X ^ (4 * srLambda p₀) := by
    dsimp only [u]
    rw [← Real.rpow_add hx]
    ring_nf
  have hclose : 16 * C * (L X ^ K * L X ^ 5) ≤ x X ^ (srR p₀ - 4 * srLambda p₀) := by
    have h := hcloseLarge X hxc
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 16 * C), pow_add] at h
  have hcloseBound : 8 * C * (L X ^ K * L X ^ 5) * (u * u) ≤ x X ^ srR p₀ / 2 := by
    rw [huu]
    have h7 := mul_le_mul_of_nonneg_right hclose (Real.rpow_nonneg hx.le (4 * srLambda p₀))
    rw [← Real.rpow_add hx, sub_add_cancel] at h7
    linarith only [h7]
  exact (not_le_of_gt hNlower) (hNbound.trans hcloseBound)

theorem ds_no_subset_of : ds_no_subset := by
  intro τm τp c hc hTest hD1 hD2 H p
  obtain ⟨X₁, hX₁, h1⟩ := hTest H p
  obtain ⟨X₂, _, h2⟩ := hD1 p
  obtain ⟨X₃, _, h3⟩ := hD2 p
  refine ⟨max X₁ (max X₂ X₃), hX₁.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  simp only [max_le_iff] at hX
  have a1 := h1 X hX.1 A hA
  have a2 := h2 X hX.2.1 A hA
  have a3 := h3 X hX.2.2 A hA
  linarith

theorem ds_cover_of : ds_cover := by
  intro a X₁ ha hT
  let X₀ := max X₁ 4
  refine ⟨(X₀ : ℝ) + 1 + (1 + 4 * (2 : ℝ) ^ a), by positivity, fun X hX3 => ?_⟩
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXa : (1 : ℝ) ≤ (X : ℝ) ^ a := Real.one_le_rpow hXr ha
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  by_cases hbig : X₀ ≤ X
  · have hX1 : X₁ ≤ X := (le_max_left _ _).trans hbig
    have hX4 : 4 ≤ X := (le_max_right _ _).trans hbig
    obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = X + X / 4 := ⟨_, rfl⟩
    obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = Y1 + Y1 / 4 := ⟨_, rfl⟩
    obtain ⟨Y3, hY3⟩ : ∃ Y3, Y3 = Y2 + Y2 / 4 := ⟨_, rfl⟩
    have hfour : 2 * X ≤ Y3 + Y3 / 4 := by
      by_cases h10 : 10 ≤ X
      · omega
      · have hX9 : X ≤ 9 := by omega
        clear hT hXa hXr hbig hX1 hX3
        interval_cases X <;> omega
    have key : ∀ (Z n : ℕ), n ∈ sumFailures X → Z < n → n ≤ Z + Z / 4 → n ∈ dsTargetSet Z := by
      intro Z n hn hZ1 hZ2
      have h := Exc.mem_sumFailures.mp hn
      exact mem_filter.mpr ⟨Exc.mem_sumFailures.mpr ⟨⟨hZ1.le, by omega⟩, h.2⟩, hZ1, hZ2⟩
    have hsub : sumFailures X ⊆
        insert X (dsTargetSet X ∪ dsTargetSet Y1 ∪ dsTargetSet Y2 ∪ dsTargetSet Y3) := by
      intro n hn
      have h := (Exc.mem_sumFailures.mp hn).1
      rw [mem_insert]
      by_cases h0 : n = X
      · exact Or.inl h0
      right
      simp only [mem_union]
      by_cases h1 : n ≤ X + X / 4
      · exact Or.inl (Or.inl (Or.inl (key X n hn (by omega) h1)))
      by_cases h2 : n ≤ Y1 + Y1 / 4
      · exact Or.inl (Or.inl (Or.inr (key Y1 n hn (by omega) h2)))
      by_cases h3 : n ≤ Y2 + Y2 / 4
      · exact Or.inl (Or.inr (key Y2 n hn (by omega) h3))
      · exact Or.inr (key Y3 n hn (by omega) (by omega))
    have hc : ∀ Z : ℕ, X ≤ Z → Z ≤ 2 * X →
        ((dsTargetSet Z).card : ℝ) ≤ (2 : ℝ) ^ a * (X : ℝ) ^ a := by
      intro Z hZ1 hZ2
      have h' : ((dsTargetSet Z).card : ℝ) < x Z ^ a := Nat.lt_ceil.mp (hT Z (hX1.trans hZ1))
      have hZr : (Z : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hZ2
      have h2 : x Z ^ a ≤ (2 * (X : ℝ)) ^ a :=
        Real.rpow_le_rpow (by unfold x; positivity) (by unfold x; exact hZr) ha
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
      linarith
    have hcard : (sumFailures X).card ≤ 1 + ((dsTargetSet X).card + (dsTargetSet Y1).card +
        (dsTargetSet Y2).card + (dsTargetSet Y3).card) := by
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      have u1 := card_union_le (dsTargetSet X ∪ dsTargetSet Y1 ∪ dsTargetSet Y2) (dsTargetSet Y3)
      have u2 := card_union_le (dsTargetSet X ∪ dsTargetSet Y1) (dsTargetSet Y2)
      have u3 := card_union_le (dsTargetSet X) (dsTargetSet Y1)
      omega
    have c0 := hc X le_rfl (by omega)
    have c1 := hc Y1 (by omega) (by omega)
    have c2 := hc Y2 (by omega) (by omega)
    have c3 := hc Y3 (by omega) (by omega)
    have hcardR : ((sumFailures X).card : ℝ) ≤ 1 + (((dsTargetSet X).card : ℝ) +
        (dsTargetSet Y1).card + (dsTargetSet Y2).card + (dsTargetSet Y3).card) := by
      exact_mod_cast hcard
    have hX0 : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hX0 (by linarith : (0 : ℝ) ≤ (X : ℝ) ^ a)]
  · have hsmall : (sumFailures X).card ≤ X + 1 := by
      have h : sumFailures X ⊆ Icc X (2 * X) := by
        intro n hn
        exact mem_Icc.mpr (Exc.mem_sumFailures.mp hn).1
      refine (card_le_card h).trans ?_
      rw [Nat.card_Icc]
      omega
    have hlt : X < X₀ := not_le.mp hbig
    have hsmallR : ((sumFailures X).card : ℝ) ≤ (X₀ : ℝ) := by
      exact_mod_cast (by omega : (sumFailures X).card ≤ X₀)
    have hX0 : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hX0 (by linarith : (0 : ℝ) ≤ (X : ℝ) ^ a - 1),
      mul_nonneg h2a.le (by linarith : (0 : ℝ) ≤ (X : ℝ) ^ a)]

/-- The analytic theorem from the interfaces of the other modules (F's own three interfaces are
discharged by `ds_branch_of`, `ds_no_subset_of`, `ds_cover_of`). -/
theorem ds_target_of_certificate_of
    (hSm : ds_signs_minus) (hSp : ds_signs_plus)
    (hGap : ds_gap) (hTest : ds_mixed_test)
    (hPrime : ds_prime_whole) (hRnorm : ds_R_norm) (hRlow : ds_R_low)
    (hRenv : ds_R_envelope) (hRwin : ds_R_window)
    (hSizes : ds_rect_sizes) (hWnorm : ds_weight_norm) (hDecomp : ds_decomposition)
    (hModes : ds_rect_modes) (hTypeI : ds_typeI_mass) :
    ds_target_of_certificate := by
  have hBranch : ds_branch := ds_branch_of
  have hNo : ds_no_subset := ds_no_subset_of
  have hCover : ds_cover := ds_cover_of
  intro τm τp c hc hcert H θ hθ
  have hcert' := hcert
  obtain ⟨hOKm, hOKp, hsm, hsp, -⟩ := hcert'
  have hSignsM : dsSignsMinus τm := hSm τm hOKm hsm
  have hSignsP : dsSignsPlus τp := hSp τp hOKp hsp
  have hgap : dsGap τm τp (c / 16) := hGap τm τp c hc hcert
  have htest : dsTest τm τp (c / 16) := hTest τm τp (c / 16) hgap
  obtain ⟨hPn, hPl, hPe, hPw⟩ := hPrime H
  have hc16 : 0 < c / 16 := by positivity
  have hc32 : 0 < c / 16 / 2 := by positivity
  have heps : ∀ p : DSParams, 0 < srEps p.primeSide := by
    intro p
    have h := p.primeSide.t_lt_a
    unfold srEps srLambda srR
    linarith
  have hdead1 : dsBranchDead dsPrimeWhole (dsW τm false) (c / 16 / 2) :=
    hBranch dsPrimeWhole dsPrimeStep (fun p => srEps p.primeSide) false (dsW τm false)
      (dsTypeI τm false) (dsRect τm false) (c / 16 / 2) hc32
      (fun p => ⟨le_rfl, by have := heps p; linarith⟩)
      hPn hPl hPe hPw (hSizes false) ((hWnorm τm).1 hSignsM) (hDecomp τm false)
      (hModes τm hOKm false) (hTypeI τm hOKm false)
  have hdead2 : dsBranchDead (dsRWhole τm) (dsW τp true) (c / 16 / 2) :=
    hBranch (dsRWhole τm) (dsRStep τm) (fun p => 2 * srEps p.primeSide) true (dsW τp true)
      (dsTypeI τp true) (dsRect τp true) (c / 16 / 2) hc32
      (fun p => ⟨by have := heps p; linarith, le_rfl⟩)
      (hRnorm τm hOKm) (hRlow H τm hOKm) (hRenv τm hOKm) (hRwin H τm hOKm)
      (hSizes true) ((hWnorm τp).2 hSignsP) (hDecomp τp true)
      (hModes τp hOKp true) (hTypeI τp hOKp true)
  have hno := hNo τm τp (c / 16) hc16 htest hdead1 hdead2 H
  have hthird : dsTheta < 1 / 3 := by norm_num [dsTheta]
  let p : DSParams := ⟨min θ (1 / 3), lt_min hθ hthird, min_le_right _ _⟩
  obtain ⟨X₁, -, hX⟩ := hno p
  have hcard : ∀ X : ℕ, X₁ ≤ X → (dsTargetSet X).card < ⌈x X ^ p.a⌉₊ := by
    intro X hXX
    by_contra hcon
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (not_lt.mp hcon)
    exact hX X hXX A ⟨hA, hAc⟩
  have ha0 : 0 ≤ p.a := by
    have h := p.gap
    have h2 : (0 : ℝ) < dsTheta := by norm_num [dsTheta]
    linarith
  obtain ⟨C, hC, hE⟩ := hCover p.a X₁ ha0 hcard
  refine ⟨C, hC, fun X hX3 => (hE X hX3).trans ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left θ (1 / 3))) hC.le

end

end Goldbach
