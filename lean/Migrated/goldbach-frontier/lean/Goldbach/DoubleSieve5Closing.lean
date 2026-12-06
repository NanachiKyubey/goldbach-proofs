import Goldbach.DoubleSieve5ClosingAuxMass
import Goldbach.DoubleSieve5ClosingAuxUsable
import Goldbach.DoubleSieve5Compare
import Goldbach.DoubleSieveClosing

/-! The generic DS5 branch, the dyadic covering and the analytic join on
abstract admissible weights and a centered model gap. -/

namespace Goldbach

open Finset DS5Plan DoubleSieve5Closing
open DoubleSieveClosing (usable_subset_grid)
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos)
open scoped Classical

noncomputable section

/-- The generic DS5 branch with the ordinary Type I and extra squared-mass
allowances on the upper spectrum. -/
theorem ds5_branch_of : DS5Plan.branch := by
  intro F St W T E R bs c hc hWhole hNorm p hDecomp hTypeI hExtra hSizes hModes
  let p₀ := p.primeSide
  obtain ⟨CF, hCF, hFn⟩ := hWhole.norm
  obtain ⟨CW, hCW, hWn⟩ := hNorm
  obtain ⟨e, he⟩ := hWhole.envelope
  obtain ⟨_, heUpper, Xe, _, henv⟩ := he p
  obtain ⟨Xu, hXu, husable⟩ := ds5_usable_mass W p (fun X => F X p) (e p) c CF CW hc hCF hCW
    heUpper (hFn p) hWn (hWhole.low p)
  obtain ⟨Xg, _, hgood⟩ := ds5_good_mass p hSizes hDecomp hTypeI hExtra hModes (fun X => F X p)
    (e p) (c / 4) CF CW (by positivity) hCF hCW (hFn p) hWn
  obtain ⟨Xt, _, hwitness⟩ := ds5_witness_mass p hSizes
  obtain ⟨Xs, _, hsizes⟩ := hSizes
  obtain ⟨C, K, hC, hwindow⟩ := hWhole.window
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
  rw [← r_eq p] at hNlower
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

/-- Four lower quarters and the left endpoint cover the dyadic failure set. -/
theorem ds5_cover_of : ds_cover := ds_cover_of

/-- A positive centered gap is incompatible with a target set of the
prescribed cardinality when all three weights are admissible. -/
theorem ds5_no_subset_of
    {M Wp Qp R₁ R₂ ρ₁ ρ₂ : DSWeight} {p : Params} {c : ℝ} (hc : 0 < c)
    (hGap : centeredGap M Wp Qp R₁ R₂ ρ₁ ρ₂ c)
    (hPrime : WholeOK (fun X p => srF₀ X p.primeSide) dsPrimeStep)
    (hWhole₁ : WholeOK (whole R₁ ρ₁) (step R₁ ρ₁))
    (hWhole₂ : WholeOK (whole R₂ ρ₂) (step R₂ ρ₂))
    (hM : DS5Plan.Admissible M p) (hP : DS5Plan.Admissible Wp p) (hQ : DS5Plan.Admissible Qp p) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ DS5Plan.Targets X p A := by
  have hBranch {F : Whole} {St : DSStep} {W : DSWeight}
      (hF : WholeOK F St) (hW : DS5Plan.Admissible W p) :
      sr2Eventually fun X => ∀ A : Finset ℕ, DS5Plan.Targets X p A →
        Mixed F W X p A < (c / 3) * x X * m A := by
    obtain ⟨hn, T, E, R, bs, hD, hT, hE, hB, hModes⟩ := hW
    exact ds5_branch_of F St W T E R bs (c / 3) (by positivity) hF hn p hD hT hE hB hModes
  obtain ⟨X₀, hX₀, hTest⟩ := ds5_three_branch_mixed_test M Wp Qp R₁ R₂ ρ₁ ρ₂ c hGap p
  obtain ⟨X₁, _, h₁⟩ := hBranch hPrime hM
  obtain ⟨X₂, _, h₂⟩ := hBranch hWhole₁ hP
  obtain ⟨X₃, _, h₃⟩ := hBranch hWhole₂ hQ
  refine ⟨max X₀ (max X₁ (max X₂ X₃)), hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := hX
  linarith only [hTest X hx₀ A hA, h₁ X hx₁ A hA, h₂ X hx₂ A hA, h₃ X hx₃ A hA]

/-- A DS5 certificate with positive margin implies the target once the
admissibility, prime whole-factor and centered model-gap inputs hold. -/
theorem ds5_target_of_certificate_of
    (hPrime : DS5Plan.primeWhole) (hAdmissible : DS5Plan.admissibleWeights)
    (hModel : DS5Plan.modelGapOfCertificate) : DS5Plan.certificateJoin := by
  intro M Wp Qp c hc hcert H θ hθ
  have hθ' : DS5Plan.theta < θ := hθ
  have hcap : DS5Plan.theta < (1 / 6 : ℝ) := by norm_num [DS5Plan.theta]
  obtain ⟨a, ha, hau⟩ := exists_between (lt_min hθ' hcap)
  obtain ⟨haθ, haSixth⟩ := lt_min_iff.mp hau
  obtain ⟨p, hpa, hM, hP, hQ⟩ :=
    hAdmissible H M Wp Qp hcert.layout.1 hcert.layout.2.1 hcert.layout.2.2.1 a ha haSixth
  obtain ⟨R₁, R₂, ρ₁, ρ₂, hWhole₁, hWhole₂, hGap⟩ := hModel H M Wp Qp c hc hcert
  obtain ⟨X₀, _, hNo⟩ := ds5_no_subset_of (c := c / 16) (by positivity) hGap
    (hPrime H) hWhole₁ hWhole₂ hM hP hQ
  have hCard (X : ℕ) (hX : X₀ ≤ X) : (dsTargetSet X).card < ⌈x X ^ a⌉₊ := by
    by_contra! h
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h
    exact hNo X hX A ⟨hA, by rwa [hpa]⟩
  have ha₀ : 0 ≤ a :=
    (show 0 ≤ DS5Plan.theta by norm_num [DS5Plan.theta]).trans ha.le
  obtain ⟨C, hC, hBound⟩ := ds5_cover_of a X₀ ha₀ hCard
  refine ⟨C, hC, fun X hX => (hBound X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) haθ.le) hC.le

end

end Goldbach
