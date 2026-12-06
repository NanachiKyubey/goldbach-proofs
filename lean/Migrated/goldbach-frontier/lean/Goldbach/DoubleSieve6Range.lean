import Goldbach.DoubleSieve6RangeMass
import Goldbach.DoubleSieve5Closing

/-! The generic DS6 branch and its specialization to the frozen mixed test. -/

namespace Goldbach.DS6

open Finset
open DoubleSieveClosing (usable_subset_grid)
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos)
open scoped Classical

noncomputable section

/-- The lower-range branch from the window and row inputs at the selected record. -/
theorem ds6_branch_of (p : RangeParams) {F T E : TypeSum} {St : DSStep}
    {W : DSWeight} {R : RectSum} {bs : Boxes} {c : ℝ} (hc : 0 < c)
    (hWhole : WholeOK F St p) (hNorm : dsNorm W) (hDecomp : Decomp W T E R bs)
    (hTypeI : Thin T p) (hExtra : Thin E p) (hSizes : BoxDim bs p) (hModes : Modes R bs p) :
    sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p.a A →
      Mixed F W X A < c * x X * m A := by
  let p₀ := p.primeSide
  obtain ⟨CF, hCF, hFn⟩ := hWhole.norm
  obtain ⟨CW, hCW, hWn⟩ := hNorm
  obtain ⟨e, _, heUpper, Xe, _, henv⟩ := hWhole.envelope
  obtain ⟨Xu, hXu, husable⟩ := ds6_usable_mass W p F e c CF CW hc hCF hCW
    heUpper hFn hWn hWhole.low
  obtain ⟨Xg, _, hgood⟩ := ds6_good_mass p hSizes hDecomp hTypeI hExtra hModes F
    e (c / 4) CF CW (by positivity) hCF hCW hFn hWn
  obtain ⟨Xt, _, hwitness⟩ := ds6_witness_mass p hSizes
  obtain ⟨Xs, _, hsizes⟩ := hSizes
  obtain ⟨C, K, hC, hwindow⟩ := hWhole.window
  have hlam : srLambda p₀ ≤ 1 / 600 := by
    rw [p.lambda_eq]
    linarith only [p.r_le]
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
  let G := dsGood (F X) X p₀ e A b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ dsUsable (F X) X p₀ e A := filter_subset _ _
  have hrows : ∀ k ∈ G, srHeight X p₀ A b.2 ≤ srRow X A b k := fun k hk => (mem_filter.mp hk).2
  have hmassPos : 0 < gridMean (P X) G (F X) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hd, hspan, hmassW⟩ := hwitness X hxt A hA b hb (F X) G hrows hmassPos
  let d := (tripleQuot τ).natAbs
  change 1 ≤ d at hd
  change d * b.2 ≤ X at hspan
  change srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X) ≤
    gridMean (P X) (srWitness X G d w) (F X) at hmassW
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  rw [← p.r_eq] at hNlower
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
  have hcomp (k : ℕ) (hk : k ∈ G) : ‖F X (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖ := by
    obtain ⟨hkUpper, hSize⟩ := mem_filter.mp (hG hk)
    obtain ⟨_, hkB⟩ := mem_filter.mp hkUpper
    have hStep := henv X hxe k (usable_subset_grid _ X p₀ e A (hG hk)) hkB d hd hdX
    have hTriangle := norm_add_le (F X (α_k X k) - St X d (α_k X k)) (St X d (α_k X k))
    rw [sub_add_cancel] at hTriangle
    linarith only [hStep, hTriangle, hSize]
  have hstep := hwindow X d hX3 hd hdX w G (F X) hwpos.le hwle
    (hG.trans (usable_subset_grid _ X p₀ e A)) hcomp
  rw [max_eq_left hstepWidth] at hstep
  have hlower : x X / (2 * u * L X ^ 5) ≤ gridMean (P X) (srWitness X G d w) (F X) := calc
    _ = srV X p₀ / (2 * srDiv X p₀) * (x X / L X ^ 5) := by
      have hinv : srV X p₀ / (2 * srDiv X p₀) = 1 / (2 * u) := by
        rw [← hΓ, srGamma, one_div_div]
      rw [hinv]
      field_simp
    _ ≤ srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X) :=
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

/-- The whole transform in a physical DS6 branch at a fixed prime-side proxy. -/
def Branch.wholeTransform (b : Branch) (p : SRParams) : TypeSum :=
  fun X => expSum (b.center p X) (Y X)

/-- The step-centred transform uses the same physical weight and profile. -/
def Branch.stepTransform (b : Branch) : DSStep :=
  DS5Plan.step b.whole b.profile

theorem ds6_branch_of_admissible (b : Branch) (p : RangeParams)
    (hWhole : WholeOK (b.wholeTransform p.primeSide) b.stepTransform p)
    (hWeight : Admissible b.decomposed p) :
    branchBound b p.primeSide p.a := by
  intro ε hε
  obtain ⟨hNorm, T, E, R, bs, hDecomp, hTypeI, hExtra, hSizes, hModes⟩ := hWeight
  exact ds6_branch_of p hε hWhole hNorm hDecomp hTypeI hExtra hSizes hModes

end

end Goldbach.DS6
