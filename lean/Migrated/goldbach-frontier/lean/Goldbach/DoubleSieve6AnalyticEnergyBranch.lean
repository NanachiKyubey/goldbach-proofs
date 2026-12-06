import Goldbach.DoubleSieve6AnalyticEnergyMass
import Goldbach.DoubleSieve6PiecesRampBranch
import Goldbach.DoubleSieve6Variance
import Batteries.Tactic.OpenPrivate

/-! Close an energy branch with the same window and literal ramp as the cardinality branch. -/

namespace Goldbach.DS6

open Finset EnergyK EnergySeventh
open EnergyDS4 (ed4Good)
open DoubleSieveClosing (usable_subset_grid)
open SieveRangeClosing (x_pos L_pos r_pos lambda_pos)
open scoped Classical

noncomputable section

open private whole_low_full varianceProxy variance_height_eq wholeTransform_eq_proxy
  from Goldbach.DoubleSieve6Variance

/-- Energy admissibility changes only the sets on which the discarded sums are small. -/
def EnergyAdmissible (W : DSWeight) (p : RangeParams) (k : ℕ) : Prop := dsNorm W ∧
  ∃ (T E : TypeSum) (R : RectSum) (bs : Boxes),
    Decomp W T E R bs ∧ EnergyThin T p k ∧ EnergyThin E p k ∧ BoxDim bs p ∧ Modes R bs p

private theorem energy_branch_low (b : Branch) (p : RangeParams) (k : ℕ)
    (hReg : DS5Plan.ProfileRegular b.profile) (hWindow : dsWholeWindow b.stepTransform) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      gridMean (P X) ((srSpec X A).filter fun j => ¬ srBmin X p.primeSide ≤ B_k X j)
        (b.wholeTransform p.primeSide X) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨X₀, hX₀, h⟩ := whole_low_full hWindow hReg varianceProxy
  refine ⟨X₀, hX₀, fun X hX A _ => ?_⟩
  rw [wholeTransform_eq_proxy, variance_height_eq]
  exact (Rows.gridMean_mono _ (filter_subset_filter _ (filter_subset _ _)) _).trans (h X hX)

/-- A large mixed test forces a tuple-difference step whose window contradicts
the DS6 whole-factor bound. -/
theorem energy_branch_of (p : RangeParams) (k : ℕ) (hk : 1 ≤ k)
    {F T E : TypeSum} {St : DSStep} {W : DSWeight} {R : RectSum} {bs : Boxes}
    {c : ℝ} (hc : 0 < c) (hWhole : WholeOK F St p)
    (hLow : sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      gridMean (P X) ((srSpec X A).filter fun j => ¬ srBmin X p.primeSide ≤ B_k X j) (F X) ≤
        x X ^ (1 - (1 / 200 : ℝ)))
    (hNorm : dsNorm W) (hDecomp : Decomp W T E R bs)
    (hTypeI : EnergyThin T p k) (hExtra : EnergyThin E p k)
    (hSizes : BoxDim bs p) (hModes : Modes R bs p) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      Mixed F W X A < c * x X * m A := by
  let p₀ := p.primeSide
  obtain ⟨CF, hCF, hFn⟩ := hWhole.norm
  obtain ⟨CW, hCW, hWn⟩ := hNorm
  obtain ⟨e, _, heUpper, Xe, _, henv⟩ := hWhole.envelope
  obtain ⟨Xu, hXu, husable⟩ := energy_usable_mass W p k hk F e c CF CW hc hCF hCW
    heUpper hFn hWn hLow
  obtain ⟨Xg, _, hgood⟩ := energy_good_mass p k hSizes hDecomp hTypeI hExtra hModes F
    e (c / 4) CF CW (by positivity) hCF hCW hFn hWn
  obtain ⟨Xt, _, hwitness⟩ := energy_witness_mass p hSizes k hk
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
  obtain ⟨Xk, _, hkLarge⟩ := ps_log_budget_of (2 * k) (srR p₀) 0 (r_pos p₀)
  obtain ⟨XΓ, _, hΓLarge⟩ := ps_log_budget_of k (2 * srLambda p₀) 0
    (by linarith only [lambda_pos p₀])
  refine ⟨max Xu (max Xg (max Xt (max Xs (max Xe (max Xw (max Xc (max Xd (max Xk XΓ)))))))),
    hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxu, hxg, hxt, hxs, hxe, hxw, hxc, hxd, hxk, hxΓ⟩ := hX
  have hX3 := hXu.trans hxu
  have hx := x_pos hX3
  have hL := L_pos X
  by_contra hcon
  have hcon' := le_of_not_gt hcon
  have hU := husable X hxu A hA hcon'
  obtain ⟨b, hb, hmass⟩ := hgood X hxg A hA (by linarith only [hU])
  let G := ed4Good (F X) X p₀ e A k b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ dsUsable (F X) X p₀ e A := filter_subset _ _
  have hrows : ∀ j ∈ G, height7 X p₀ A k b.2 ≤ row7 X A k b j := fun j hj => (mem_filter.mp hj).2
  have hmassPos : 0 < gridMean (P X) G (F X) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hd, hspan, hmassW⟩ := hwitness X hxt A hA b hb (F X) G hrows hmassPos
  let d := (quotMap tupleSum τ).natAbs
  change 1 ≤ d at hd
  change d * b.2 ≤ k * X at hspan
  change srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X) ≤
    gridMean (P X) (srWitness X G d w) (F X) at hmassW
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  rw [← p.r_eq] at hNlower
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hkr : (2 * k : ℝ) ≤ x X ^ srR p₀ := by
    have h := hkLarge X hxk
    rwa [abs_of_nonneg (by positivity), pow_zero, mul_one] at h
  have hkN : k ≤ b.2 := by
    have h : (k : ℝ) ≤ (b.2 : ℝ) := by linarith only [hkr, hNlower]
    exact_mod_cast h
  have hdX : d ≤ X := by
    have hle : d * b.2 ≤ X * b.2 :=
      hspan.trans (by rw [mul_comm X]; exact Nat.mul_le_mul_right X hkN)
    exact Nat.le_of_mul_le_mul_right hle hN
  let u := x X ^ (2 * srLambda p₀)
  have hpow : 0 < u := Real.rpow_pos_of_pos hx _
  have hΓ : srGamma X p₀ = 2 * u := by
    rw [srGamma, srDiv, srV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓk : (k : ℝ) ≤ srGamma X p₀ := by
    have h := hΓLarge X hxΓ
    rw [abs_of_nonneg (Nat.cast_nonneg k), pow_zero, mul_one] at h
    rw [hΓ]
    linarith only [h, hpow]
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
    _ ≤ (k : ℝ) / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      have hcast : ((d * b.2 : ℕ) : ℝ) ≤ ((k * X : ℕ) : ℝ) := Nat.cast_le.mpr hspan
      push_cast at hcast
      unfold x
      exact hcast)
    _ ≤ w := div_le_div_of_nonneg_right hΓk hNr.le
  have hcomp (j : ℕ) (hj : j ∈ G) : ‖F X (α_k X j)‖ ≤ 2 * ‖St X d (α_k X j)‖ := by
    obtain ⟨hjUpper, hSize⟩ := mem_filter.mp (hG hj)
    obtain ⟨_, hjB⟩ := mem_filter.mp hjUpper
    have hStep := henv X hxe j (usable_subset_grid _ X p₀ e A (hG hj)) hjB d hd hdX
    have hTriangle := norm_add_le (F X (α_k X j) - St X d (α_k X j)) (St X d (α_k X j))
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

namespace Pieces

private theorem uniform_energy_slices (p : RangeParams) (k : ℕ) (g : Grid) (D : Table) (slot : Slot)
    (F : TypeSum) {c : ℝ}
    (hsharp : ∀ I : ℕ → ℝ × ℝ, SharpSupport I → sr2Eventually fun X =>
      ∀ A : Finset ℕ, EnergyTarget X p.a k A →
        Mixed F (sharpWeight g D p.t I) X A < c * x X * m A) :
    sr2Eventually fun X => ∀ j ∈ Icc 1 X, ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      Mixed F (sharpWeight g D p.t (fun _ => rampSlice slot X j)) X A < c * x X * m A := by
  let Bad (X : ℕ) := ∃ j ∈ Icc 1 X, ∃ A : Finset ℕ, EnergyTarget X p.a k A ∧
    ¬ Mixed F (sharpWeight g D p.t (fun _ => rampSlice slot X j)) X A < c * x X * m A
  let level (X : ℕ) := if h : Bad X then h.choose else 1
  let I (X : ℕ) := rampSlice slot X (level X)
  have hI : SharpSupport I := by
    intro X hX
    apply rampSlice_support
    dsimp only [level]
    split_ifs with h
    · exact h.choose_spec.1
    · exact mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨X₀, hX₀, hBound⟩ := hsharp I hI
  refine ⟨X₀, hX₀, fun X hX j hj A hA => ?_⟩
  by_contra hbad
  have hb : Bad X := ⟨j, hj, A, hA, hbad⟩
  obtain ⟨B, hB, hfail⟩ := hb.choose_spec.2
  have he : dsWhat (sharpWeight g D p.t I) X =
      dsWhat (sharpWeight g D p.t (fun _ => rampSlice slot X hb.choose)) X := by
    unfold dsWhat dsWC
    congr 1
    funext n
    simp only [sharpWeight, I, level, dif_pos hb]
  exact hfail (by simpa only [Mixed, dsMixed, he] using hBound X hX B hB)

theorem energy_branch_of_sharp (b : Branch) (p : RangeParams) (g : Grid) (D : Table)
    (k : ℕ) (hk : 1 ≤ k)
    (hweight : b.decomposed = rampWeight g D p.t b.slot)
    (hWhole : WholeOK (b.wholeTransform p.primeSide) b.stepTransform p)
    (hReg : DS5Plan.ProfileRegular b.profile)
    (hsharp : ∀ I : ℕ → ℝ × ℝ, SharpSupport I → EnergyAdmissible (sharpWeight g D p.t I) p k) :
    EnergyBranchBound b p.primeSide p.a k := by
  intro c hc
  let F := b.wholeTransform p.primeSide
  have hs (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) :
      sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
        Mixed F (sharpWeight g D p.t I) X A < c * x X * m A := by
    obtain ⟨hN, T, E, R, bs, hD, hT, hE, hB, hModes⟩ := hsharp I hI
    exact energy_branch_of p k hk hc hWhole (energy_branch_low b p k hReg hWhole.window)
      hN hD hT hE hB hModes
  obtain ⟨X₀, hX₀, hS⟩ := uniform_energy_slices p k g D b.slot F hs
  refine ⟨X₀, hX₀, fun X hX A hA => ?_⟩
  have hX3 := hX₀.trans hX
  have hX0 : 0 < X := by omega
  have hpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX0
  have hne : (Icc 1 X).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hX0⟩⟩
  have hsum : (∑ j ∈ Icc 1 X,
      Mixed F (sharpWeight g D p.t (fun _ => rampSlice b.slot X j)) X A) <
      (X : ℝ) * (c * x X * m A) := by
    simpa [sum_const, nsmul_eq_mul, Nat.card_Icc] using
      sum_lt_sum_of_nonempty hne (fun j hj => hS X hX j hj A hA)
  have h := (ramp_mixed_le g D p.t b.slot F hX0 A).trans_lt
    ((div_lt_iff₀ hpos).mpr (hsum.trans_eq (mul_comm _ _)))
  simpa only [Branch.mixed, Branch.wholeTransform, Mixed, F, hweight] using h

end Pieces

end

end Goldbach.DS6
