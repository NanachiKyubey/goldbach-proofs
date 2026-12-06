import Goldbach.EnergyDoubleSieve4Inputs

/-!
# The two-branch closing for energy targets, and the energy bound at 83/641

* `ed4_branch_of`: `ds4_branch` for energy targets. The witness triple is a pair of `k`-tuples
  with quotient `h ≠ 0`, `d = |h|`, `d N ≤ kX`. Two new eventual inequalities: `2k ≤ x^r` (so
  `N > x^r/2 ≥ k` and `d ≤ X`) and `k ≤ x^(2λ)` (so `d/x ≤ k/N ≤ Γ/N = w`, `Γ = 2x^(2λ)`); the
  comparison of the two mass bounds, with the roughness term `x^(-1/8)`, is that of `ds_branch_of`.
* `ed4_no_subset_of`: the two-branch test kills every energy target.
* `ed4_no_targets_of`: no energy targets, from the DS interfaces and a certified pair of tables.
* `ed4_cover`: the energy is not additive, so `A ⊆ sumFailures X` is split into `A ∩ {X}` and four
  quarters `A ∩ dsTargetSet Z`; the largest piece has at least `|A|/5` elements and energy at most
  `E_k(A)`.
* `energy_ds4_of`: the energy bound at `83/641` from the DS4 interfaces (`ds4Certificate` input; no data).
-/

namespace Goldbach

open Finset
open DoubleSieveClosing (usable_subset_grid)
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos)
open scoped Classical

namespace EnergyDS4

open EnergyK EnergySeventh

noncomputable section

/-- The generic branch for energy targets: a whole factor with (N), (L) for energy targets, (E),
(Wn) against a decomposed weight with the energy Type I mass. -/
theorem ed4_branch_of (F : DS4Whole) (St : DSStep) (e : DS4Params → ℝ) (plus : Bool) (W : DSWeight)
    (T : DS4Type) (R : DS4Rectangle) (c : ℝ) (k : ℕ) (hk : 1 ≤ k) (hc : 0 < c)
    (he : ∀ p : DS4Params, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide)
    (hN : ds4WholeNorm F) (hLow : ed4Low F k) (hEnv : ds4WholeEnv F St e) (hWin : dsWholeWindow St)
    (hSizes : ds4RectSizes plus) (hNorm : dsNorm W) (hDecomp : ds4Decomp plus W T R)
    (hModes : ds4Modes plus R) (hTypeI : ed4TypeMass T k) : ed4BranchDead F W c k := by
  intro p
  let p₀ := p.primeSide
  obtain ⟨CF, hCF, hFn⟩ := hN
  obtain ⟨CW, hCW, hWn⟩ := hNorm
  obtain ⟨Xu, hXu, husable⟩ := ed4_usable_mass W p k hk (fun X => F X p) (e p) c CF CW hc hCF hCW
    (he p).2 (hFn p) hWn (hLow p)
  obtain ⟨Xg, _, hgood⟩ := ed4_good_mass hSizes W T R k hDecomp hTypeI hModes p (fun X => F X p)
    (e p) (c / 4) CF CW (by positivity) hCF hCW (hFn p) hWn
  obtain ⟨Xt, _, hwitness⟩ := ed4_witness_mass hSizes p k hk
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
  let G := ed4Good (F X p) X p₀ (e p) A k b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ dsUsable (F X p) X p₀ (e p) A := filter_subset _ _
  have hrows : ∀ j ∈ G, height7 X p₀ A k b.2 ≤ row7 X A k b j := fun j hj => (mem_filter.mp hj).2
  have hmassPos : 0 < gridMean (P X) G (F X p) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hd, hspan, hmassW⟩ := hwitness X hxt A hA b hb (F X p) G hrows hmassPos
  let d := (quotMap tupleSum τ).natAbs
  change 1 ≤ d at hd
  change d * b.2 ≤ k * X at hspan
  change srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (F X p) ≤
    gridMean (P X) (srWitness X G d w) (F X p) at hmassW
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  change x X ^ srR p₀ / 2 < (b.2 : ℝ) at hNlower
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
  have hcomp (j : ℕ) (hj : j ∈ G) : ‖F X p (α_k X j)‖ ≤ 2 * ‖St X d (α_k X j)‖ := by
    obtain ⟨hjUpper, hSize⟩ := mem_filter.mp (hG hj)
    obtain ⟨_, hjB⟩ := mem_filter.mp hjUpper
    have hStep := henv X hxe j (usable_subset_grid _ X p₀ (e p) A (hG hj)) hjB d hd hdX
    have hTriangle := norm_add_le (F X p (α_k X j) - St X d (α_k X j)) (St X d (α_k X j))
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

/-- No energy targets in the lower quarter, from the test and two dead branches. -/
theorem ed4_no_subset_of {τm τp : DSTable} {c : ℝ} (k : ℕ) (hTest : ed4Test τm τp c)
    (hD1 : ed4BranchDead ds4PrimeWhole (ds4W τm false) (c / 2) k)
    (hD2 : ed4BranchDead (ds4RWhole τm) (ds4W τp true) (c / 2) k)
    (H : DirichletLZerosOnLine) (p : DS4Params) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ ED4Targets X p k A := by
  obtain ⟨X₁, hX₁, h1⟩ := hTest H p
  obtain ⟨X₂, _, h2⟩ := hD1 p
  obtain ⟨X₃, _, h3⟩ := hD2 p
  refine ⟨max X₁ (max X₂ X₃), hX₁.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  simp only [max_le_iff] at hX
  have a1 := h1 X hX.1 A hA.1
  have a2 := h2 X hX.2.1 A hA
  have a3 := h3 X hX.2.2 A hA
  linarith

/-- No energy targets, from the interfaces of the double sieve and a certified pair of tables. -/
theorem ed4_no_targets_of
    (hSm : ds4_signs_minus) (hSp : ds4_signs_plus) (hGap : ds4_gap)
    (hPrime : ds4_prime_whole) (hRnorm : ds4_R_norm) (hRenv : ds4_R_envelope)
    (hRwin : ds4_R_window) (hReg : ds4_rho_regular) (hSizes : ds4_rect_sizes)
    (hWnorm : ds4_weight_norm) (hDecomp : ds4_decomposition) (hModes : ds4_rect_modes)
    (hLevel : ds4_typeI_level)
    {τm τp : DSTable} {c : ℝ} (hc : 0 < c) (hcert : ds4Certificate τm τp c)
    (H : DirichletLZerosOnLine) (p : DS4Params) (k : ℕ) (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ ED4Targets X p k A := by
  have hcert' := hcert
  obtain ⟨hOKm, hOKp, hsm, hsp, -⟩ := hcert'
  have hSignsM : ds4SignsMinus τm := hSm τm hOKm hsm
  have hSignsP : ds4SignsPlus τp := hSp τp hOKp hsp
  have hgap : ds4Gap τm τp (c / 16) := hGap τm τp c hc hcert
  have htest : ed4Test τm τp (c / 16) := ed4_test_of hgap
  obtain ⟨hPn, -, hPe, hPw⟩ := hPrime H
  have hc32 : 0 < c / 16 / 2 := by positivity
  have heps : ∀ p : DS4Params, 0 < srEps p.primeSide := by
    intro p
    have h := p.primeSide.t_lt_a
    unfold srEps srLambda srR
    linarith
  have hdead1 : ed4BranchDead ds4PrimeWhole (ds4W τm false) (c / 16 / 2) k :=
    ed4_branch_of ds4PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) false (ds4W τm false)
      (ds4TypeI τm false) (ds4Rect τm false) (c / 16 / 2) k hk hc32
      (fun p => ⟨le_rfl, by have := heps p; linarith⟩)
      hPn (ed4_prime_low H k) hPe hPw (hSizes false) ((hWnorm τm).1 hSignsM) (hDecomp τm false)
      (hModes τm hOKm false) (ed4_typeI_mass hLevel τm hOKm false k hk)
  have hdead2 : ed4BranchDead (ds4RWhole τm) (ds4W τp true) (c / 16 / 2) k :=
    ed4_branch_of (ds4RWhole τm) (ds4RStep τm) (fun p => 2 * srEps p.primeSide) true (ds4W τp true)
      (ds4TypeI τp true) (ds4Rect τp true) (c / 16 / 2) k hk hc32
      (fun p => ⟨by have := heps p; linarith, le_rfl⟩)
      (hRnorm τm hOKm) (ed4_R_low hRwin hReg H τm hOKm k) (hRenv τm hOKm) (hRwin H τm hOKm)
      (hSizes true) ((hWnorm τp).2 hSignsP) (hDecomp τp true)
      (hModes τp hOKp true) (ed4_typeI_mass hLevel τp hOKp true k hk)
  exact ed4_no_subset_of k htest hdead1 hdead2 H p

/-- One piece: a subset of `A` with at most one element, or inside one lower quarter of a
dyadic scale `Z ∈ [X₁, 2X]` without energy targets. -/
lemma ed4_piece {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {X X₁ : ℕ} (hX1 : 1 ≤ X)
    (hT : ∀ Z : ℕ, X₁ ≤ Z → ∀ B : Finset ℕ, B ⊆ dsTargetSet Z → B.Nonempty →
      m B ^ (2 * k) < x Z ^ a * (energy k B : ℝ))
    {A B : Finset ℕ} (hBA : B ⊆ A)
    (hB : B.card ≤ 1 ∨ ∃ Z : ℕ, X₁ ≤ Z ∧ Z ≤ 2 * X ∧ B ⊆ dsTargetSet Z) :
    (B.card : ℝ) ^ (2 * k) ≤ (2 * (X : ℝ)) ^ a * (energy k A : ℝ) := by
  have hEA : (energy k B : ℝ) ≤ (energy k A : ℝ) := by exact_mod_cast energy_mono k hBA
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have h2X : (1 : ℝ) ≤ (2 * (X : ℝ)) ^ a := Real.one_le_rpow (by linarith) ha
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · subst hBe
    rw [card_empty, Nat.cast_zero, zero_pow (by omega)]
    positivity
  have hEB1 : (1 : ℝ) ≤ (energy k B : ℝ) := by exact_mod_cast energy_pos hBne
  rcases hB with hB1 | ⟨Z, hZ1, hZ2, hBZ⟩
  · have hc : B.card = 1 := le_antisymm hB1 (card_pos.mpr hBne)
    rw [hc, Nat.cast_one, one_pow]
    nlinarith
  · have h := hT Z hZ1 B hBZ hBne
    have hZr : (Z : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hZ2
    have hxZ : x Z ^ a ≤ (2 * (X : ℝ)) ^ a :=
      Real.rpow_le_rpow (by unfold x; positivity) (by unfold x; exact hZr) ha
    calc (B.card : ℝ) ^ (2 * k) = m B ^ (2 * k) := rfl
      _ ≤ x Z ^ a * (energy k B : ℝ) := h.le
      _ ≤ _ := mul_le_mul hxZ hEA (Nat.cast_nonneg _) (by positivity)

/-- The four lower quarters and the point `X` cover `[X, 2X]`; the largest piece of `A` carries
at least a fifth of it. -/
lemma ed4_cover {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {X₁ : ℕ}
    (hT : ∀ Z : ℕ, X₁ ≤ Z → ∀ B : Finset ℕ, B ⊆ dsTargetSet Z → B.Nonempty →
      m B ^ (2 * k) < x Z ^ a * (energy k B : ℝ)) :
    ∀ X : ℕ, max X₁ 4 ≤ X → ∀ A ⊆ sumFailures X,
      (A.card : ℝ) ^ (2 * k) ≤ (5 : ℝ) ^ (2 * k) * ((2 * (X : ℝ)) ^ a * (energy k A : ℝ)) := by
  intro X hX A hA
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = X + X / 4 := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = Y1 + Y1 / 4 := ⟨_, rfl⟩
  obtain ⟨Y3, hY3⟩ : ∃ Y3, Y3 = Y2 + Y2 / 4 := ⟨_, rfl⟩
  have hfour : 2 * X ≤ Y3 + Y3 / 4 := by
    by_cases h10 : 10 ≤ X
    · omega
    · have hX9 : X ≤ 9 := by omega
      clear hT hX1 hX hA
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
  let B0 := A ∩ {X}
  let B1 := A ∩ dsTargetSet X
  let B2 := A ∩ dsTargetSet Y1
  let B3 := A ∩ dsTargetSet Y2
  let B4 := A ∩ dsTargetSet Y3
  have hsubA : A ⊆ B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro n hn
    have h := hsub (hA hn)
    simp only [B0, B1, B2, B3, B4, mem_insert, mem_union, mem_inter, mem_singleton] at h ⊢
    tauto
  have hcard : A.card ≤ B0.card + B1.card + B2.card + B3.card + B4.card := by
    refine (card_le_card hsubA).trans ?_
    have u1 := card_union_le (B0 ∪ B1 ∪ B2 ∪ B3) B4
    have u2 := card_union_le (B0 ∪ B1 ∪ B2) B3
    have u3 := card_union_le (B0 ∪ B1) B2
    have u4 := card_union_le B0 B1
    omega
  have hXone : 1 ≤ X := by omega
  have hB0 : B0.card ≤ 1 := (card_le_card inter_subset_right).trans (card_singleton X).le
  have p0 := ed4_piece hk ha hXone hT (inter_subset_left : B0 ⊆ A) (Or.inl hB0)
  have p1 := ed4_piece hk ha hXone hT (inter_subset_left : B1 ⊆ A)
    (Or.inr ⟨X, hX1, by omega, inter_subset_right⟩)
  have p2 := ed4_piece hk ha hXone hT (inter_subset_left : B2 ⊆ A)
    (Or.inr ⟨Y1, by omega, by omega, inter_subset_right⟩)
  have p3 := ed4_piece hk ha hXone hT (inter_subset_left : B3 ⊆ A)
    (Or.inr ⟨Y2, by omega, by omega, inter_subset_right⟩)
  have p4 := ed4_piece hk ha hXone hT (inter_subset_left : B4 ⊆ A)
    (Or.inr ⟨Y3, by omega, by omega, inter_subset_right⟩)
  have hfin : ∀ B : Finset ℕ, A.card ≤ 5 * B.card →
      (B.card : ℝ) ^ (2 * k) ≤ (2 * (X : ℝ)) ^ a * (energy k A : ℝ) →
      (A.card : ℝ) ^ (2 * k) ≤ (5 : ℝ) ^ (2 * k) * ((2 * (X : ℝ)) ^ a * (energy k A : ℝ)) := by
    intro B hAB hBb
    have hc : (A.card : ℝ) ≤ 5 * (B.card : ℝ) := by exact_mod_cast hAB
    calc (A.card : ℝ) ^ (2 * k) ≤ (5 * (B.card : ℝ)) ^ (2 * k) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
      _ = (5 : ℝ) ^ (2 * k) * (B.card : ℝ) ^ (2 * k) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hBb (by positivity)
  have hpig : A.card ≤ 5 * B0.card ∨ A.card ≤ 5 * B1.card ∨ A.card ≤ 5 * B2.card ∨
      A.card ≤ 5 * B3.card ∨ A.card ≤ 5 * B4.card := by omega
  rcases hpig with h | h | h | h | h
  · exact hfin B0 h p0
  · exact hfin B1 h p1
  · exact hfin B2 h p2
  · exact hfin B3 h p3
  · exact hfin B4 h p4

/-- **Core.** The hereditary `k`-fold energy bound at exponent `83/641`, from the interfaces of the
double sieve 4 and a certified pair of tables; this file does not import the certificates. -/
theorem energy_ds4_of
    (hSm : ds4_signs_minus) (hSp : ds4_signs_plus) (hGap : ds4_gap)
    (hPrime : ds4_prime_whole) (hRnorm : ds4_R_norm) (hRenv : ds4_R_envelope)
    (hRwin : ds4_R_window) (hReg : ds4_rho_regular) (hSizes : ds4_rect_sizes)
    (hWnorm : ds4_weight_norm) (hDecomp : ds4_decomposition) (hModes : ds4_rect_modes)
    (hLevel : ds4_typeI_level)
    (τm τp : DSTable) (c : ℝ) (hc : 0 < c) (hcert : ds4Certificate τm τp c)
    (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds4Theta + ε)) := by
  have hθ : ds4Theta < min (ds4Theta + ε / 2) (1 / 3) :=
    lt_min (by unfold ds4Theta; linarith) (by norm_num [ds4Theta])
  let p : DS4Params := ⟨min (ds4Theta + ε / 2) (1 / 3), hθ, min_le_right _ _⟩
  obtain ⟨X₁, -, hnone⟩ := ed4_no_targets_of hSm hSp hGap hPrime hRnorm hRenv hRwin hReg hSizes
    hWnorm hDecomp hModes hLevel hc hcert H p k hk
  have hT : ∀ Z : ℕ, X₁ ≤ Z → ∀ B : Finset ℕ, B ⊆ dsTargetSet Z → B.Nonempty →
      m B ^ (2 * k) < x Z ^ p.a * (energy k B : ℝ) := by
    intro Z hZ B hB hne
    by_contra hge
    exact hnone Z hZ B ⟨hB, hne, le_of_not_gt hge⟩
  have ha0 : 0 ≤ p.a := by
    have h := p.gap
    have h2 : (0 : ℝ) < ds4Theta := by norm_num [ds4Theta]
    linarith
  have hcov := ed4_cover hk ha0 hT
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → 2 * (5 : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ (ε / 2) := by
    have h := (tendsto_rpow_atTop hε2).comp tendsto_natCast_atTop_atTop
    exact Filter.eventually_atTop.mp (h.eventually_ge_atTop (2 * (5 : ℝ) ^ (2 * k)))
  refine ⟨max (max X₁ 4) (max X₂ 1), fun X hX A hA => ?_⟩
  have hXc : max X₁ 4 ≤ X := le_of_max_le_left hX
  have hX2 : X₂ ≤ X := (le_max_left _ _).trans (le_of_max_le_right hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans (le_of_max_le_right hX)
  have h1 := hcov X hXc A hA
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hxpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hE0 : (0 : ℝ) ≤ (energy k A : ℝ) := Nat.cast_nonneg _
  let b : ℝ := ds4Theta + ε / 2
  have hab : p.a ≤ b := min_le_left _ _
  have ha1 : p.a ≤ 1 := p.a_le_third.trans (by norm_num)
  have h2a : (2 * (X : ℝ)) ^ p.a ≤ 2 * (X : ℝ) ^ b := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    have hl : (2 : ℝ) ^ p.a ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
      rwa [Real.rpow_one] at h
    exact mul_le_mul hl (Real.rpow_le_rpow_of_exponent_le hXr hab)
      (Real.rpow_nonneg hxpos.le _) (by norm_num)
  have hpow : (X : ℝ) ^ b * (X : ℝ) ^ (-(ds4Theta + ε)) = ((X : ℝ) ^ (ε / 2))⁻¹ := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_neg hxpos.le]
    congr 1
    dsimp only [b]
    ring
  have hXe : 0 < (X : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hkey : (5 : ℝ) ^ (2 * k) * (2 * (X : ℝ) ^ b) * (X : ℝ) ^ (-(ds4Theta + ε)) ≤ 1 := by
    have e : (5 : ℝ) ^ (2 * k) * (2 * (X : ℝ) ^ b) * (X : ℝ) ^ (-(ds4Theta + ε)) =
        (2 * (5 : ℝ) ^ (2 * k)) / (X : ℝ) ^ (ε / 2) := by
      rw [mul_assoc, mul_assoc, hpow, div_eq_mul_inv]
      ring
    rw [e, div_le_one hXe]
    exact hX₂ X hX2
  have hXn : 0 ≤ (X : ℝ) ^ (-(ds4Theta + ε)) := Real.rpow_nonneg hxpos.le _
  rw [ge_iff_le]
  calc (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds4Theta + ε))
      ≤ ((5 : ℝ) ^ (2 * k) * ((2 * (X : ℝ)) ^ p.a * (energy k A : ℝ))) *
          (X : ℝ) ^ (-(ds4Theta + ε)) := mul_le_mul_of_nonneg_right h1 hXn
    _ ≤ ((5 : ℝ) ^ (2 * k) * ((2 * (X : ℝ) ^ b) * (energy k A : ℝ))) *
          (X : ℝ) ^ (-(ds4Theta + ε)) := by gcongr
    _ = ((5 : ℝ) ^ (2 * k) * (2 * (X : ℝ) ^ b) * (X : ℝ) ^ (-(ds4Theta + ε))) *
          (energy k A : ℝ) := by ring
    _ ≤ 1 * (energy k A : ℝ) := mul_le_mul_of_nonneg_right hkey hE0
    _ = _ := one_mul _

end
end EnergyDS4
end Goldbach
