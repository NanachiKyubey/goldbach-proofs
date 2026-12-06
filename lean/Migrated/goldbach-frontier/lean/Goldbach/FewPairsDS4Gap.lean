import Goldbach.FewPairsDS4Pointwise
import Goldbach.FewPairsDS4Model

/-! The certified DS4 gap and the two-branch Fourier test on few-pairs targets. -/

namespace Goldbach.FewPairsDS4

open Finset DoubleSieve4Gap
open SieveRangeShell (grid_pos)
open SieveRangeGap (nu_pos)
open scoped Classical

noncomputable section

def Gap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ quarter fewPairs X,
    (addCount (dsWC (ds4W τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (ds4fR τm X p.primeSide) (dsWC (ds4W τp true) X) (Y X) n).re ≤ -(c * x X)

/-- The certified margin of 1/12000 pays for both model errors and the prime pairs. -/
theorem gap_of (hSm : ds4_signs_minus) (hSp : ds4_signs_plus) (hRb : ds4_R_basic)
    (hCl : ds4_classes) (hMean : ds4_marked_mean) (hRho : ds4_rho_regular)
    (hMass2 : ds4_rho_mass2) (hMass5 : ds4_rho_mass5)
    (hDelay : ds_delay) (hGrid : ds4_grid_error) (hLB : ds4_mean_lower)
    (τm τp : DSTable) (hCert : ds4Certificate τm τp (1 / 12000)) :
    Gap τm τp (1 / 384000) := by
  intro H p
  let c : ℝ := 1 / 12000
  have hc : 0 < c := by norm_num [c]
  obtain ⟨hτm, hτp, hsm, hsp, f, hf, hnet⟩ := hCert
  have hSignsM := hSm τm hτm hsm
  have hSignsP := hSp τp hτp hsp
  set Lm := (((ds4Gv f 82048 - ds4GridErr : ℚ) : ℝ) + ds4MeanLB τm f) with hLmdef
  set Up := (((ds4Gv f 82048 + ds4GridErr : ℚ) : ℝ) - ds4MeanLB (dsNeg τp) f) with hUpdef
  set ρs := ds4RMass τm with hρsdef
  have hLm : Lm ≤ ds4Limit τm := limit_lower hGrid hDelay hLB hτm hf
  have hUp : ds4Limit τp ≤ Up := limit_upper hGrid hDelay hLB hτp hf
  have hMTp : 0 ≤ ds4Limit τp := limit_plus_nonneg hMean H hτp hSignsP
  have hUp0 : 0 ≤ Up := hMTp.trans hUp
  have hnet' : c ≤ Lm - Up * (257 / 256) * ρs := hnet
  set η := c / (2 * (6 + Up)) with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hc (by linarith only [hUp0])
  have hη2 : 0 < η / 2 := half_pos hη
  have hηc : η * (5 + Up) ≤ c / 2 := calc
    _ ≤ η * (6 + Up) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = (η * (2 * (6 + Up))) / 2 := by ring
    _ = c / 2 := by
      have hproduct : η * (2 * (6 + Up)) = c := by rw [hηdef]; field_simp
      rw [hproduct]
  -- inputs
  obtain ⟨Xpw, hXpw, hpw⟩ := pointwise_of τm τp hSignsM hSignsP hRb hτm
  obtain ⟨Xmm, _, hmm⟩ := ds4_model_minus_of hCl H τm hτm hSignsM p
  obtain ⟨Xmp, _, hmp⟩ := model_plus_of hCl hRho H τm τp hτm hτp hSignsP p
  obtain ⟨Xpc, _, hpc⟩ := profile_convolution_of hMean hRho H τm τp hτm hτp hSignsP η hη
  obtain ⟨Xrm₂, _, hrm₂⟩ := hMass2 τm hτm (η / 2) hη2
  obtain ⟨Xrm₅, _, hrm₅⟩ := hMass5 τm hτm (η / 2) hη2
  obtain ⟨Cρ, _, hRhoAt⟩ := hRho
  obtain ⟨Xρ, _, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xmi, hmi⟩ := mass_minus_lower hMean H hτm hη
  obtain ⟨Xs, _, hsign⟩ := hSignsM
  -- error budgets
  obtain ⟨Xr, _, hcut⟩ := ps_log_budget_of 2 (srNu p.primeSide) 0 (nu_pos p.primeSide)
  obtain ⟨Xe₁, _, herr₁⟩ := rpow_budget hc
    (u := 1 - ds4Theta / 2 + srNu p.primeSide + 2 * srEps p.primeSide)
    (ds4Theta / 2 - srNu p.primeSide - 2 * srEps p.primeSide)
    (by rw [nu_eq p, theta_eq]; linarith only [eps_le p]) (by ring)
  obtain ⟨Xe₂, _, herr₂⟩ := rpow_budget hc
    (u := 1 - ds4Theta / 2 + srNu p.primeSide + 3 * srEps p.primeSide)
    (ds4Theta / 2 - srNu p.primeSide - 3 * srEps p.primeSide)
    (by rw [nu_eq p, theta_eq]; linarith only [eps_le p]) (by ring)
  obtain ⟨Xp, _, hproper⟩ := sqrt_budget hc (show (0 : ℝ) < 8000 by norm_num)
  let X₁ := max Xpw (max Xmm (max Xmp (max Xpc (max Xrm₂ (max Xrm₅ (max Xρ (max Xmi (max Xs
    (max Xr (max Xe₁ (max Xe₂ Xp)))))))))))
  refine ⟨X₁, hXpw.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4, hX5, hX5', hX6, hX7, hX8, hX9, hX10, hX11, hX12⟩ := hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hXlarge : 3 ≤ X := hXpw.trans hX1
  have hquarter := (mem_filter.mp hn).1
  have hnlo := (mem_Ioc.mp hquarter).1
  obtain ⟨heven, hfew⟩ := (mem_filter.mp hn).2
  have hnI := quarter_subset hn
  have hnD : n ∈ Ioc X (Y X) := mem_Ioc.mpr ⟨hnlo, (mem_Icc.mp hnI).2⟩
  have hsupp : ∀ j, j ∉ srI X → ds4W τm false X j = 0 := fun j hj =>
    (hsign X (by omega) j).1 (by rwa [dsIv_false])
  have hR : 2 ≤ srR₀ X p.primeSide := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries : 1 ≤ singularTrunc (srR₀ X p.primeSide) n := singularTrunc_ge_one hR heven (by omega)
  -- the four coefficient bounds
  have hP := hpw X hX1 n hquarter
  have hM1 := abs_le.mp (hmm X (by omega) n hnI)
  have hM2 := abs_le.mp (hmp X hX3 n hnD)
  have hJ := hpc X hX4 n hnD
  -- the profile mass is the sum of the masses of its two parts
  have hρm : ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j ≤ (257 / 256 * ρs + η) * (x X / 4) := by
    have h2 := hrm₂ X (by omega)
    have h5 := hrm₅ X (by omega)
    have hsplit : ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j =
        ∑ j ∈ Icc 1 (Y X), ds4Rho2 τm X j + ∑ j ∈ Icc 1 (Y X), ds4Rho5 τm X j := by
      rw [← sum_add_distrib]
      rfl
    have hρs : ρs = ds4RMassK τm 2 + ds4RMassK τm 5 := rfl
    have e : (257 / 256 * ρs + η) * (x X / 4) =
        (257 / 256 * ds4RMassK τm 2 + η / 2) * (x X / 4) +
          (257 / 256 * ds4RMassK τm 5 + η / 2) * (x X / 4) := by
      rw [hρs]
      ring
    rw [hsplit, e]
    exact add_le_add h2 h5
  have hρ0 : 0 ≤ ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j :=
    sum_nonneg fun j _ => ((hρ X (by omega)).1 j).1
  have hmI := hmi X (by omega)
  set massI := dsMassIv (ds4W τm false) X (X / 4) (X / 2) with hmassI
  set J := ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) with hJdef
  set Sρ := ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j with hSρ
  set 𝔖 := singularTrunc (srR₀ X p.primeSide) n with h𝔖
  -- the net main term
  have e1 : ds4Limit τp * Sρ ≤ Up * ((257 / 256 * ρs + η) * (x X / 4)) :=
    (mul_le_mul_of_nonneg_left hρm hMTp).trans
      (mul_le_mul_of_nonneg_right hUp (hρ0.trans hρm))
  have hbracket : c / 2 ≤ ds4Limit τm - η - Up * (257 / 256 * ρs) - Up * η - 4 * η := by
    linarith only [hnet', hLm, hηc]
  have hD : x X / 4 * (c / 2) ≤ massI - J := by
    have h4 : 0 ≤ x X / 4 := by positivity
    have := mul_le_mul_of_nonneg_left hbracket h4
    have e : (ds4Limit τm - η) * (x X / 4) - (Up * ((257 / 256 * ρs + η) * (x X / 4)) + η * x X) =
        x X / 4 * (ds4Limit τm - η - Up * (257 / 256 * ρs) - Up * η - 4 * η) := by ring
    linarith only [this, e, hmI, hJ, e1]
  have hD0 : 0 ≤ massI - J := le_trans (by positivity) hD
  have hSD : massI - J ≤ 𝔖 * (massI - J) := by
    have h := mul_nonneg (sub_nonneg.mpr hseries) hD0
    have e : (𝔖 - 1) * (massI - J) = 𝔖 * (massI - J) - (massI - J) := by ring
    linarith only [h, e]
  have hErr₁ := herr₁ X (by omega)
  have hErr₂ := herr₂ X (by omega)
  have hErrP := hproper X (by omega)
  have hsmall : Real.log (x X) ^ 2 * (primePairs n : ℝ) ≤ c * x X / 32 := by
    have hw := (weighted_pairs_lt hXlarge (mem_Icc.mp hnI).1 hfew).le
    have hn2 : (n : ℝ) ≤ 2 * x X := by
      have hnY := (mem_Icc.mp hnI).2
      unfold Y at hnY
      unfold x
      exact_mod_cast hnY
    dsimp only [c]
    linarith only [hw, hn2]
  -- assembly
  have hcen : (addCount (dsWC (ds4W τm false) X) (srf₀ X p.primeSide) (Y X) n).re =
      (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
        (addCount (dsWC (ds4W τm false) X) (model (srR₀ X p.primeSide)) (Y X) n).re :=
    SieveRange4Gap.centered_count_re (W := ds4W τm false) p.primeSide hX₀ hnI hsupp
  rw [hcen, addCount_dsfR, Complex.sub_re]
  have e𝔖 : 𝔖 * (massI - J) = massI * 𝔖 - 𝔖 * J := by ring
  rw [show (1 / 384000 : ℝ) = c / 32 by norm_num [c]]
  linarith only [hP, hM1.1, hM1.2, hM2.1, hM2.2, hSD, hD, e𝔖, hErr₁, hErr₂, hErrP, hsmall]

def Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    A ⊆ quarter fewPairs X → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (ds4RWhole τm X p) (ds4W τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)

/-- Summing the gap and applying Fourier inversion yields the mixed spectral test. -/
theorem test_of {τm τp : DSTable} {c : ℝ} (hGap : Gap τm τp c) :
    Test τm τp c := by
  intro H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := fun n hn =>
    (mem_Icc.mp (quarter_subset (hA hn))).2
  let f₁ := dsWC (ds4W τm false) X
  let g₁ := srf₀ X p.primeSide
  let f₂ := ds4fR τm X p.primeSide
  let g₂ := dsWC (ds4W τp true) X
  let conjA (k : ℕ) := (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  let t₁ (k : ℕ) := expSum f₁ (Y X) (α_k X k) * expSum g₁ (Y X) (α_k X k) * conjA k
  let t₂ (k : ℕ) := expSum f₂ (Y X) (α_k X k) * expSum g₂ (Y X) (α_k X k) * conjA k
  have h₁ : ∑ k ∈ grid (P X), t₁ k = (P X : ℂ) * ∑ n ∈ A, addCount f₁ g₁ (Y X) n :=
    test_inversion f₁ g₁ X A hSupp
  have h₂ : ∑ k ∈ grid (P X), t₂ k = (P X : ℂ) * ∑ n ∈ A, addCount f₂ g₂ (Y X) n :=
    test_inversion f₂ g₂ X A hSupp
  have hCoeff : (∑ n ∈ A, addCount f₁ g₁ (Y X) n).re - (∑ n ∈ A, addCount f₂ g₂ (Y X) n).re ≤
      m A * (-(c * x X)) := by
    rw [Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA hn))).trans_eq
      (by simp [m, nsmul_eq_mul])
  have hP0 : (0 : ℝ) < (P X : ℝ) := grid_pos X
  have hre₁ : (∑ k ∈ grid (P X), t₁ k).re =
      (P X : ℝ) * (∑ n ∈ A, addCount f₁ g₁ (Y X) n).re := by
    rw [h₁, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hre₂ : (∑ k ∈ grid (P X), t₂ k).re =
      (P X : ℝ) * (∑ n ∈ A, addCount f₂ g₂ (Y X) n).re := by
    rw [h₂, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hb₁ : ∀ k, -(t₁ k).re ≤
      dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k
    have h := (neg_le_abs (t₁ k).re).trans (Complex.abs_re_le_norm (t₁ k))
    have e : ‖t₁ k‖ =
        dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
      simp only [t₁, conjA, f₁, g₁, dsMixed, ds4PrimeWhole, dsWhat, srF₀, norm_mul,
        Complex.norm_conj]
      ring
    exact h.trans_eq e
  have hb₂ : ∀ k, (t₂ k).re ≤
      dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k
    have h := (le_abs_self (t₂ k).re).trans (Complex.abs_re_le_norm (t₂ k))
    have e : ‖t₂ k‖ =
        dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
      simp only [t₂, conjA, f₂, g₂, dsMixed, ds4RWhole, ds4FR, dsWhat, norm_mul,
        Complex.norm_conj]
    exact h.trans_eq e
  unfold srAvg
  rw [← add_div]
  apply (le_div_iff₀ hP0).mpr
  calc c * x X * m A * (P X : ℝ)
      ≤ -(∑ k ∈ grid (P X), t₁ k).re + (∑ k ∈ grid (P X), t₂ k).re := by
        rw [hre₁, hre₂]
        nlinarith only [mul_le_mul_of_nonneg_left hCoeff hP0.le]
    _ = ∑ k ∈ grid (P X), (-(t₁ k).re + (t₂ k).re) := by
        rw [Complex.re_sum, Complex.re_sum, sum_add_distrib, sum_neg_distrib]
    _ ≤ ∑ k ∈ grid (P X),
          (dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ +
            dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖) :=
        sum_le_sum fun k _ => add_le_add (hb₁ k) (hb₂ k)
    _ = _ := sum_add_distrib

end

end Goldbach.FewPairsDS4
