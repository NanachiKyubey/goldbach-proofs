import Goldbach.DoubleSieve2Gap

/-!
# DS2 model estimates on dyadic support

The majorant model and profile convolution use the range of the target only. These versions
of the two gap estimates retain the original class, mean, and Abel-summation bounds.
-/

namespace Goldbach.FewPairsDS2

open Finset Filter DoubleSieve2Gap
open scoped Classical Topology

noncomputable section

open private weighted_density_sum weight_budget one_le_cutoff from Goldbach.SieveRangeGap

/-- Majorant model error on the upper side of the dyadic interval. -/
theorem model_plus_of (hClasses : ds2_classes) (hRho : ds2_rho_regular) :
    DirichletLZerosOnLine → ∀ τm τp : DSTable, ds2TableOK τm → ds2TableOK τp → ds2SignsPlus τp →
    ∀ p : DS2Params, sr2Eventually fun X => ∀ n ∈ Ioc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (ds2W τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j)| ≤
        x X ^ (1 - ds2Theta/2 + srNu p.primeSide + 3 * srEps p.primeSide) := by
  intro H τm τp hτm hτp hSigns p
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xs, _, hsign⟩ := hSigns
  obtain ⟨Xc, _, hclass⟩ := hClasses H τp hτp true p
  obtain ⟨Xw, _, hweight⟩ := weight_budget p.primeSide
  obtain ⟨Xb, _, hbudget⟩ := ps_log_budget_of (2 * C) (srEps p.primeSide) 0
    (SieveRangeShell.eps_pos p.primeSide)
  refine ⟨max Xρ (max Xs (max Xc (max Xw Xb))), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnlo, hn2X⟩ := mem_Ioc.mp hn
  have hn1 : 1 ≤ n := by omega
  let W : ℕ → ℝ := ds2W τp true X
  let ρ : ℕ → ℝ := ds2Rho τm X
  let R := srR₀ X p.primeSide
  let E := x X ^ (1 - ds2Theta / 2 + srEps p.primeSide)
  have hsupp : ∀ k, k ∉ dsIv true X → ds2W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ρ j| ≤ C := fun j =>
    abs_le.mpr ⟨by linarith [(hρpt j).1], (hρpt j).2.1⟩
  have hR : 1 ≤ R := one_le_cutoff hX₀ p.primeSide
  -- the class error of one modulus
  let inner (d : ℕ) : ℂ := ∑ k ∈ Ioc (X / 2) X,
    ((if k ≡ n [MOD d] then (W k : ℂ) else 0) - (W k : ℂ) * dens d n) * (ρ (n - k) : ℂ)
  have hinner : ∀ d ∈ Icc 1 R, ‖inner d‖ ≤ E * (2 * C) := by
    intro d hd
    refine abel_profile _ ρ hnlo hn2X (fun y hy1 hy2 => ?_) hρabs hvar
    have hcl := hclass X (by omega) d n (X / 2) y (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      (by simp [dsLo]) hy1 (by simpa [dsHi] using hy2)
    have heq : ∑ k ∈ Ioc (X / 2) y,
        ((if k ≡ n [MOD d] then (W k : ℂ) else 0) - (W k : ℂ) * dens d n) =
        classSum (dsWC (ds2W τp true) X) (X / 2) y d n -
          (dsMassIv (ds2W τp true) X (X / 2) y : ℂ) * dens d n := by
      simp only [classSum, dsWC, dsMassIv, Complex.ofReal_sum, sum_sub_distrib, sum_filter,
        sum_mul, W]
    rw [heq]
    exact hcl
  -- expansion of the left side over the moduli
  have hE1 : addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
      (dsWC (ds2W τp true) X) (Y X) n = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) *
        ∑ k ∈ Ioc (X / 2) X, (if k ≡ n [MOD d] then (W k : ℂ) else 0) * (ρ (n - k) : ℂ) := by
    rw [addCount_plus hnlo hn2X hsupp]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := mem_Ioc.mp hk; omega
    simp only [modelR, Complex.ofReal_mul, Complex.ofReal_sum, sum_filter, mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases hdk : d ∣ n - k
    · have hmod : k ≡ n [MOD d] := (Nat.modEq_iff_dvd' hkn).mpr hdk
      simp only [hdk, hmod, if_true, W, ρ]
      ring
    · have hmod : ¬ k ≡ n [MOD d] := fun h => hdk ((Nat.modEq_iff_dvd' hkn).mp h)
      simp only [hdk, hmod, if_false, W, ρ]
      simp
  have hJ : ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j) =
      ∑ k ∈ Ioc (X / 2) X, ρ (n - k) * W k :=
    sum_plus_real hnlo hn2X hsupp (ds2Rho τm X)
  have hE2 : ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j) :
      ℝ) : ℂ) = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) *
        ∑ k ∈ Ioc (X / 2) X, ((W k : ℂ) * dens d n) * (ρ (n - k) : ℂ) := by
    rw [hJ, Complex.ofReal_mul, ← weighted_density_sum hR hn1, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hdiff : addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
      (dsWC (ds2W τp true) X) (Y X) n -
      ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j) :
        ℝ) : ℂ) = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * inner d := by
    rw [hE1, hE2, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  have hnormd : ‖∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * inner d‖ ≤
      weightTotal R * (E * (2 * C)) := by
    rw [weightTotal, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hinner d hd) (abs_nonneg _)
  have h2C : 2 * C ≤ x X ^ srEps p.primeSide := by
    have := hbudget X (by omega)
    simpa [abs_of_pos (show 0 < 2 * C by positivity)] using this
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ ‖addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
          (dsWC (ds2W τp true) X) (Y X) n -
        ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j) :
          ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (fun j => ((ds2Rho τm X j * modelR R j : ℝ) : ℂ))
          (dsWC (ds2W τp true) X) (Y X) n -
        ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j) :
          ℝ) : ℂ))
    _ ≤ weightTotal R * (E * (2 * C)) := by rw [hdiff]; exact hnormd
    _ ≤ x X ^ (srNu p.primeSide + srEps p.primeSide) * (E * x X ^ srEps p.primeSide) :=
      mul_le_mul (hweight X (by omega)) (mul_le_mul_of_nonneg_left h2C hE0)
        (by positivity) (by positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring

/-- Profile convolution on the upper side of the dyadic interval. -/
theorem profile_convolution_of (hMean : ds2_marked_mean) (hRho : ds2_rho_regular) :
    DirichletLZerosOnLine → ∀ τm τp : DSTable, ds2TableOK τm → ds2TableOK τp → ds2SignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ Ioc X (Y X),
      (∑ j ∈ Icc 1 (Y X), ds2Rho τm X j * ds2W τp true X (n - j)) ≤
        ds2Limit τp * (∑ j ∈ Icc 1 (Y X), ds2Rho τm X j) + η * x X := by
  intro H τm τp hτm hτp hSigns η hη
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  set MT := ds2Limit τp with hMTdef
  have hMT : 0 ≤ MT := limit_plus_nonneg hMean H hτp hSigns
  obtain ⟨Xs, _, hsign⟩ := hSigns
  set η' := η / (2 * C) with hη'def
  have hη' : 0 < η' := by positivity
  set η₁ := η' / 4 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  set N : ℕ := ⌈4 * MT / η'⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hMTN : MT ≤ N * η' / 4 := by
    have h1 : 4 * MT / η' ≤ N := by
      rw [hNdef]; push_cast; linarith [Nat.le_ceil (4 * MT / η')]
    rw [div_le_iff₀ hη'] at h1
    linarith
  let β : ℕ → ℝ := fun i => 1 / 2 + (i : ℝ) / (2 * N)
  have hβstep : ∀ i : ℕ, β (i + 1) - β i = 1 / (2 * N) := by
    intro i
    simp only [β]
    field_simp
    push_cast
    ring
  have hβ0 : 0 ≤ β 0 := by simp only [β]; positivity
  have hblocks : ∀ᶠ X : ℕ in atTop, ∀ i : Fin N,
      |dsMassIv (ds2W τp true) X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ /
          ((β (i + 1) - β i) * x X) - MT| < η₁ := by
    rw [eventually_all]
    intro i
    have hi : (i : ℕ) + 1 ≤ N := i.isLt
    have hlo : (if true = true then (1 / 2 : ℝ) else 1 / 4) ≤ β i := by
      simp only [if_true, β]
      have : (0 : ℝ) ≤ (i : ℝ) / (2 * N) := by positivity
      linarith
    have hlt : β i < β (i + 1) := by
      have := hβstep i
      have : (0 : ℝ) < 1 / (2 * N) := by positivity
      linarith
    have hhi : β (i + 1) ≤ (if true = true then (1 : ℝ) else 1 / 2) := by
      simp only [if_true, β]
      have hc : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      have : ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hT := hMean H τp hτp true (β i) (β (i + 1)) hlo hlt hhi
    exact (Metric.tendsto_nhds.mp hT η₁ hη₁).mono fun X hX => by
      rwa [Real.dist_eq] at hX
  obtain ⟨Xb, hXb⟩ := eventually_atTop.1 hblocks
  let Xg : ℕ := ⌈2 * ((N : ℝ) + 1) * MT / η'⌉₊
  refine ⟨max Xρ (max Xs (max Xb Xg)), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnlo, hn2X⟩ := mem_Ioc.mp hn
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ds2Rho τm X j| ≤ C := fun j =>
    abs_le.mpr ⟨by linarith [(hρpt j).1], (hρpt j).2.1⟩
  have hsupp : ∀ k, k ∉ dsIv true X → ds2W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  have hw : ∀ k, 0 ≤ ds2W τp true X k := fun k => (hsign X (by omega) k).2.1
  -- block ends and lengths
  let a : ℕ → ℕ := fun i => ⌊β i * x X⌋₊
  let ℓ : ℝ := x X / (2 * N)
  have hℓ : 0 ≤ ℓ := by positivity
  have hstepx : ∀ i : ℕ, (β (i + 1) - β i) * x X = ℓ := by
    intro i; rw [hβstep]; simp only [ℓ]; ring
  have ha0 : a 0 = X / 2 := by
    simp only [a, β, Nat.cast_zero, zero_div, add_zero]
    exact floor_half X
  have haN : a N = X := by
    simp only [a, β]
    rw [show (1 / 2 + (N : ℝ) / (2 * N)) * x X = (X : ℝ) by
      unfold x; field_simp; ring]
    exact Nat.floor_natCast X
  have hmono : ∀ i < N, a i ≤ a (i + 1) := by
    intro i _
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hβnn : ∀ i : ℕ, 0 ≤ β i * x X := by
    intro i; simp only [β]; positivity
  have hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1 := by
    intro i _
    rw [← hstepx i, sub_mul]
    refine floor_diff _ _ (hβnn i) ?_
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), ds2W τp true X k - MT * ℓ| ≤ η₁ * ℓ := by
    intro i hi
    have h := hXb X (by omega) ⟨i, hi⟩
    simp only at h
    rw [hstepx i] at h
    have hℓpos : 0 < ℓ := by positivity
    have : ∑ k ∈ Ioc (a i) (a (i + 1)), ds2W τp true X k - MT * ℓ =
        (dsMassIv (ds2W τp true) X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ / ℓ - MT) * ℓ := by
      simp only [dsMassIv, a]
      field_simp
    rw [this, abs_mul, abs_of_pos hℓpos]
    exact mul_le_mul_of_nonneg_right h.le hℓ
  have hunif := uniform_partial (ds2W τp true X) hw a N MT η₁ ℓ hMT hη₁.le hℓ hmono hlen hblock
  -- the uniform bound is at most `η' x`
  have hXg : 2 * ((N : ℝ) + 1) * MT / η' ≤ x X := by
    exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast (show Xg ≤ X by omega) : ((Xg : ℕ) : ℝ) ≤ (X : ℝ))
  have hNℓ : (N : ℝ) * ℓ = x X / 2 := by simp only [ℓ]; field_simp
  have hℓle : ℓ ≤ x X / 2 := by
    simp only [ℓ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  have hbound : (N : ℝ) * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) ≤ η' * x X := by
    have h1 : ((N : ℝ) + 1) * MT ≤ η' * x X / 2 := by
      rw [div_le_iff₀ hη'] at hXg
      linarith
    have h2 : MT * ℓ ≤ η' * x X / 8 := by
      have : MT * ℓ = MT / N * (x X / 2) := by simp only [ℓ]; field_simp
      rw [this]
      have : MT / N ≤ η' / 4 := by rw [div_le_iff₀ hNpos]; linarith
      nlinarith
    have h3 : η₁ * ℓ ≤ η₁ * (x X / 2) := mul_le_mul_of_nonneg_left hℓle hη₁.le
    have h4 : (N : ℝ) * (η₁ * ℓ) = η₁ * (x X / 2) := by rw [← mul_assoc, mul_comm (N : ℝ),
      mul_assoc, hNℓ]
    nlinarith
  have hB : ∀ y, X / 2 ≤ y → y ≤ X →
      |∑ k ∈ Ioc (X / 2) y, (ds2W τp true X k - MT)| ≤ η' * x X := by
    intro y h1 h2
    have := hunif y (by rw [ha0]; exact h1) (by rw [haN]; exact h2)
    rw [ha0] at this
    exact this.trans hbound
  have habel := abel_profile_real (fun k => ds2W τp true X k - MT) (ds2Rho τm X) hnlo hn2X
    hB hρabs hvar
  have hJ := sum_plus_real hnlo hn2X hsupp (ds2Rho τm X)
  -- the shifted profile mass is part of the total mass
  have hshift : ∑ k ∈ Ioc (X / 2) X, ds2Rho τm X (n - k) ≤ ∑ j ∈ Icc 1 (Y X), ds2Rho τm X j := by
    have hinj : Set.InjOn (fun k => n - k) (Ioc (X / 2) X : Set ℕ) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, mem_Ioc] at hu hv
      simp only at huv
      omega
    rw [← sum_image (f := ds2Rho τm X) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => (hρpt j).1)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, (Nat.sub_le n k).trans hn2X⟩
  have hsplit : ∑ k ∈ Ioc (X / 2) X, ds2Rho τm X (n - k) * ds2W τp true X k =
      ∑ k ∈ Ioc (X / 2) X, (ds2W τp true X k - MT) * ds2Rho τm X (n - k) +
        MT * ∑ k ∈ Ioc (X / 2) X, ds2Rho τm X (n - k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hηx : η' * x X * (2 * C) = η * x X := by
    simp only [η']; field_simp
  rw [hJ, hsplit]
  have h1 := (abs_le.mp habel).2
  have h2 := mul_le_mul_of_nonneg_left hshift hMT
  linarith

end

end Goldbach.FewPairsDS2
