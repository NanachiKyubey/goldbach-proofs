import Goldbach.DoubleSieve4GapAuxModel
import Goldbach.DoubleSieve4GapAuxProfile
import Goldbach.SieveRange4Gap

/-! # Double sieve 4, module G2: the joint model gap and the two-branch test

Parametrized copy of `DoubleSieveGap` (exponent `83/641`; density mesh `82048`; the profile mass is the
sum of the two parts `ds4Rho = ds4Rho2 + ds4Rho5`, `ds4RMass = ds4RMassK 2 + ds4RMassK 5`).

* `ds4_gap_of`: a certificate with net `c` gives the joint gap `ds4Gap τm τp (c/16)` (Lemma G,
  Corollary G′). Inputs: the interfaces of modules M2s, M2m, A2r, A2m and C2 as hypotheses; the
  module-G2 theorems `ds4_pointwise_of`, `ds4_model_minus_of`, `ds4_model_plus_of`,
  `ds4_profile_convolution_of` are used directly.
* `ds4_mixed_test_of`: the gap gives the two-term spectral test (two-term form of
  `sr4_mixed_test_of`).

Also re-exported here: `ds4_pointwise_of`, `ds4_model_minus_of`, `ds4_model_plus_of`
(`DoubleSieve4GapAuxModel`) and `ds4_profile_convolution_of` (`DoubleSieve4GapAuxProfile`). -/

namespace Goldbach

open Finset Filter
open SieveRangeShell (grid_pos target_fourier_eq)
open SieveRangeGap (nu_pos)
open scoped Classical Topology

noncomputable section

namespace DoubleSieve4Gap

/-! ## Certified bounds of the two limits -/

lemma list_sum_map_neg (g : List ℕ → ℝ) :
    ∀ l : List (List ℕ), (l.map fun b => -g b).sum = -(l.map g).sum
  | [] => by simp
  | b :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, list_sum_map_neg g l]
    ring

lemma ds4Num_neg (τ : DSTable) (b : List ℕ) : ds4Num (dsNeg τ) b = -ds4Num τ b := by
  simp only [ds4Num, dsNeg]
  split_ifs <;> simp

lemma ds4Lin_neg (τ : DSTable) : ds4Lin (dsNeg τ) = -ds4Lin τ := by
  unfold ds4Lin
  rw [← list_sum_map_neg]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [ds4BoxCoeff, ds4Num_neg, Int.cast_neg, neg_div, neg_mul]

lemma ds4TableOK_neg {τ : DSTable} (hτ : ds4TableOK τ) : ds4TableOK (dsNeg τ) := by
  intro b
  simpa only [dsNeg, abs_neg] using hτ b

/-- The grid error at the node `i = 82048`, i.e. `s = 1`. -/
lemma grid_one (hGrid : ds4_grid_error) (hDelay : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) :
    |ds4F 1 - ((ds4Gv f 82048 : ℚ) : ℝ)| ≤ (ds4GridErr : ℝ) := by
  have h := hGrid hDelay f hf 82048 (by simp)
  have e1 : ((82048 : ℕ) : ℝ) / 82048 = 1 := by norm_num
  rwa [e1] at h

/-- `ds4Net`'s lower bracket: `(ds4Gv f 82048 - gridErr) + ds4MeanLB τ f ≤ ds4Limit τ`. -/
lemma limit_lower (hGrid : ds4_grid_error) (hDelay : ds_delay) (hLB : ds4_mean_lower)
    {τ : DSTable} (hτ : ds4TableOK τ) {f : ℕ → ℕ} (hf : ds4GridOK f) :
    (((ds4Gv f 82048 - ds4GridErr : ℚ) : ℝ) + ds4MeanLB τ f) ≤ ds4Limit τ := by
  have h1 := (abs_le.mp (grid_one hGrid hDelay hf)).1
  have h2 := hLB hDelay τ f hτ hf
  unfold ds4Limit
  push_cast
  linarith

/-- `ds4Net`'s upper bracket: `ds4Limit τ ≤ (ds4Gv f 82048 + gridErr) - ds4MeanLB (dsNeg τ) f`. -/
lemma limit_upper (hGrid : ds4_grid_error) (hDelay : ds_delay) (hLB : ds4_mean_lower)
    {τ : DSTable} (hτ : ds4TableOK τ) {f : ℕ → ℕ} (hf : ds4GridOK f) :
    ds4Limit τ ≤ (((ds4Gv f 82048 + ds4GridErr : ℚ) : ℝ) - ds4MeanLB (dsNeg τ) f) := by
  have h1 := (abs_le.mp (grid_one hGrid hDelay hf)).2
  have h2 := hLB hDelay (dsNeg τ) f (ds4TableOK_neg hτ) hf
  rw [ds4Lin_neg] at h2
  unfold ds4Limit
  push_cast
  linarith

lemma limit_plus_nonneg (hMean : ds4_marked_mean) (H : DirichletLZerosOnLine) {τ : DSTable}
    (hτ : ds4TableOK τ) (hSigns : ds4SignsPlus τ) : 0 ≤ ds4Limit τ := by
  obtain ⟨Xs, _, hsign⟩ := hSigns
  have hT := hMean H τ hτ true (1 / 2) 1 (by simp) (by norm_num) (by simp)
  refine ge_of_tendsto hT (eventually_atTop.2 ⟨Xs, fun X hX => ?_⟩)
  apply div_nonneg _ (by unfold x; positivity)
  exact sum_nonneg fun k _ => (hsign X hX k).2.1

lemma floor_half_x (X : ℕ) : ⌊(1 / 2 : ℝ) * x X⌋₊ = X / 2 := floor_half X

lemma floor_quarter (X : ℕ) : ⌊(1 / 4 : ℝ) * x X⌋₊ = X / 4 := by
  unfold x
  rw [show (1 / 4 : ℝ) * (X : ℝ) = (X : ℝ) / ((4 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

/-- The minorant mass on `(X/4, X/2]` from its limiting mean. -/
lemma mass_minus_lower (hMean : ds4_marked_mean) (H : DirichletLZerosOnLine) {τ : DSTable}
    (hτ : ds4TableOK τ) {η : ℝ} (hη : 0 < η) :
    ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (ds4Limit τ - η) * (x X / 4) ≤ dsMassIv (ds4W τ false) X (X / 4) (X / 2) := by
  have hT := hMean H τ hτ false (1 / 4) (1 / 2) (by simp) (by norm_num) (by simp)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hT η hη)
  refine ⟨X₁ + 1, fun X hX => ?_⟩
  have h := hX₁ X (by omega)
  rw [Real.dist_eq, floor_quarter, floor_half_x] at h
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (1 / 2 - 1 / 4 : ℝ) * x X := by positivity
  have h' := (abs_lt.mp h).1
  have e : dsMassIv (ds4W τ false) X (X / 4) (X / 2) =
      dsMassIv (ds4W τ false) X (X / 4) (X / 2) / ((1 / 2 - 1 / 4) * x X) *
        ((1 / 2 - 1 / 4) * x X) := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right (show ds4Limit τ - η ≤
    dsMassIv (ds4W τ false) X (X / 4) (X / 2) / ((1 / 2 - 1 / 4) * x X) by linarith) hpos.le
  linarith

/-- The centred overshoot splits into `R'` and its model. -/
lemma addCount_dsfR (τ : DSTable) (X : ℕ) (ps : SRParams) (g : ℕ → ℂ) (n : ℕ) :
    addCount (ds4fR τ X ps) g (Y X) n =
      addCount (fun j => ((ds4R τ X j : ℝ) : ℂ)) g (Y X) n -
        addCount (fun j => ((ds4Rho τ X j * modelR (srR₀ X ps) j : ℝ) : ℂ)) g (Y X) n := by
  unfold addCount
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [ds4fR, if_pos (mem_filter.mp hj).1]
  push_cast
  ring

/-- Fourier inversion of one mixed coefficient summed over a target set. -/
lemma test_inversion (f g : ℕ → ℂ) (X : ℕ) (A : Finset ℕ) (hA : ∀ n ∈ A, n ≤ Y X) :
    ∑ k ∈ grid (P X), expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
        (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k) =
      (P X : ℂ) * ∑ n ∈ A, addCount f g (Y X) n := by
  calc
    _ = ∑ k ∈ grid (P X), ∑ n ∈ A, expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
        e (-(n : ℝ) * α_k X k) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
    _ = ∑ n ∈ A, ∑ k ∈ grid (P X), expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
        e (-(n : ℝ) * α_k X k) := sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hnY := hA n hn
      have hP := PowerSavingShell.twice_Y_lt_P X
      exact sr_mixed_inversion_of f g (Y X) (P X) n hP (by omega)

/-- `x^u ≤ c x / 48` eventually, for `u = 1 - δ`, `δ > 0`. -/
lemma rpow_budget {c : ℝ} (hc : 0 < c) {u : ℝ} (δ : ℝ) (hδ : 0 < δ) (hu : δ + u = 1) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → x X ^ u ≤ c * x X / 48 := by
  obtain ⟨X₁, hX₁, herr⟩ := ps_log_budget_of (48 / c) δ 0 hδ
  refine ⟨X₁, hX₁, fun X hX => ?_⟩
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hb : 48 / c ≤ x X ^ δ := by
    simpa [abs_of_pos (show 0 < 48 / c by positivity)] using herr X hX
  calc
    _ = (c / 48) * ((48 / c) * x X ^ u) := by field_simp
    _ ≤ (c / 48) * (x X ^ δ * x X ^ u) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx, hu, Real.rpow_one]; ring

/-- `C √x L^3 ≤ c x / 48` eventually. -/
lemma sqrt_budget {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C * Real.sqrt (x X) * L X ^ 3 ≤ c * x X / 48 := by
  obtain ⟨X₁, hX₁, hproper⟩ := ps_log_budget_of (48 * C / c) (1 / 2) 3 (by norm_num)
  refine ⟨X₁, hX₁, fun X hX => ?_⟩
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hb : (48 * C / c) * L X ^ 3 ≤ x X ^ (1 / 2 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 48 * C / c by positivity)] using hproper X hX
  calc
    _ = (c / 48) * (Real.sqrt (x X) * ((48 * C / c) * L X ^ 3)) := by
      field_simp
    _ ≤ (c / 48) * (Real.sqrt (x X) * x X ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx.le]; ring

end DoubleSieve4Gap

open DoubleSieve4Gap

/-! ## The joint gap -/

theorem ds4_gap_of (hSm : ds4_signs_minus) (hSp : ds4_signs_plus) (hRb : ds4_R_basic)
    (hCl : ds4_classes) (hMean : ds4_marked_mean) (hRho : ds4_rho_regular)
    (hMass2 : ds4_rho_mass2) (hMass5 : ds4_rho_mass5)
    (hDelay : ds_delay) (hGrid : ds4_grid_error) (hLB : ds4_mean_lower) : ds4_gap := by
  intro τm τp c hc hCert H p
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
  have hηc : η * (5 + Up) ≤ c / 2 := by
    have : η * (2 * (6 + Up)) = c := by rw [hηdef]; field_simp
    nlinarith only [this, hη, hUp0]
  -- inputs
  obtain ⟨C₀, hC₀, Xpw, hXpw, hpw⟩ := ds4_pointwise_of τm τp hSignsM hSignsP hRb hτm
  obtain ⟨Xmm, _, hmm⟩ := ds4_model_minus_of hCl H τm hτm hSignsM p
  obtain ⟨Xmp, _, hmp⟩ := ds4_model_plus_of hCl hRho H τm τp hτm hτp hSignsP p
  obtain ⟨Xpc, _, hpc⟩ := ds4_profile_convolution_of hMean hRho H τm τp hτm hτp hSignsP η hη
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
  obtain ⟨Xp, _, hproper⟩ := sqrt_budget hc hC₀
  let X₁ := max Xpw (max Xmm (max Xmp (max Xpc (max Xrm₂ (max Xrm₅ (max Xρ (max Xmi (max Xs
    (max Xr (max Xe₁ (max Xe₂ Xp)))))))))))
  refine ⟨X₁, hXpw.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4, hX5, hX5', hX6, hX7, hX8, hX9, hX10, hX11, hX12⟩ := hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnrange, heven, -, hnlo, -⟩ := target_mem hn
  have hnI : n ∈ Icc X (Y X) := mem_Icc.mpr hnrange
  have hsupp : ∀ j, j ∉ srI X → ds4W τm false X j = 0 := fun j hj =>
    (hsign X (by omega) j).1 (by rwa [dsIv_false])
  have hR : 2 ≤ srR₀ X p.primeSide := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries : 1 ≤ singularTrunc (srR₀ X p.primeSide) n := singularTrunc_ge_one hR heven (by omega)
  -- the four coefficient bounds
  have hP := hpw X (by omega) n hn
  have hM1 := abs_le.mp (hmm X (by omega) n hnI)
  have hM2 := abs_le.mp (hmp X (by omega) n hn)
  have hJ := hpc X (by omega) n hn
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
  -- assembly
  have hcen : (addCount (dsWC (ds4W τm false) X) (srf₀ X p.primeSide) (Y X) n).re =
      (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
        (addCount (dsWC (ds4W τm false) X) (model (srR₀ X p.primeSide)) (Y X) n).re :=
    SieveRange4Gap.centered_count_re (W := ds4W τm false) p.primeSide hX₀ hnI hsupp
  rw [hcen, addCount_dsfR, Complex.sub_re]
  have e𝔖 : 𝔖 * (massI - J) = massI * 𝔖 - 𝔖 * J := by ring
  linarith only [hP, hM1.1, hM1.2, hM2.1, hM2.2, hSD, hD, e𝔖, hErr₁, hErr₂, hErrP]

/-! ## The two-branch test -/

theorem ds4_mixed_test_of : ds4_mixed_test := by
  intro τm τp c hGap H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := by
    intro n hn
    have h2 := (mem_filter.mp (hA.1 hn)).1
    exact (mem_Icc.mp (mem_Icc.mpr (Exc.mem_sumFailures.mp h2).1)).2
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
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA.1 hn))).trans_eq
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
end Goldbach
