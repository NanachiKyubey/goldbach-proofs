import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedSoundness
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Self-Verified Coarse-Step Plain-Linear Slab Bridge on `[3684, 57600]` (`CoarseLinearBridge.lean`)

Bridges `[3684, 57600]` (`10 ^ 1600 ≤ N ≤ 10 ^ 25000`) to `TailPureGRH`'s `X_tail = 10 ^ 25000`
using 100% first-principles kernel-verified multi-resolution coarse-step plain-linear `w(x) = 1 - x`
slabs (`step ∈ {2, 4, 8, 16, 32}`, shared DP trajectories `dpStep ∈ {4, 8, 16, 32}`):

1. **Certified Rational / Exponential Endpoint Bridges**:
   - `log2I_mem`, `exp_3684_lt_ten_pow_1600`, `log_ge_3684_of_ge_1e1600`,
   - `coarse_ten_pow_1600_lt_exp_3685`, `ten_pow_25000_lt_exp_57600`, `log_le_57600_of_le_1e25000`.
2. **Product Sieve & Outward `linearCoarseCoeffHi` Combinatorial Soundness**:
   - `product_sieve_sandwich`, `linearCoarseCoeff_le_hi`, `coarse_progression_bound_of_grh`.
3. **Pure-GRH Analytic Soundness & End-to-End `[10^1600, 10^25000]` Theorem**:
   - Discharges `CoarseLinearAnalyticPremise` from `CoarseOrdinarySoundness.coarseOrdLoDP_sound` +
     `CoarseSwitchedSoundness.coarseSwitchedHiDP_sound` + `OrdinaryBudget.chen_pointwise_weighted_strict_ineq`
     under pure GRH (`CitedPremises.UpstreamGRHPremise`),
   - Exports `coarse_1e1600_to_1e25000_pure_grh`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators ArithmeticFunction.Omega

/-! ## 1. Certified `log 2` Enclosure & Endpoint Bridges (`10^1600 > e^3684`, `10^25000 < e^57600`) -/

/-- Certifies `0.6931471805 ≤ Real.log 2 ≤ 0.6931471806` (`log2I` in `CoarseTypes.lean`). -/
theorem log2I_mem : GridI.Mem (Real.log 2) log2I := by
  unfold GridI.Mem log2I SCALE
  dsimp only
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp ((6931471805 : ℤ) / (10000000000 : ℤ) : ℝ) ≤
        (109050773266 / 100000000000 : ℝ) ^ 8 := by
      apply exp_upper_of_dyadic 8 12 (by decide) (by decide)
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
    exact h1.trans (by norm_num)
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (1090507732668 / 1000000000000 : ℝ) ^ 8 ≤
        Real.exp ((6931471806 : ℤ) / (10000000000 : ℤ) : ℝ) := by
      apply exp_lower_of_dyadic 8 12 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact le_trans (by norm_num) h2

/-- Lower bridge inequality: `Real.exp 3684 < (10 : ℝ) ^ 1600` (`3684 < 1600 * log 10 ≈ 3684.136`). -/
theorem exp_3684_lt_ten_pow_1600 : Real.exp 3684 < (10 : ℝ) ^ 1600 := by
  have hbase : Real.exp (921 / 400 : ℝ) < (10 : ℝ) := by
    have hstep : Real.exp (921 / 400 : ℝ) ≤ (133351 / 100000 : ℝ) ^ 8 := by
      apply exp_upper_of_dyadic 8 10 (by decide) (by decide)
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
    exact lt_of_le_of_lt hstep (by norm_num)
  have hlog : (921 / 400 : ℝ) < Real.log 10 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hbase
  have h10 : (10 : ℝ) ^ (1600 : ℕ) = Real.exp (((1600 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change Real.exp 3684 < (10 : ℝ) ^ (1600 : ℕ)
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

/-- Lower endpoint bridge from `10 ^ 1600 ≤ N` to `(3684 : ℝ) ≤ Real.log (N : ℝ)`. -/
theorem log_ge_3684_of_ge_1e1600 {N : ℕ} (hlo : 10 ^ 1600 ≤ N) :
    (3684 : ℝ) ≤ Real.log (N : ℝ) := by
  have hloR : (10 : ℝ) ^ 1600 ≤ (N : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hlo)
  have hpos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos 3684) (exp_3684_lt_ten_pow_1600.le.trans hloR)
  rw [Real.le_log_iff_exp_le hpos]
  exact exp_3684_lt_ten_pow_1600.le.trans hloR

/-- Lower bridge inequality: `(10 : ℝ) ^ 1600 < Real.exp 3685` (`1600 * log 10 ≈ 3684.136 < 3685`). -/
theorem coarse_ten_pow_1600_lt_exp_3685 : (10 : ℝ) ^ 1600 < Real.exp 3685 := by
  have hbase : (10 : ℝ) < Real.exp (737 / 320 : ℝ) := by
    have hstep : (17785 / 10000 : ℝ) ^ 4 ≤ Real.exp (737 / 320 : ℝ) := by
      apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog : Real.log 10 < (737 / 320 : ℝ) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hbase
  have h10 : (10 : ℝ) ^ (1600 : ℕ) = Real.exp (((1600 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (1600 : ℕ) < Real.exp 3685
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

/-- Upper bridge inequality: `(10 : ℝ) ^ 25000 < Real.exp 57600` (`25000 * log 10 ≈ 57564.63 < 57600`). -/
theorem ten_pow_25000_lt_exp_57600 : (10 : ℝ) ^ 25000 < Real.exp 57600 := by
  have hbase : (10 : ℝ) ^ 10 < Real.exp (576 / 25 : ℝ) := by
    have hstep : (1284 / 625 : ℝ) ^ 32 ≤ Real.exp (576 / 25 : ℝ) := by
      apply exp_lower_of_dyadic 32 10 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog10 : (10 : ℝ) * Real.log 10 < (576 / 25 : ℝ) := by
    have h1 : Real.log ((10 : ℝ) ^ 10) < (576 / 25 : ℝ) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr hbase
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have h10 : (10 : ℝ) ^ (25000 : ℕ) = Real.exp (((25000 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (25000 : ℕ) < Real.exp 57600
  rw [h10]
  exact Real.exp_lt_exp.mpr (by push_cast; linarith)

/-- Upper endpoint bridge from `N ≤ 10 ^ 25000` (`TailPureGRH` cutoff) to `Real.log (N : ℝ) ≤ 57600`. -/
theorem log_le_57600_of_le_1e25000 {N : ℕ} (hhi : N ≤ 10 ^ 25000) :
    Real.log (N : ℝ) ≤ (57600 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos)]
    have hN : (N : ℝ) ≤ (10 : ℝ) ^ 25000 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hhi)
    exact hN.trans ten_pow_25000_lt_exp_57600.le

/-! ## 2. Product-Sieve Sandwich & `linearCoarseCoeffHi` Soundness (`OrdinaryProgressionBounds`) -/

theorem product_sieve_sandwich {I₀ L₀ U₀ I₁ L₁ U₁ : ℝ}
    (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁)
    (hL₀ : L₀ ≤ I₀) (hU₀ : I₀ ≤ U₀)
    (hL₁ : L₁ ≤ I₁) (hU₁ : I₁ ≤ U₁) :
    L₀ * U₁ + U₀ * L₁ - U₀ * U₁ ≤ I₀ * I₁ ∧ I₀ * I₁ ≤ U₀ * U₁ := by
  have hU₁_nn : 0 ≤ U₁ := hI₁.trans hU₁
  constructor
  · have hid : I₀ * I₁ - (L₀ * U₁ + U₀ * L₁ - U₀ * U₁) =
        (I₀ - L₀) * U₁ + I₀ * (I₁ - L₁) + (U₀ - I₀) * (U₁ - L₁) := by ring
    have h1 : 0 ≤ (I₀ - L₀) * U₁ := mul_nonneg (sub_nonneg.mpr hL₀) hU₁_nn
    have h2 : 0 ≤ I₀ * (I₁ - L₁) := mul_nonneg hI₀ (sub_nonneg.mpr hL₁)
    have h3 : 0 ≤ (U₀ - I₀) * (U₁ - L₁) :=
      mul_nonneg (sub_nonneg.mpr hU₀) (sub_nonneg.mpr (hL₁.trans hU₁))
    linarith
  · have hid : U₀ * U₁ - I₀ * I₁ = (U₀ - I₀) * U₁ + I₀ * (U₁ - I₁) := by ring
    have h1 : 0 ≤ (U₀ - I₀) * U₁ := mul_nonneg (sub_nonneg.mpr hU₀) hU₁_nn
    have h2 : 0 ≤ I₀ * (U₁ - I₁) := mul_nonneg hI₀ (sub_nonneg.mpr hU₁)
    linarith

theorem linearCoarseCoeff_le_hi {b mTot : ℕ} {logD logN : ℝ}
    (hD : logD ≤ (mTot : ℝ)) (hN : logN ≤ (b : ℝ)) :
    max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * logD) + logN / 800 ≤
      (linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ) :=
  linearCoarseCoeff_le_hi' hD hN

theorem coarse_progression_bound_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r b mTot : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (b : ℝ))
    (hdM : Real.log (d : ℝ) ≤ (mTot : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime
        BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel (N : ℝ) 1 d r -
      ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ)) := by
  have h1 := linear_progression_error_bound_plain hGRH hd_odd hcop hLN42 hdN
  have h2 := linearCoarseCoeff_le_hi hdM hNb
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-! ## 3. Linear-Weight Chen `1 + 2` Score & Ledger Unpacking from `checkCoarseCellDP` -/

noncomputable def linearGoodChenScore (N : ℕ) (volNorm : ℝ) : ℝ :=
  (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
      (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * volNorm)

theorem exists_chen_rep_of_linearGoodChenScore_pos {N : ℕ} {volNorm : ℝ}
    (hN : 0 < N) (hvol : 0 < volNorm) (hpos : 0 < linearGoodChenScore N volNorm) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  unfold linearGoodChenScore at hpos
  have hden : 0 < ((N : ℝ) / 2) * volNorm := by
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hsum_pos :
      0 < ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
          (1 - (p : ℝ) / (N : ℝ)) := by
    by_contra hle
    push Not at hle
    have hdiv_nonpos := div_nonpos_of_nonpos_of_nonneg hle hden.le
    linarith
  have hnonempty :
      ((Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  rcases hnonempty with ⟨p, hp⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  refine ⟨p, N - p, hp.2.1, Nat.sub_pos_of_lt hp.1, (Nat.add_sub_of_le hp.1.le).symm, hp.2.2⟩

/-- Alias for `coarseOrdLoDP` (`CoarseOrdinarySoundness`). -/
abbrev coarseOrdinaryLoDP := coarseOrdLoDP

/-- Unpacks `checkCoarseCellDP = true` into the geometric bounds and exact ledger identity
    `c.netMarginLo = ordLo - swHi > 0`. -/
theorem checkCoarseCellDP_unpack {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {c : CoarseCellCertDP}
    (hok : checkCoarseCellDP gs trajs envTab c = true) :
    3684 ≤ c.a ∧
    c.a < c.b ∧
    c.zBin < c.yBin ∧
    c.yBin ≤ c.ordCap ∧
    c.b < (c.zBin + 3 * c.yBin) * c.step ∧
    8 ≤ c.zBin * c.step ∧
    8 ≤ c.yBin * c.step ∧
    0 < c.netMarginLo ∧
    ∃ (g gDp : CoarsePrimeGrid) (traj : CoarseDpGridTraj) (ordLo swHi : Int),
      findCoarseGrid gs c.step = some g ∧
      findCoarseGrid gs c.dpStep = some gDp ∧
      findDpTraj trajs c.dpStep = some traj ∧
      5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a ∧
      coarseOrdinaryLoDP gs trajs c = some ordLo ∧
      coarseSwitchedHiDP gs envTab c = some swHi ∧
      c.netMarginLo = ordLo - swHi := by
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  refine ⟨u.ha3684, by have := u.hab; omega, by have := u.hzy4; omega, u.hy_ord,
    by have := u.hb_lt_zy; omega, u.hz8, u.hy8, u.hnet_pos, ?_⟩
  refine ⟨u.g, u.gDp, u.traj,
    SCALE - c.lowerGapHi - u.lowerCharge - ceilDiv u.firstSum 2 - u.sqSum - (c.tailHi + c.endpointOrdHi),
    ceilDiv (c.smoothedMassHi * ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE) SCALE + u.remHi + c.swEndHi,
    u.hfg, u.hfgDp, u.hftr, u.hcap_bound, ?_, ?_, ?_⟩
  · unfold coarseOrdinaryLoDP coarseOrdLoDP
    have hrat0 : (u.dpRatio == 0) = false := by
      rcases u.hdpRatio_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    simp only [← u.hdpRatio_def, hrat0, Bool.false_eq_true, ↓reduceIte,
      u.hfg, u.hfgDp, u.hftr, u.hgz, u.hcz, u.hlchg, u.hfw, u.hsw,
      bne_self_eq_false, Bind.bind, Option.bind]
  · unfold coarseSwitchedHiDP
    simp only [u.hfold, u.hrem_to, Bind.bind, Option.bind]
  · have := u.hnet_eq; omega

/-! ## 4. Pure-GRH Analytic Premise Discharge (`CoarseOrdinarySoundness` + `CoarseSwitchedSoundness`) -/

/-- Plain-linear slab analytic enclosure premise coupling `CoarseOrdinarySoundness.coarseOrdLoDP_sound`
    and `CoarseSwitchedSoundness.coarseSwitchedHiDP_sound` on a self-verified `(gs, trajs, envTab, envs)`
    bundle under pure GRH (`CitedPremises.UpstreamGRHPremise`). -/
def CoarseLinearAnalyticPremise (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (envs : List CoarseEnvEntry) : Prop :=
  CitedPremises.UpstreamGRHPremise →
  checkCoarseSharedGrids gs = true →
  (∀ t ∈ trajs, CoarseDpGridTrajValid gs t) →
  envTab.size = envs.length →
  checkCoarseEnvList gs envTab 0 envs = true →
  ∀ (c : CoarseCellCertDP) (g gDp : CoarsePrimeGrid) (traj : CoarseDpGridTraj) (ordLo swHi : Int) (N : ℕ),
    checkCoarseCellDP gs trajs envTab c = true →
    c.b ≤ 57600 →
    300 ≤ c.zBin * c.step →
    (∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step) →
    findCoarseGrid gs c.step = some g →
    findCoarseGrid gs c.dpStep = some gDp →
    findDpTraj trajs c.dpStep = some traj →
    5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a →
    c.b < (c.zBin + 3 * c.yBin) * c.step →
    Even N →
    (c.a : ℝ) ≤ Real.log (N : ℝ) →
    Real.log (N : ℝ) ≤ (c.b : ℝ) →
    coarseOrdinaryLoDP gs trajs c = some ordLo →
    coarseSwitchedHiDP gs envTab c = some swHi →
    ∃ volNorm : ℝ, 0 < volNorm ∧
      ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) ≤ linearGoodChenScore N volNorm

/-- **Discharges `CoarseLinearAnalyticPremise` unconditionally from pure GRH** using
    `CoarseOrdinarySoundness.coarseOrdLoDP_sound`, `CoarseSwitchedSoundness.coarseSwitchedHiDP_sound`,
    and `OrdinaryBudget.chen_pointwise_weighted_strict_ineq`. -/
theorem coarseLinearAnalyticPremise_of_grh
    (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (envs : List CoarseEnvEntry) :
    CoarseLinearAnalyticPremise gs trajs envTab envs := by
  intro hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj ordLo swHi N
    hok hRight hZ300 hGridMax _ _ _ _ hzy3 hEven hlo hhi hord hsw
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by
      exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)
    linarith only [hlo, ha_pos]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)) hlo
  set Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
  set Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even hEven Z
  have hord_bd := coarseOrdLoDP_sound hGRH hGrids hTrajs hGridMax hok hRight hord hEven hlo hhi
  have hsw_bd := coarseSwitchedHiDP_sound hGRH hGrids hTrajs hEnvSz hEnvs hGridMax hok hRight hZ300 hsw hEven hlo hhi
  have hZ1 : 1 ≤ Z := Real.one_le_exp (Nat.cast_nonneg _)
  have hZY : Z ≤ Y :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right c.step (by have := u.hzy4; omega))
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) < ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by
      have h1 : (c.b : ℝ) < (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) := by exact_mod_cast hzy3
      have h2 : (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) =
          ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by push_cast; ring
      linarith only [hhi, h1, h2]
    have hexp_eq : Z * Y ^ 3 = Real.exp (((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ)) := by
      dsimp only [Z, Y]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    rw [hexp_eq, ← Real.exp_log hNR]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hchen := chen_pointwise_weighted_strict_ineq .linear hZ1 hZY hNY
  have hdiff_le :
      ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
      weightedChenCountStrict .linear N := by
    rw [sub_mul]
    linarith only [hord_bd, hsw_bd, hchen]
  have hstrict_le_good :
      weightedChenCountStrict .linear N ≤
        Real.log (N : ℝ) *
          ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
            (1 - (p : ℝ) / (N : ℝ)) := by
    unfold weightedChenCountStrict
    rw [Finset.mul_sum]
    have hsub :
        (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2) ⊆
        (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨hp.1, hp.2.1, ?_⟩
      simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hp.2.2.2
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      unfold primeShiftWeight modeWeight
      have h1 : 0 ≤ (1 : ℝ) - (p : ℝ) / (N : ℝ) := by
        have : (p : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hp.1.le)
        linarith
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hp.2.1.pos) (by exact_mod_cast hp.1.le)
      exact mul_le_mul_of_nonneg_right hlog_le h1
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      have h1 : 0 ≤ (1 : ℝ) - (p : ℝ) / (N : ℝ) := by
        have : (p : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hp.1.le)
        linarith
      exact mul_nonneg hlogN_pos.le h1
  refine ⟨sieveVolume N Z / Real.log (N : ℝ), div_pos hV_pos hlogN_pos, ?_⟩
  unfold linearGoodChenScore
  have hmode : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := by
    unfold modeVolumeX modeNormConst; ring
  rw [hmode] at hdiff_le
  have hden_pos : 0 < ((N : ℝ) / 2) * sieveVolume N Z := by positivity
  have h1 : (ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ) ≤
      (Real.log (N : ℝ) * ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * sieveVolume N Z) :=
    (le_div_iff₀ hden_pos).mpr (hdiff_le.trans hstrict_le_good)
  have hrew :
      (Real.log (N : ℝ) * ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * sieveVolume N Z) =
      (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2),
        (1 - (p : ℝ) / (N : ℝ))) / (((N : ℝ) / 2) * (sieveVolume N Z / Real.log (N : ℝ))) := by
    field_simp [hNR.ne', hV_pos.ne', hlogN_pos.ne']
  exact h1.trans_eq hrew

/-! ## 5. Per-Cell Extra Bounds Check & End-to-End Cover Soundness -/

private def coarseSharedMaxBin : Nat → Nat
  | 2 => 3212
  | 4 => 3208
  | 8 => 3208
  | 16 => 3208
  | 32 => 1808
  | _ => 0

private theorem coarseSharedGrids_maxBin_eq :
    ∀ gr ∈ coarseSharedGrids.grids, coarseSharedMaxBin gr.step = gr.maxBin := by
  intro gr hgr
  simp only [coarseSharedGrids, List.mem_cons, List.not_mem_nil, or_false] at hgr
  rcases hgr with rfl | rfl | rfl | rfl | rfl <;> rfl

private def checkCoarseCellExtra (c : CoarseCellCertDP) : Bool :=
  Nat.ble c.b 57600 &&
  Nat.ble 300 (c.zBin * c.step) &&
  Nat.ble (3 * c.b) (5 * coarseSharedMaxBin c.step * c.step) &&
  Nat.ble (3 * c.b) (5 * coarseSharedMaxBin c.dpStep * c.dpStep)

private theorem checkCoarseCellExtra_spec {c : CoarseCellCertDP}
    (hex : checkCoarseCellExtra c = true) :
    c.b ≤ 57600 ∧
    300 ≤ c.zBin * c.step ∧
    (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
      3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  unfold checkCoarseCellExtra at hex
  simp only [Bool.and_eq_true, Nat.ble_eq] at hex
  refine ⟨hex.1.1.1, hex.1.1.2, fun gr hgr hstep => ?_⟩
  have hmb := coarseSharedGrids_maxBin_eq gr hgr
  rw [← hmb]
  rcases hstep with hs | hs <;> rw [hs]
  · exact hex.1.2
  · exact hex.2

private theorem cc0_extra : coarseChunk_00.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc1_extra : coarseChunk_01.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc2_extra : coarseChunk_02.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc3_extra : coarseChunk_03.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc4_extra : coarseChunk_04.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc5_extra : coarseChunk_05.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc6_extra : coarseChunk_06.cells.all checkCoarseCellExtra = true := by decide +kernel
private theorem cc7_extra : coarseChunk_07.cells.all checkCoarseCellExtra = true := by decide +kernel

private theorem coarse3684To57600Chunks_extra :
    ∀ ch ∈ coarse3684To57600Chunks, ∀ c ∈ ch.cells,
      c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
        3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  intro ch hch c hc
  have hch_all : ch.cells.all checkCoarseCellExtra = true := by
    simp only [coarse3684To57600Chunks, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cc0_extra
    · exact cc1_extra
    · exact cc2_extra
    · exact cc3_extra
    · exact cc4_extra
    · exact cc5_extra
    · exact cc6_extra
    · exact cc7_extra
  exact checkCoarseCellExtra_spec (List.all_eq_true.mp hch_all c hc)

theorem coarse_cell_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP}
    (hRight : c.b ≤ 57600)
    (hZ300 : 300 ≤ c.zBin * c.step)
    (hGridMax : ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hok : checkCoarseCellDP gs trajs envTab c = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  obtain ⟨ha3684, _, _, _, hzy3, _, _, hnet_gt, g, gDp, traj, ordLo, swHi, hg, hgDp, htr, hcap, hord, hsw, hnet_eq⟩ :=
    checkCoarseCellDP_unpack hok
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by
      have : 0 < c.a := lt_of_lt_of_le (by decide : 0 < 3684) ha3684
      exact_mod_cast this
    linarith
  rcases hLin hGRH hGrids hTrajs hEnvSz hEnvs c g gDp traj ordLo swHi N
      hok hRight hZ300 hGridMax hg hgDp htr hcap hzy3 hEven hlo hhi hord hsw with
    ⟨volNorm, hvol, hscore⟩
  have hS := SCALE_real_pos
  have hmargin_pos : 0 < ((ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ)) := by
    rw [← sub_div]
    have hsub_cast : (ordLo : ℝ) - (swHi : ℝ) = (c.netMarginLo : ℝ) := by
      rw [hnet_eq]; push_cast; rfl
    rw [hsub_cast]
    have hpos : (0 : ℝ) < (c.netMarginLo : ℝ) := by exact_mod_cast hnet_gt
    exact div_pos hpos hS
  exact exists_chen_rep_of_linearGoodChenScore_pos hN_pos hvol (lt_of_lt_of_le hmargin_pos hscore)

private theorem coarse_loop_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {right : Nat} (prev : CoarseCellCertDP) (rest : List CoarseCellCertDP)
    (hextra : ∀ c ∈ prev :: rest, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseListDP.loop gs trajs envTab right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hcell, hbr⟩
    subst hbr
    obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
    exact coarse_cell_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hcell, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.b : ℝ)
    · obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
      exact coarse_cell_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.a : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun c hc => hextra c (List.mem_cons_of_mem prev hc)) htail hnxt_lo

theorem coarse_cover_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {ch : CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : CoarseLinearAnalyticPremise gs trajs ch.envTab ch.envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hchunk : checkCoarseChunkDP gs trajs ch = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (ch.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (ch.right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  unfold checkCoarseChunkDP at hchunk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchunk
  rcases hchunk with ⟨⟨hEnvSz, hEnvs⟩, hvalid⟩
  cases hcells : ch.cells with
  | nil => simp [hcells, checkCoarseListDP] at hvalid
  | cons c₀ rest =>
    rw [hcells] at hvalid hextra
    simp only [checkCoarseListDP, Bool.and_eq_true, beq_iff_eq] at hvalid
    rcases hvalid with ⟨hal, hloop⟩
    rw [← hal] at hlo
    exact coarse_loop_sound hGRH hLin hGrids hTrajs hEnvSz hEnvs c₀ rest hextra hloop hEven hlo hhi

private theorem coarse_chunk_loop_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    {right : Nat} (prev : CoarseChunkBundleDP) (rest : List CoarseChunkBundleDP)
    (hextra : ∀ ch ∈ prev :: rest, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseChunkCoverDP.loop gs trajs right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hb, hbr⟩
    subst hbr
    exact coarse_cover_sound hGRH (hLin prev.envTab prev.envs) hGrids hTrajs
      (hextra prev (List.mem_cons_self ..)) hb hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hb, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.right : ℝ)
    · exact coarse_cover_sound hGRH (hLin prev.envTab prev.envs) hGrids hTrajs
        (hextra prev (List.mem_cons_self ..)) hb hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.left : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun ch hch => hextra ch (List.mem_cons_of_mem prev hch)) htail hnxt_lo

theorem coarse_chunk_cover_sound {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {left right : Nat} {chunks : List CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise gs trajs envTab envs)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ ch ∈ chunks, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hcover : checkCoarseChunkCoverDP gs trajs left right chunks = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  cases chunks with
  | nil => simp [checkCoarseChunkCoverDP] at hcover
  | cons ch₀ rest =>
    simp only [checkCoarseChunkCoverDP, Bool.and_eq_true, beq_iff_eq] at hcover
    rcases hcover with ⟨hal, hloop⟩
    subst hal
    exact coarse_chunk_loop_sound hGRH hLin hGrids hTrajs ch₀ rest hextra hloop hEven hlo hhi

/-- **Main `[3684, 57600]` Coarse Bridge Theorem (`coarse_3684_to_57600_chen_representation`)**:
    Closes every even integer `N` with `10 ^ 1600 ≤ N ≤ 10 ^ 25000` (via `3684 ≤ Real.log N ≤ 57600`)
    using the 100% first-principles kernel-verified 4-DP + 8-shard cover! -/
theorem coarse_3684_to_57600_chen_representation
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise coarseSharedGrids coarseDpTrajs envTab envs)
    {N : ℕ} (hEven : Even N)
    (hlo : (3684 : ℝ) ≤ Real.log (N : ℝ)) (hhi : N ≤ 10 ^ 25000) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  coarse_chunk_cover_sound hGRH hLin coarse_shared_grids_valid coarseDpTrajs_valid
    coarse3684To57600Chunks_extra coarse_3684_to_57600_cover_valid hEven hlo
    (log_le_57600_of_le_1e25000 hhi)

theorem coarse_1e1600_to_1e25000_of_analytic
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hLin : ∀ envTab envs, CoarseLinearAnalyticPremise coarseSharedGrids coarseDpTrajs envTab envs)
    {N : ℕ} (hlo : 10 ^ 1600 ≤ N) (hhi : N ≤ 10 ^ 25000) (hEven : Even N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  coarse_3684_to_57600_chen_representation hGRH hLin hEven (log_ge_3684_of_ge_1e1600 hlo) hhi

/-- **Master Pure-GRH Coarse Bridge Theorem (`[10^1600, 10^25000]`)**:
    Under pure GRH (`CitedPremises.UpstreamGRHPremise`) alone, every even integer `N` with
    `10 ^ 1600 ≤ N ≤ 10 ^ 25000` admits a `1 + 2` representation `N = p + m` with `p` prime,
    `0 < m`, and `Ω m ≤ 2`. -/
theorem coarse_1e1600_to_1e25000_pure_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 10 ^ 1600 ≤ N → N ≤ 10 ^ 25000 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  fun _ hlo hhi hEven =>
    coarse_1e1600_to_1e25000_of_analytic hGRH
      (fun envTab envs => coarseLinearAnalyticPremise_of_grh coarseSharedGrids coarseDpTrajs envTab envs)
      hlo hhi hEven

end BuchstabSwitchingK2.FiniteSlabs
