import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError
import Conjectures.Cuts.Taske724d7d203de1af512de02c5

/- The central progression estimates follow RoughFifthMass. The prime interval boxes
   and their convolution estimate use the Chen switching construction in Taske724d7d203de1af512de02c5. -/
namespace Conjectures.Cuts.FourFactorEstimate

open Filter Finset GoldbachRoughFifth OAI.LargePrimeGaps
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

private noncomputable def level (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (99 / 200 : ℝ)⌋₊

private theorem tendsto_level : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/200)).comp tendsto_natCast_atTop_atTop)

private theorem eventually_power_lt_level :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (49/100 : ℝ) < (level N : ℝ) := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop (3:ℝ), eventually_ge_atTop (1:ℕ)] with N h hn
  change 3 ≤ (N : ℝ)^(1/200:ℝ) at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hNpos : (0:ℝ) < N := by linarith
  have hbig := Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 49/100)
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^(49/100:ℝ))
  have hf := Nat.lt_floor_add_one ((N:ℝ)^(99/200:ℝ))
  change (N:ℝ)^(99/200:ℝ) < (level N:ℝ)+1 at hf
  rw [show (99/200:ℝ) = 49/100 + 1/200 by norm_num, Real.rpow_add hNpos] at hf
  linarith

private theorem eventually_fifth_factor_cutoffs :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q^5 ≤ N →
      q < ⌈(level N : ℝ)^(1/(49/20:ℝ))⌉₊ ∧ q < level N := by
  filter_upwards [eventually_power_lt_level, eventually_ge_atTop (1:ℕ)] with N hlevel hn
  intro q hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hqpow : (q:ℝ)^(5:ℝ) ≤ (N:ℝ) := by
    norm_cast
  have hroot : (q:ℝ) ≤ (N:ℝ)^(1/5:ℝ) := by
    calc
      _ = ((q:ℝ)^(5:ℝ))^(1/5:ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hqpow (by norm_num)
  constructor
  · apply Nat.lt_ceil.mpr
    refine hroot.trans_lt ?_
    calc
      (N:ℝ)^(1/5:ℝ) = ((N:ℝ)^(49/100:ℝ))^(1/(49/20:ℝ)) := by
        rw [← Real.rpow_mul hN0]
        norm_num
      _ < _ := Real.rpow_lt_rpow (by positivity) hlevel (by norm_num)
  · have hqlevel := hroot.trans_lt
      ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/5:ℝ) ≤ 49/100)).trans_lt hlevel)
    exact_mod_cast hqlevel

private theorem powerCost (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(99/200 : ℝ) →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (show 0 < (1/200 : ℝ) by norm_num)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (1/200 : ℝ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have h20 : (99/200 : ℝ) + 1/2 + 1/200 = 1 := by norm_num
  calc
    _ ≤ ((N : ℝ)^(99/200 : ℝ)) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^(99/200 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^(99/200 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(1/200 : ℝ)) := by
      gcongr
    _ = ε * (((N : ℝ)^(99/200 : ℝ) * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(1/200 : ℝ)) := by ring
    _ = ε * N := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, h20, Real.rpow_one]

private theorem roughBV_cutoff_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, N ≤ 4*x →
      (N : ℝ)^(99/200 : ℝ) ≤ (x : ℝ)^(199/400 : ℝ) := by
  have h := ((tendsto_rpow_atTop (show 0 < (1/400 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((4 : ℝ)^(99/200 : ℝ))
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  intro N hN
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  change (4 : ℝ)^((99:ℝ)/200) ≤ (x : ℝ)^(1/400 : ℝ) at hx
  calc
    (N : ℝ)^(99/200 : ℝ) ≤ (4*(x : ℝ))^(99/200 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
    _ = (4 : ℝ)^(99/200 : ℝ) * (x : ℝ)^(99/200 : ℝ) := Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ (x : ℝ)^(1/400 : ℝ) * (x : ℝ)^(99/200 : ℝ) := by gcongr
    _ = (x : ℝ)^(199/400 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num

private theorem roughBV_log_compare {x N : ℕ} (hx : 4 ≤ x) (hN : N ≤ 4*x) (hNgt : 1 < N)
    (A : ℝ) (hA : 0 < A) :
    (Real.log (x : ℝ))^(-A) ≤ 2^A * (Real.log N)^(-A) := by
  have hx4 : 4 ≤ (x : ℝ) := by exact_mod_cast hx
  have hNx : (N : ℝ) ≤ 4*(x : ℝ) := by exact_mod_cast hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hxpos : (1 : ℝ) < x := by linarith
  have hlogx := Real.log_pos hxpos
  have hlogN := Real.log_pos hNpos
  have hlogs : Real.log (N : ℝ) ≤ 2*Real.log x := by
    have : (N : ℝ) ≤ (x : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) (by linarith : (0:ℝ) ≤ x)]
    exact (Real.log_le_log (by positivity) this).trans_eq (by rw [Real.log_pow]; norm_num)
  rw [Real.rpow_neg hlogx.le, Real.rpow_neg hlogN.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hlogx A)]
  exact (Real.rpow_le_rpow hlogN.le hlogs hA.le).trans_eq (Real.mul_rpow (by norm_num) hlogx.le)

private theorem roughBV_prefix_bound {x N D P : ℕ} (hcop : N.Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^(199/400 : ℝ)) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - ((x : ℝ)/d.totient)|) ≤
    ∑ d ∈ Icc 1 ⌊(x : ℝ)^(199/400 : ℝ)⌋₊, (endpointError x d : ℝ) := by
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  calc
    _ ≤ ∑ d ∈ G, (endpointError x d : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi, hdP⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hi).1
      have hmod : (Nat.mod N d).Coprime d := by
        have hc := hcop.coprime_dvd_right hdP
        unfold Nat.Coprime at *
        exact (Nat.gcd_rec d N).symm.trans ((Nat.gcd_comm d N).trans hc)
      exact endpointClassError_le x (Nat.mod_lt N hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

private theorem distribution (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ)^(99/200 : ℝ) → N.Coprime P →
      let u := (2*N-1)/3
      let l := N/3
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight l u d N - ((u : ℝ) - l)/d.totient|) ≤
          C*N/(Real.log N)^A := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (199/400) A (by norm_num) hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and roughBV_cutoff_eventually)
  refine ⟨2*M*2^A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3*T + 20), powerCost A 1 zero_lt_one]
    with N hNL hcost
  intro D P hD hcop
  dsimp only
  let l := N/3
  let u := (2*N-1)/3
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  let b := fun (x d : ℕ) => |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - (x:ℝ)/d.totient|
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have huN : u ≤ N := by dsimp [u]; omega
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlNp := Real.log_pos hNpos
  have hend (x : ℕ) (hTx : T ≤ x) (h4x : 4 ≤ x) (hNx : N ≤ 4*x) (hxN : x ≤ N) :
      (∑ d ∈ G, b x d) ≤ M*(N:ℝ)*(2^A * (Real.log N)^(-A)) := by
    obtain ⟨hb, hc⟩ := hT x hTx
    apply (roughBV_prefix_bound hcop (hD.trans (hc N hNx))).trans
    apply hb.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hM.le)
      (roughBV_log_compare h4x hNx (by omega) A hA) (Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) _) (by positivity)
  have hl := hend l (by dsimp [l]; omega) (by dsimp [l]; omega)
    (by dsimp [l]; omega) (hlu.trans huN)
  have hu := hend u (by dsimp [u]; omega) (by dsimp [u]; omega)
    (by dsimp [u]; omega) huN
  have hpp : ((G.card : ℝ) * (Chebyshev.psi N - Chebyshev.theta N)) ≤
      (1:ℝ)*N/(Real.log N)^A := by
    apply le_trans _ (hcost D hD)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Icc 1 D).card = D) : G.card ≤ D)
  have hs := sum_le_sum (s := G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d N
    (fun x => (x : ℝ)/d.totient))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sub_div] at hs
  change (∑ d ∈ G, |bvAPMass bvPrimeWeight l u d N - ((u:ℝ)-l)/d.totient|) ≤ _
  refine hs.trans ((add_le_add (add_le_add hu hl) hpp).trans_eq ?_)
  rw [Real.rpow_neg hlNp.le]
  ring

private lemma lowerDensity (s k K : ℝ) (hs : 2 ≤ s)
    (hk : k < suzukiContinuousLowerFactor s) (hK : 2 ≤ K) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      k * suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by linarith : 0 < s)
    (suzukiContinuousLowerFactor s - k) (by linarith))
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ s hs (hσ (D : ℝ) hDσ) hz
  have hprod := (suzukiVProduct_pos S (z : ℝ)).le
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤ _ at hmain
  change k * suzukiVProduct S (z : ℝ) ≤ _
  rw [mul_comm k]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hprod) hmain
  dsimp only [depth, z] at herror
  linarith only [herror]

private lemma centralBound (k : ℝ) (hk : k < suzukiContinuousLowerFactor (49/20)) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      k * (centralSieve N he).totalMass * sieveDensity N - E * N / (Real.log N)^2 ≤
        ((hits N).card : ℝ) * Real.log N := by
  obtain ⟨K, hK, hlocal⟩ := short_interval_product_input
  obtain ⟨D₀, hmain⟩ := lowerDensity (49/20) k K (by norm_num) hk hK
  obtain ⟨E, hE, hdist⟩ := distribution 2 (by norm_num)
  refine ⟨E, hE, ?_⟩
  filter_upwards [eventually_ge_atTop (32 : ℕ), tendsto_level.eventually (eventually_ge_atTop D₀),
    eventually_fifth_factor_cutoffs, hdist] with N hN hD hcuts hb
  intro he
  let D := level N
  let z := ⌈(D:ℝ) ^ (1/(49/20:ℝ))⌉₊
  have hcut (p) (hp : p ∈ (GoldbachRoughFifth.primorial N).primeFactors) : p < z ∧ p < D := by
    rw [primorial_factors] at hp
    exact hcuts p (mem_filter.mp hp).2.2.1
  have hz : 2 ≤ z := (hcuts 2 (by norm_num; omega)).1.le
  obtain ⟨hprod, htab⟩ := local_sieve_table N he D z (fun p hp => (hcut p hp).1)
  have hmain' := hmain D hD (centralSieve N he) (hlocal N he) hz
  have h6 : 6 ≤ N := by omega
  have hlow := finite_lower_for_central N h6 he D (fun p hp => (hcut p hp).2)
    (k := k) (by rw [htab, ← hprod]; exact hmain')
  have hsum := hb D (GoldbachRoughFifth.primorial N) (Nat.floor_le (by positivity)) (primorial_coprime N).symm
  dsimp only at hsum
  rw [Real.rpow_two] at hsum
  simp_rw [centralSieve_rem_bv h6 he] at hlow
  refine (sub_le_sub_left hsum _).trans (hlow.trans ?_)
  rw [centralSieve_siftedSum N h6 he]
  calc
    _ ≤ ∑ _p ∈ hits N, Real.log (N : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp

private lemma densityFactor :
    suzukiContinuousLowerFactor (49/20) =
      suzukiLowerSieveAmplitude * Real.log (29/20) / (49/20) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  norm_num

private noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) / 3 / Real.log N * sieveDensity N

private lemma centralLower {k : ℝ} (hk : 0 < k)
    (hfactor : k < suzukiLowerSieveAmplitude * Real.log (29/20) / (49/20)) :
    ∀ᶠ N : ℕ in atTop, Even N → k * scale N ≤ ((hits N).card : ℝ) := by
  rw [← densityFactor] at hfactor
  obtain ⟨t, hkt, htf⟩ := exists_between hfactor
  have ht := hk.trans hkt
  have hgap := sub_pos.mpr hkt
  obtain ⟨E, hE, hmain⟩ := centralBound t htf
  obtain ⟨b, hb, hden⟩ := sieveDensity_invlog_lower
  have hloglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hmain, eventually_ge_atTop (6 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6 * t / (t-k)),
    hloglim.eventually_ge_atTop (6 * E / ((t-k)*b))] with N hmainN hN hsize hlog he
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hl := Real.log_pos (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
  have hW := hden N hN he
  have hW0 := (div_pos hb hl).le.trans hW
  have hlen : (N : ℝ)/3 - 1 ≤ (centralSieve N he).totalMass := by
    change _ ≤ (((2*N-1)/3 : ℕ) : ℝ) - ((N/3 : ℕ) : ℝ)
    have : N + 3*(N/3) ≤ 3*((2*N-1)/3) + 3 := by omega
    have hh : (N:ℝ) + 3*((N/3:ℕ):ℝ) ≤ 3*(((2*N-1)/3:ℕ):ℝ)+3 := by exact_mod_cast this
    linarith
  have hfirst := (div_le_iff₀ hgap).mp hsize
  have hsecond := (div_le_iff₀ (mul_pos hgap hb)).mp hlog
  change 6 * E ≤ Real.log (N:ℝ) * ((t-k)*b) at hsecond
  have hElog : E / (Real.log N)^2 ≤ (t-k)/6 * (b / Real.log N) := by
    apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
    calc
      E ≤ (t-k)*b*Real.log N/6 := by linarith only [hsecond]
      _ = _ := by field_simp
  have herr : E * N / (Real.log N)^2 ≤ (t-k)/6 * (sieveDensity N) * N := by
    calc
      _ = E / (Real.log N)^2 * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hElog.trans (mul_le_mul_of_nonneg_left hW (by positivity))) hN0
  have hmargin : k*((N:ℝ)/3) + (t-k)/6*N ≤ t*(centralSieve N he).totalMass := by
    linarith only [mul_le_mul_of_nonneg_left hlen ht.le, hfirst]
  have hprod := mul_le_mul_of_nonneg_right hmargin hW0
  have hfinal := hmainN he
  have hfinal' : k * ((N:ℝ)/3) * sieveDensity N ≤ ((hits N).card : ℝ) * Real.log N := by
    linarith only [hprod, herr, hfinal]
  calc
    k * scale N = (k * ((N:ℝ)/3) * sieveDensity N) / Real.log N := by unfold scale; ring
    _ ≤ _ := (div_le_iff₀ hl).mpr hfinal'

private lemma squareErrorSmall (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (((hits N).filter (fun p => ¬ Squarefree (N-p))).card : ℝ) ≤ δ * scale N := by
  obtain ⟨b,hb,hden⟩ := sieveDensity_invlog_lower
  have hcoef : 0 < δ*b/6 := by positivity
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (s := (1:ℝ)/5) (by norm_num)).bound hcoef)
  have hroot := ((tendsto_rpow_atTop (show 0 < (1:ℝ)/5 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hg,hroot,eventually_ge_atTop (6:ℕ)] with N hg h2 hN he
  let x := (N:ℝ)^((1:ℝ)/5)
  let z := ⌊x⌋₊
  change 2 ≤ x at h2
  change ‖Real.log (N:ℝ) ^ (2:ℝ)‖ ≤ δ*b/6 * ‖x‖ at hg
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by linarith)] at hg
  have hz : 1 ≤ z := Nat.le_floor (by norm_num; linarith)
  have hzlo : x < (z:ℝ) + 1 := Nat.lt_floor_add_one _
  have hzpow : z^5 ≤ N := by
    have hxpos : 0 ≤ x := by linarith
    have H := pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.floor_le hxpos) 5
    change (z:ℝ)^5 ≤ ((N:ℝ)^((1:ℝ)/5))^5 at H
    have hx5 : ((N:ℝ)^((1:ℝ)/5))^5 = (N:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hx5] at H
    exact_mod_cast H
  have hlogz : 3*(Real.log N)^2 ≤ δ*b*(z:ℝ) := by
    have hfloor : x ≤ 2*(z:ℝ) := by linarith
    linarith only [hg, mul_le_mul_of_nonneg_left hfloor (mul_pos hδ hb).le]
  let B := ((hits N).filter (fun p => ¬ Squarefree (N-p))).card
  have hbad : z*B ≤ N := Conjectures.Goldbach.RoughFifthSquareError N z hz hzpow
  have hbadR : (z:ℝ)*(B:ℝ) ≤ (N:ℝ) := by exact_mod_cast hbad
  have hnum : (B:ℝ) * (3*(Real.log N)^2) ≤ δ*b*N := by
    linarith only [mul_le_mul_of_nonneg_right hlogz (Nat.cast_nonneg B),
      mul_le_mul_of_nonneg_left hbadR (mul_pos hδ hb).le]
  have hlog := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  calc
    (B:ℝ) ≤ δ*b*N/(3*(Real.log N)^2) := (le_div_iff₀ (by positivity)).mpr hnum
    _ = δ * (((N:ℝ)/3/Real.log N) * (b/Real.log N)) := by ring
    _ ≤ δ * scale N := by unfold scale; gcongr; exact hden N hN he

private lemma fourPrimes {m N : ℕ} (hfree : Squarefree m)
    (hfour : ArithmeticFunction.cardFactors m = 4) (hrough : N < m.minFac ^ 5) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      a < b ∧ b < c ∧ c < d ∧ N < a^5 ∧ (a*b)*(c*d) = m := by
  obtain ⟨a,b,c,d,hl⟩ := List.length_eq_four.mp hfour
  have hmem {q : ℕ} (hq : q ∈ [a,b,c,d]) := Nat.prime_of_mem_primeFactorsList (hl ▸ hq : q ∈ m.primeFactorsList)
  have ha := hmem (q := a) (by simp)
  have hb := hmem (q := b) (by simp)
  have hc := hmem (q := c) (by simp)
  have hd := hmem (q := d) (by simp)
  have habcd := (Nat.primeFactorsList_sorted m).pairwise
  have hdist := hfree.nodup_primeFactorsList
  rw [hl] at habcd hdist
  simp at habcd hdist
  have hm := Nat.prod_primeFactorsList hfree.ne_zero
  rw [hl] at hm
  simp only [List.prod_cons, List.prod_nil, mul_one] at hm
  have ha' : a ∣ m := Nat.dvd_of_mem_primeFactorsList (by rw [hl]; simp)
  exact ⟨a,b,c,d,ha,hb,hc,hd, by omega, by omega, by omega,
    hrough.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd ha.two_le ha') 5),
    by simpa only [mul_assoc] using hm⟩

open LinearSieve

private noncomputable def reflectedSieve (N X : ℕ) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) : BoundingSieve :=
  { centralSieve N he with
    support := (Icc 1 X).image (fun n => N-n)
    weights := fun p => w (N-p)
    weights_nonneg := fun p => hw (N-p)
    totalMass := ∑ n ∈ Icc 1 X, w n }

private lemma reflectionInj {N X : ℕ} (hX : X ≤ N) :
    Set.InjOn (fun n : ℕ => N-n) (Icc 1 X : Finset ℕ) := by
  intro a ha b hb h
  have ha' := (mem_Icc.mp ha).2
  have hb' := (mem_Icc.mp hb).2
  change N-a = N-b at h
  omega

private lemma reflectedRem {N X : ℕ} (he : Even N) (hX : X ≤ N) (d : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (reflectedSieve N X he w hw).rem d =
      (∑ n ∈ (Icc 1 X).filter (fun n => Nat.ModEq d n N), w n) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ Icc 1 X, w n := by
  change (∑ p ∈ (Icc 1 X).image (fun n => N-n), if d ∣ p then w (N-p) else 0) -
    (d.totient : ℝ)⁻¹ * _ = _
  rw [sum_image (reflectionInj hX), sum_filter, one_div]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hnN := (mem_Icc.mp hn).2.trans hX
  simp only [Nat.sub_sub_self hnN, Nat.modEq_iff_dvd' hnN]

private lemma reflectedUpper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (he : Even N) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n),
      let S := reflectedSieve N X he w hw
      S.siftedSum ≤ (∑ n ∈ Icc 1 X, w n) *
          ((suzukiLowerSieveAmplitude / (49/20) + ε) * sieveDensity N) +
        ∑ d ∈ (Icc 1 (level N)).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |S.rem d| := by
  obtain ⟨K, hK, hlocal⟩ := short_interval_product_input
  obtain ⟨D₀, hupper⟩ := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hK hε
  filter_upwards [eventually_ge_atTop (32:ℕ), tendsto_level.eventually (eventually_ge_atTop (max D₀ 2)),
    eventually_fifth_factor_cutoffs] with N hN hD0 hcut X he w hw
  let S := reflectedSieve N X he w hw
  let D := level N
  let z := ⌈(D:ℝ)^(1/(49/20:ℝ))⌉₊
  change S.siftedSum ≤ _
  have hcuts (p : ℕ) (hp : p ∈ (GoldbachRoughFifth.primorial N).primeFactors) : p < z ∧ p < D := by
    rw [primorial_factors] at hp
    exact hcut p (mem_filter.mp hp).2.2.1
  have hz : 2 ≤ z := (hcut 2 (by norm_num; omega)).1.le
  have hD1 : 1 < D := (le_max_right D₀ 2).trans hD0
  have hh := hupper D ((le_max_left _ _).trans hD0) S (hlocal N he) (49/20) (by norm_num)
    (by norm_num) hz (fun p hp => (hcuts p hp).1)
  have hprod : suzukiVProduct S (z:ℝ) = sieveDensity N :=
    (local_sieve_table N he D z (fun p hp => (hcuts p hp).1)).1
  rw [hprod, ← Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at hh
  have hcert := upperRosserWeight_certificate (primorial_squarefree N) (primorial_squarefree N).ne_zero
    hD1 (fun p hp => (hcuts p hp).2)
  apply (siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := S) D hcert).trans
  have hm : 0 ≤ S.totalMass := sum_nonneg (s := Icc 1 X) (fun n _ => hw n)
  refine add_le_add (mul_le_mul_of_nonneg_left hh hm) ?_
  calc
    upperErrSum S D _ ≤ ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| :=
      sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun d hd => by
      obtain ⟨hdiv, hlt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hlt.le⟩, Nat.dvd_of_mem_divisors hdiv⟩)
      (fun d _ _ => abs_nonneg _)

private lemma atMostConvolutionLevel :
    ∀ᶠ N : ℕ in atTop, level N ≤ Taske724d7d203de1af512de02c5_level N := by
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 100 (by norm_num : (0:ℝ) < 1/200))
  filter_upwards [he, eventually_ge_atTop (2:ℕ)] with N hlog hN
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  apply Nat.floor_mono
  change (N:ℝ)^(99/200:ℝ) ≤ _
  have hh := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hNp.le (99/200))
  have heq : (N:ℝ)^(99/200:ℝ) * (N:ℝ)^(1/200:ℝ) = (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_add hNp]; norm_num
  rw [heq] at hh
  change _ ≤ (N:ℝ)^(1/2:ℝ) / (Real.log (N:ℝ)) ^ (100:ℕ)
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  simpa only [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hh

private noncomputable abbrev boxSeq (α : ℕ → ℝ) (M L U : ℕ) :=
  Taske724d7d203de1af512de02c5_convSeq α (Taske724d7d203de1af512de02c5_primeInd L U) M U

private lemma boxRemBound {N M L U d : ℕ} (he : Even N) (hd : 0 < d)
    (hdP : d ∣ GoldbachRoughFifth.primorial N) (hMU : M*U ≤ N)
    (α : ℕ → ℝ) (hw : ∀ n, 0 ≤ boxSeq α M L U n)
    (hunit : ∀ n ∈ Icc 1 (M*U), boxSeq α M L U n ≠ 0 → n.Coprime (GoldbachRoughFifth.primorial N)) :
    |(reflectedSieve N (M*U) he (boxSeq α M L U) hw).rem d| ≤
      (1/(d.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
        ‖∑ n ∈ Icc 1 (M*U), (boxSeq α M L U n : ℂ) * χ (n : ZMod d)‖ := by
  have hc := (primorial_coprime N).symm.coprime_dvd_right hdP
  have hc' : (Nat.mod N d).Coprime d := (Nat.gcd_rec d N).symm.trans ((Nat.gcd_comm d N).trans hc)
  have hclass := Taske724d7d203de1af512de02c5_conv_class_le α (Taske724d7d203de1af512de02c5_primeInd L U) M U d
    (Nat.mod N d) hd (Nat.mod_lt N hd) hc'
  rw [reflectedRem he hMU]
  apply le_trans (le_of_eq ?_) hclass
  congr 1
  unfold Taske724d7d203de1af512de02c5_convDelta
  refine congrArg₂ (· - ·) ?_ ?_
  · apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro n _
    change Nat.mod n d = Nat.mod N d ↔ Nat.mod n d = Nat.mod (Nat.mod N d) d
    exact Eq.to_iff (congrArg (fun r : ℕ => Nat.mod n d = r) (Nat.mod_eq_of_lt (Nat.mod_lt N hd)).symm)
  · congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : boxSeq α M L U n = 0
    · change _ = if n.Coprime d then boxSeq α M L U n else 0
      rw [h]; simp
    · rw [ite_eq_left ((hunit n hn h).coprime_dvd_right hdP)]

private lemma boxDistribution (A : ℝ) (hA : 0 < A) (hA' : A ≤ 100) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (M L U : ℕ) (α : ℕ → ℝ)
      (he : Even N) (hw : ∀ n, 0 ≤ boxSeq α M L U n),
      (∀ m, M < m → α m = 0) → (∀ m, |α m| ≤ 1) → M*U ≤ N →
      Real.log (N:ℝ)^40 ≤ (M:ℝ) → Real.log (N:ℝ)^40 ≤ (U:ℝ) →
      (N:ℝ)^(1/8:ℝ)/2 ≤ L → (U:ℝ) ≤ L * (1 + Real.log (N:ℝ)^(-(20:ℝ))) →
      (U:ℝ) ≤ (N:ℝ)^(1/3:ℝ) * (1 + Real.log (N:ℝ)^(-(20:ℝ))) →
      (∀ n ∈ Icc 1 (M*U), boxSeq α M L U n ≠ 0 → n.Coprime (GoldbachRoughFifth.primorial N)) →
      (∑ d ∈ (Icc 1 (level N)).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
        |(reflectedSieve N (M*U) he (boxSeq α M L U) hw).rem d|) ≤ K*N*(Real.log N)^(-A) := by
  obtain ⟨K,hK,hbv⟩ := Taske724d7d203de1af512de02c5_conv_bv A hA hA'
  refine ⟨K,hK,?_⟩
  filter_upwards [hbv, atMostConvolutionLevel] with N hN hlevel M L U α he hw h0 h1 hMU hM hU hL hlen hmax hunit
  have hf := hN M L U α h0 h1 (by exact_mod_cast hMU) hM hU hL hlen hmax
  refine (sum_le_sum (fun d hd => boxRemBound he (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2
    hMU α hw hunit)).trans (le_trans ?_ hf)
  apply sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Icc_subset_Icc_right hlevel))
  intro d _ _
  positivity

open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

private noncomputable def boxLower (N j : ℕ) :=
  max (TSw_L N j) (⌊(N:ℝ)^(1/5:ℝ)⌋₊+1)

private noncomputable def tripleWeight (N j m : ℕ) : ℝ := by
  classical
  exact if m ≤ TSw_M N j ∧ N < 3 * TSw_U N j * m ∧ 3 * TSw_L N j * m < 2*N ∧
    m.Coprime (GoldbachRoughFifth.primorial N) ∧
    ∃ b c d : ℕ, b.Prime ∧ c.Prime ∧ d.Prime ∧ boxLower N j ≤ b ∧
      b < c ∧ c < d ∧ b*c*d = m then 1 else 0

private noncomputable abbrev boxWeight (N j : ℕ) :=
  boxSeq (tripleWeight N j) (TSw_M N j) (boxLower N j) (TSw_U N j)

private lemma roughPrimeUnit {N p : ℕ} (hp : p.Prime) (h : N < p^5) :
    p.Coprime (GoldbachRoughFifth.primorial N) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(primorial_squarefree N).ne_zero⟩
  rw [primorial_factors] at hm
  exact (not_le_of_gt h) (mem_filter.mp hm).2.2.1

private lemma fifthRootIdentity (N : ℕ) : ((N:ℝ)^(1/5:ℝ))^5 = (N:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private lemma aboveFifth {N p : ℕ} :
    ⌊(N:ℝ)^(1/5:ℝ)⌋₊ + 1 ≤ p ↔ N < p^5 := by
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity)]
  have h := fifthRootIdentity N
  constructor
  · intro hh
    have hpow := pow_lt_pow_left₀ hh (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by decide : 5 ≠ 0)
    rw [h] at hpow
    exact_mod_cast hpow
  · intro hh
    by_contra! hf
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hf 5
    rw [h] at hpow
    exact (not_le_of_gt hh) (by exact_mod_cast hpow)

private lemma boxWeight_nonneg (N j n : ℕ) : 0 ≤ boxWeight N j n := by
  unfold boxWeight boxSeq Taske724d7d203de1af512de02c5_convSeq
  refine sum_nonneg fun m _ => sum_nonneg fun k _ => ?_
  unfold tripleWeight Taske724d7d203de1af512de02c5_primeInd
  split_ifs <;> norm_num

private lemma boxWeight_unit {N j n : ℕ} (h : boxWeight N j n ≠ 0) :
    n.Coprime (GoldbachRoughFifth.primorial N) := by
  classical
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hm
  change (if m*k = n then tripleWeight N j m *
    Taske724d7d203de1af512de02c5_primeInd (boxLower N j) (TSw_U N j) k else 0) ≠ 0 at hk
  split_ifs at hk with heq
  · obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hk
    unfold tripleWeight at ha
    split_ifs at ha with hm
    · unfold Taske724d7d203de1af512de02c5_primeInd at hb
      split_ifs at hb with hprime
      · rw [← heq]
        exact hm.2.2.2.1.mul_left (roughPrimeUnit hprime.2.2 (aboveFifth.mp
          ((le_max_right _ _).trans hprime.1)))
      · contradiction
    · contradiction
  · contradiction

private lemma meshLogs (e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N:ℝ))^40 ≤ (N:ℝ)^e / 2 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 40 he).bound (by norm_num : (0:ℝ)<1/2))
  filter_upwards [h,eventually_ge_atTop 2] with N hN h2
  change ‖Real.log (N:ℝ)^(40:ℝ)‖ ≤ 1/2 * ‖(N:ℝ)^e‖ at hN
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  norm_cast at hN
  linarith
private lemma meshEndLower (x j : ℕ) (hx1 : (1 : ℝ) ≤ (x : ℝ))
    (hxp2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ))
    (hz1 : 1 ≤ Taske724d7d203de1af512de02c5_z x)
    (hzhalf : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤
      ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) - 1) :
    (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_U x j : ℝ) := by
  have hcast : (TSw_U x j : ℝ) =
      min ((TSw_L x (j + 1) - 1 : ℕ) : ℝ)
        ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) := by
    unfold TSw_U
    rw [Nat.cast_min]
  rw [hcast]
  apply le_min
  · have h3 : ((TSw_L x (j + 1) - 1 : ℕ) : ℝ) = (TSw_L x (j + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans hz1 (TSw_L_ge (x := x) (j := j + 1)))]
      push_cast
      ring
    have hzL : ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) ≤ (TSw_L x (j + 1) : ℝ) := by
      exact_mod_cast TSw_L_ge (x := x) (j := j + 1)
    linarith
  · have hroot : (x : ℝ) ^ (1 / 3 : ℝ) - 1 ≤
        ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) := by
      have h1 : (x : ℝ) ^ (1 / 3 : ℝ) <
          ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 3 : ℝ))
        simpa [Taske724d7d203de1af512de02c5_root] using this
      linarith
    have h13 : (x : ℝ) ^ (1 / 8 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith

private lemma meshQuotientLower (x j : ℕ) (hxpos : (0 : ℝ) < (x : ℝ)) (hx1 : (1 : ℝ) ≤ (x : ℝ))
    (hxp2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ))
    (hUge : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_U x j : ℝ))
    (hUroot : (TSw_U x j : ℝ) ≤ ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ)) :
    (x : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (TSw_M x j : ℝ) := by
  have hUpos : 0 < (TSw_U x j : ℝ) := lt_of_lt_of_le (by positivity) hUge
  have hrootpos : 0 < ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) :=
    lt_of_lt_of_le hUpos hUroot
  have hrootle : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
    unfold Taske724d7d203de1af512de02c5_root
    exact Nat.floor_le (by positivity)
  have h1 : (x : ℝ) / (TSw_U x j : ℝ) - 1 < (TSw_M x j : ℝ) := by
    have h := Nat.lt_floor_add_one ((x : ℝ) / (TSw_U x j : ℝ))
    have hM : (TSw_M x j : ℝ) = ((⌊(x : ℝ) / (TSw_U x j : ℝ)⌋₊ : ℕ) : ℝ) := rfl
    rw [hM]
    linarith
  have h3 : (x : ℝ) / ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤
      (x : ℝ) / (TSw_U x j : ℝ) :=
    div_le_div_of_nonneg_left hxpos.le hUpos hUroot
  have h4 : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (2 / 3 : ℝ) := by
    have hsub : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
    rw [hsub, Real.rpow_sub hxpos, Real.rpow_one]
  have h5 : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) ≤
      (x : ℝ) / ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hxpos.le hrootpos hrootle
  have h23 : (x : ℝ) ^ (1 / 8 : ℝ) ≤ (x : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  linarith

private lemma meshBounds (x j : ℕ) (hx : 2 ≤ x) (hxp2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ))
    (hzhalf : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤
      ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) - 1)
    (hlog40 : (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hlog40' : (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (x : ℝ) ^ (2 / 3 : ℝ) / 2) :
    (TSw_M x j : ℝ) * (TSw_U x j : ℝ) ≤ (x : ℝ) ∧
    (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (TSw_M x j : ℝ) ∧
    (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (TSw_U x j : ℝ) ∧
    (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_L x j : ℝ) ∧
    (TSw_U x j : ℝ) ≤ (TSw_L x j : ℝ) * (1 + TSw_delta x) ∧
    (TSw_U x j : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) * (1 + TSw_delta x) := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hzreal : (x : ℝ) ^ (1 / 8 : ℝ) ≤
      ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) := by
    unfold Taske724d7d203de1af512de02c5_z
    exact Nat.le_ceil _
  have hz1 : 1 ≤ Taske724d7d203de1af512de02c5_z x := by
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h2 : (1 : ℝ) ≤ ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) := h1.trans hzreal
    exact_mod_cast h2
  have hLreal : ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) ≤ (TSw_L x j : ℝ) := by
    exact_mod_cast TSw_L_ge (x := x) (j := j)
  have hδ : 0 ≤ TSw_delta x := by
    unfold TSw_delta
    exact Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hUge : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_U x j : ℝ) :=
    meshEndLower x j hx1 hxp2 hz1 hzhalf
  have hUpos : 0 < (TSw_U x j : ℝ) := lt_of_lt_of_le (by positivity) hUge
  have hUroot : (TSw_U x j : ℝ) ≤
      ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) := by
    exact_mod_cast TSw_U_le_root x j
  have hrootle : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
    unfold Taske724d7d203de1af512de02c5_root
    exact Nat.floor_le (by positivity)
  have hMle : (TSw_M x j : ℝ) ≤ (x : ℝ) / (TSw_U x j : ℝ) := by
    unfold TSw_M
    exact Nat.floor_le (by positivity)
  have hMU : (TSw_M x j : ℝ) * (TSw_U x j : ℝ) ≤ (x : ℝ) := by
    calc (TSw_M x j : ℝ) * (TSw_U x j : ℝ)
        ≤ (x : ℝ) / (TSw_U x j : ℝ) * (TSw_U x j : ℝ) :=
          mul_le_mul_of_nonneg_right hMle hUpos.le
      _ = (x : ℝ) := by field_simp [hUpos.ne']
  have hMge : (x : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (TSw_M x j : ℝ) :=
    meshQuotientLower x j hxpos hx1 hxp2 hUge hUroot
  refine ⟨hMU, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlog40'.trans hMge
  · exact hlog40.trans hUge
  · linarith
  · exact TSw_U_le_L_mul hδ hz1
  · calc (TSw_U x j : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := hUroot.trans hrootle
      _ ≤ (x : ℝ) ^ (1 / 3 : ℝ) * (1 + TSw_delta x) := by
          nlinarith [Real.rpow_nonneg hxpos.le (1 / 3 : ℝ)]

private lemma meshEventually :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      TSw_M N j * TSw_U N j ≤ N ∧
      (Real.log (N:ℝ))^40 ≤ (TSw_M N j : ℝ) ∧
      (Real.log (N:ℝ))^40 ≤ (TSw_U N j : ℝ) ∧
      (N:ℝ)^(1/8:ℝ)/2 ≤ (boxLower N j : ℝ) ∧
      (TSw_U N j : ℝ) ≤ (boxLower N j : ℝ)*(1+TSw_delta N) ∧
      (TSw_U N j : ℝ) ≤ (N:ℝ)^(1/3:ℝ)*(1+TSw_delta N) := by
  have hp := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2:ℕ), hp, meshLogs _ (by norm_num : (0:ℝ)<1/8), meshLogs _ (by norm_num : (0:ℝ)<2/3)] with N hN h2 hl hl' j
  change 2 ≤ (N:ℝ)^(1/8:ℝ) at h2
  have hz := Nat.le_ceil ((N:ℝ)^(1/8:ℝ))
  obtain ⟨hm,ha,hb,hc,hd,he⟩ := meshBounds N j hN h2 (by
    change (N:ℝ)^(1/8:ℝ)/2 ≤ (⌈(N:ℝ)^(1/8:ℝ)⌉₊:ℝ)-1
    linarith) hl hl'
  have hbL : (TSw_L N j:ℝ) ≤ (boxLower N j:ℝ) := by exact_mod_cast le_max_left _ _
  have hδ : 0 ≤ TSw_delta N := Real.rpow_nonneg (Real.log_nonneg
    (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))) _
  exact ⟨by exact_mod_cast hm,ha,hb,hc.trans hbL,hd.trans (mul_le_mul_of_nonneg_right hbL (by linarith)),he⟩

private noncomputable abbrev boxSieve (N j : ℕ) (he : Even N) :=
  reflectedSieve N (TSw_M N j * TSw_U N j) he (boxWeight N j) (boxWeight_nonneg N j)

private noncomputable def boxMass (N j : ℕ) :=
  ∑ n ∈ Icc 1 (TSw_M N j * TSw_U N j), boxWeight N j n

private lemma allBoxesUpper (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      (∑ j ∈ range (TSw_J N), (boxSieve N j he).siftedSum) ≤
        (∑ j ∈ range (TSw_J N), boxMass N j) *
        ((suzukiLowerSieveAmplitude/(49/20) + ε)*sieveDensity N) +
        K*N / (Real.log N)^4 := by
  obtain ⟨K,hK,hbv⟩ := boxDistribution 25 (by norm_num) (by norm_num)
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hbv, meshEventually, reflectedUpper ε hε, TSw_geometry,
    eventually_ge_atTop 2] with N hb hg hu hJ hN he
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have h0 (j m : ℕ) (hm : TSw_M N j < m) : tripleWeight N j m = 0 := by
    unfold tripleWeight
    split_ifs with h
    · omega
    · rfl
  have h1 (j m : ℕ) : |tripleWeight N j m| ≤ 1 := by unfold tripleWeight; split_ifs <;> norm_num
  have hj (j : ℕ) : (boxSieve N j he).siftedSum ≤
      boxMass N j * ((suzukiLowerSieveAmplitude/(49/20)+ε)*sieveDensity N) +
        K*N*(Real.log N)^(-(25:ℝ)) := by
    obtain ⟨hmu,hm,hu',hl',hlen,hmax⟩ := hg j
    have hupper := hu (TSw_M N j * TSw_U N j) he (boxWeight N j) (boxWeight_nonneg N j)
    have herr := hb (TSw_M N j) (boxLower N j) (TSw_U N j) (tripleWeight N j) he
      (boxWeight_nonneg N j) (h0 j) (h1 j) hmu hm hu' hl' hlen hmax
      (fun n _ hn => boxWeight_unit (N := N) (j := j) (n := n) hn)
    exact hupper.trans (add_le_add_right herr _)
  apply (sum_le_sum (s := range (TSw_J N)) (fun j _ => hj j)).trans
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  gcongr 1
  apply (mul_le_mul_of_nonneg_right hJ.1 (show 0 ≤ K*N*(Real.log N)^(-(25:ℝ)) by positivity)).trans
  rw [Real.rpow_neg hl.le, show (25:ℝ) = ((25:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp [hl.ne']
  ring_nf
  norm_num

private noncomputable def switched (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun m => N < 3*m ∧ 3*m < 2*N ∧ (N-m).Prime ∧
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      a < b ∧ b < c ∧ c < d ∧ N < a^5 ∧ (a*b)*(c*d) = m

private lemma boxTerm_nonneg (N j m k n : ℕ) :
    0 ≤ (if m*k=n then tripleWeight N j m *
      Taske724d7d203de1af512de02c5_primeInd (boxLower N j) (TSw_U N j) k else 0) := by
  unfold tripleWeight Taske724d7d203de1af512de02c5_primeInd
  split_ifs <;> norm_num

private lemma oneBoxTerm {N j m k n : ℕ} (hm : m ∈ Icc 1 (TSw_M N j))
    (hk : k ∈ Icc 1 (TSw_U N j)) (heq : m*k = n)
    (hα : tripleWeight N j m = 1) (hβ : boxLower N j ≤ k) (hprime : k.Prime) :
    1 ≤ boxWeight N j n := by
  let F := fun m k => if m*k=n then tripleWeight N j m *
    Taske724d7d203de1af512de02c5_primeInd (boxLower N j) (TSw_U N j) k else 0
  have hF : F m k = 1 := by
    simp [F, heq,hα,Taske724d7d203de1af512de02c5_primeInd,hβ,(mem_Icc.mp hk).2,hprime]
  rw [← hF]
  exact (single_le_sum (f := F m) (fun t _ => boxTerm_nonneg N j m t n) hk).trans
    (single_le_sum (f := fun m => ∑ k ∈ Icc 1 (TSw_U N j), F m k)
      (fun a _ => sum_nonneg (fun k _ => boxTerm_nonneg N j a k n)) hm)

private lemma locatePrime {N a : ℕ} (hN : 2 ≤ N) (hδ : 0 < TSw_delta N)
    (hrough : N < a^5) (hsmall : a^3 ≤ N) :
    ∃ j ∈ range (TSw_J N), boxLower N j ≤ a ∧ a ≤ TSw_U N j := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ha1 := aboveFifth.mpr hrough
  have ha2 := Nat.lt_floor_add_one ((N:ℝ)^(1/5:ℝ))
  have ha3 : (N:ℝ)^(1/5:ℝ) < (a:ℝ) := lt_of_lt_of_le ha2 (by exact_mod_cast ha1)
  have hz : Taske724d7d203de1af512de02c5_z N ≤ a := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1/8:ℝ)≤1/5)).trans ha3.le)
  have hzp : 0 < (Taske724d7d203de1af512de02c5_z N : ℝ) := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<N) (1/8:ℝ)) (Nat.le_ceil _)
  have hau : a ≤ Taske724d7d203de1af512de02c5_root N := by
    apply Nat.le_floor
    calc
      (a:ℝ) = ((a:ℝ)^3)^(1/3:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]; norm_num
      _ ≤ (N:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsmall) (by norm_num)
  have hz' : (Taske724d7d203de1af512de02c5_z N : ℝ) ≤ (a:ℝ) := by exact_mod_cast hz
  have hu' : (a:ℝ) ≤ (Taske724d7d203de1af512de02c5_root N : ℝ) := by exact_mod_cast hau
  have h1 : 1 < 1 + TSw_delta N := by linarith
  have hj := TSw_idx_lt_J h1 hzp hz' hu'
  obtain ⟨hlo,hhi⟩ := (TSw_mem_box_iff h1 hzp hz' hu').mpr rfl
  exact ⟨_,mem_range.mpr hj,max_le hlo ha1,hhi⟩

private lemma covered {N n : ℕ} (hN : 8 ≤ N) (hδ0 : 0 < TSw_delta N)
    (hδ : TSw_delta N ≤ 1/2) (hn : n ∈ switched N) :
    ∃ j ∈ range (TSw_J N), n ∈ Icc 1 (TSw_M N j * TSw_U N j) ∧
      (GoldbachRoughFifth.primorial N).Coprime (N-n) ∧ 1 ≤ boxWeight N j n := by
  classical
  obtain ⟨hmem,hlo,hhi,hp,a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,hrough,hprod⟩ := mem_filter.mp hn
  have hnN := mem_range.mp hmem
  let u := b*c*d
  have heq : u*a=n := by dsimp [u]; rw [← hprod]; ring
  have hu : 0 < u := Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos
  have haa : a^3 ≤ N := by
    calc
      a^3 = a*a*a := by ring
      _ ≤ b*c*d := Nat.mul_le_mul (Nat.mul_le_mul hab.le (hab.trans hbc).le) (hab.trans (hbc.trans hcd)).le
      _ ≤ u*a := Nat.le_mul_of_pos_right u ha.pos
      _ ≤ N := heq ▸ hnN.le
  obtain ⟨j,hj,hLa,haU⟩ := locatePrime (by omega) hδ0 hrough haa
  have hlower : TSw_L N j ≤ a := (le_max_left _ _).trans hLa
  have hz1 : 1 ≤ Taske724d7d203de1af512de02c5_z N := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < N by omega)) (1/8:ℝ))).ne'
  have hlen := TSw_U_le_L_mul (j := j) hδ0.le hz1
  have hUr : (TSw_U N j : ℝ) ≤ (a:ℝ)*(3/2) := hlen.trans
    (mul_le_mul (by exact_mod_cast hlower) (by linarith) (by linarith) (Nat.cast_nonneg _))
  have hUr' : 2 * TSw_U N j ≤ 3*a := by
    exact_mod_cast (show (2:ℝ)*TSw_U N j ≤ 3*a by linarith)
  have huU : u * TSw_U N j ≤ N := by
    have hmul := Nat.mul_le_mul_left u hUr'
    nlinarith only [hhi,heq,hmul]
  have huM : u ≤ TSw_M N j := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by exact_mod_cast (ha.pos.trans_le haU) : (0:ℝ) < TSw_U N j)).mpr
    exact_mod_cast huU
  have hbcop := roughPrimeUnit hb (hrough.trans_le (Nat.pow_le_pow_left hab.le _))
  have hccop := roughPrimeUnit hc (hrough.trans_le (Nat.pow_le_pow_left (hab.trans hbc).le _))
  have hdcop := roughPrimeUnit hd (hrough.trans_le (Nat.pow_le_pow_left (hab.trans (hbc.trans hcd)).le _))
  have huα : tripleWeight N j u = 1 := by
    unfold tripleWeight
    apply ite_eq_left
    refine ⟨huM,?_,?_,(hbcop.mul_left hccop).mul_left hdcop,b,c,d,hb,hc,hd,hLa.trans hab.le,hbc,hcd,rfl⟩
    · have h := Nat.mul_le_mul_left u haU
      nlinarith only [heq,h,hlo]
    · have h := Nat.mul_le_mul_left u hlower
      nlinarith only [heq,h,hhi]
  have hpn : 2 ≤ N-n := hp.two_le
  have h5 : N < (N-n)^5 := by
    have hh : 3*(N-n)^1 ≤ (N-n)^5 := by
      have ht := Nat.pow_le_pow_left hpn 4
      norm_num at ht
      rw [pow_one,pow_succ]
      exact Nat.mul_le_mul_right (N-n) (by omega)
    simp only [pow_one] at hh
    omega
  refine ⟨j,hj,mem_Icc.mpr ⟨by omega, heq ▸ Nat.mul_le_mul huM haU⟩,
    (roughPrimeUnit hp h5).symm,oneBoxTerm (mem_Icc.mpr ⟨hu,huM⟩)
      (mem_Icc.mpr ⟨ha.pos,haU⟩) heq huα hLa ha⟩

private lemma meshSmall : ∀ᶠ N : ℕ in atTop, 0 < TSw_delta N ∧ TSw_delta N ≤ 1/2 := by
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_ge_atTop 2] with N hN
  change 2 ≤ Real.log (N:ℝ) at hN
  unfold TSw_delta
  constructor
  · exact Real.rpow_pos_of_pos (by linarith) _
  · rw [Real.rpow_neg (by linarith), show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hN 20
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by norm_num at h ⊢; linarith)

private lemma coveredCard :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N, ((switched N).card : ℝ) ≤
      ∑ j ∈ range (TSw_J N), (boxSieve N j he).siftedSum := by
  classical
  filter_upwards [eventually_ge_atTop 8,meshSmall,meshEventually] with N hN hδ hg he
  let X := fun j => TSw_M N j * TSw_U N j
  let F := fun j n => if n ∈ Icc 1 (X j) ∧ (GoldbachRoughFifth.primorial N).Coprime (N-n)
    then boxWeight N j n else 0
  have hF (j n : ℕ) : 0 ≤ F j n := by dsimp only [F]; split_ifs <;> first | exact boxWeight_nonneg _ _ _ | rfl
  have hsum (j : ℕ) : (∑ n ∈ switched N, F j n) ≤ (boxSieve N j he).siftedSum := by
    change _ ≤ ∑ p ∈ (Icc 1 (X j)).image (fun n => N-n),
      if (GoldbachRoughFifth.primorial N).Coprime p then boxWeight N j (N-p) else 0
    rw [sum_image (reflectionInj (hg j).1)]
    calc
      _ = ∑ n ∈ (switched N).filter (fun n => n ∈ Icc 1 (X j)), F j n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        by_cases hn : n ∈ Icc 1 (X j) <;> simp only [F,hn,true_and,false_and,ite_true,ite_false]
      _ ≤ ∑ n ∈ Icc 1 (X j), F j n := sum_le_sum_of_subset_of_nonneg
        (fun n hn => (mem_filter.mp hn).2) (fun n _ _ => hF j n)
      _ = _ := by
        apply sum_congr rfl
        intro n hn
        simp only [F,hn,true_and,Nat.sub_sub_self ((mem_Icc.mp hn).2.trans (hg j).1)]
  calc
    ((switched N).card : ℝ) = ∑ _n ∈ switched N, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ switched N, ∑ j ∈ range (TSw_J N), F j n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨j,hj,hx,hp,hw⟩ := covered hN hδ.1 hδ.2 hn
      apply le_trans _ (single_le_sum (f := fun j => F j n) (fun j _ => hF j n) hj)
      have hmem : n ∈ Icc 1 (X j) := hx
      dsimp only [F]
      rw [ite_eq_left (And.intro hmem hp)]
      exact hw
    _ = ∑ j ∈ range (TSw_J N), ∑ n ∈ switched N, F j n := sum_comm
    _ ≤ _ := sum_le_sum (fun j _ => hsum j)

private lemma fourCount (N : ℕ) :
    ((hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 4)).card ≤
      (switched N).card + ((hits N).filter (fun p => ¬ Squarefree (N-p))).card := by
  classical
  let E := (hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 4)
  have hsf : (E.filter (fun p => Squarefree (N-p))).card ≤ (switched N).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hpE,hfree⟩ := mem_filter.mp hp
      obtain ⟨hh,hfour⟩ := mem_filter.mp hpE
      obtain ⟨hpN,hprime,hlo,hhi,hm,hrough⟩ := mem_filter.mp hh
      have hlt := mem_range.mp hpN
      obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,hpow,hprod⟩ :=
        fourPrimes hfree hfour hrough
      change N-p ∈ switched N
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hprime.pos; omega), by omega, by omega,
        (by simpa only [Nat.sub_sub_self hlt.le] using hprime),
        a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,hpow,hprod⟩
    · intro p hp q hq heq
      have hlt {p : ℕ} (hp' : p ∈ E.filter (fun r => Squarefree (N-r))) : p < N :=
        mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
      have hp' := hlt hp
      have hq' := hlt hq
      change N-p = N-q at heq
      omega
  have hnsf : E.filter (fun p => ¬ Squarefree (N-p)) ⊆
      (hits N).filter (fun p => ¬ Squarefree (N-p)) := by
    intro p hp
    obtain ⟨hpE,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hpE).1,hn⟩
  change E.card ≤ _
  rw [← card_filter_add_card_filter_not (s := E) (p := fun p => Squarefree (N-p))]
  exact Nat.add_le_add hsf (card_le_card hnsf)

private noncomputable def upperConstant : ℝ := suzukiLowerSieveAmplitude / (49/20) * (9/500)

private lemma amplitudePositive : 0 < suzukiLowerSieveAmplitude := by
  unfold suzukiLowerSieveAmplitude
  have h : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2*k+1) 3 :=
    tsum_nonneg suzuki_oddLayer_at_three_nonneg
  linarith

private noncomputable def primeStep (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ)/p else 0

private noncomputable def primeSum (n : ℕ) := ∑ i ∈ range n, primeStep i

private lemma primeStepNonneg (p : ℕ) : 0 ≤ primeStep p := by
  unfold primeStep
  split_ifs with hp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
  · rfl

private lemma primeStepLeOne (p : ℕ) : primeStep p ≤ 1 := by
  unfold primeStep
  split_ifs with hp
  · rw [div_le_one (by exact_mod_cast hp.pos)]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (p:ℝ) by exact_mod_cast hp.pos)]
  · norm_num

private lemma primeSumStep (n : ℕ) : primeSum (n+1) = primeSum n + primeStep n :=
  sum_range_succ _ _

private lemma primeSumMertens :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p →
      |primeSum (p+1) - Real.log p| ≤ C := by
  obtain ⟨C,hC,h⟩ := GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mertensFirst
  refine ⟨C,hC,?_⟩
  intro p hp
  have hh := h p (by exact_mod_cast hp)
  simpa only [Nat.floor_natCast,GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo,
    sum_filter,primeSum,primeStep] using hh

/- In Mertens coordinates, each prime occupies an interval of length log p / p.
   Summing a decreasing polynomial over disjoint intervals gives the following bound. -/
private lemma sliceBound (t : ℕ → ℝ) (ht : ∀ i, t i ≤ t (i+1)) (S : Finset ℕ) (R k : ℕ)
    (hS : S ⊆ range R) (hk : k ≤ 2) (L H : ℝ) (hLH : L ≤ H)
    (hslice : ∀ i ∈ S, L ≤ t i ∧ t (i+1) ≤ H) :
    (∑ i ∈ S, (t (i+1)-t i)*(H-t (i+1))^k) ≤ (H-L)^(k+1)/(k+1:ℕ) := by
  let F := fun i => (max (H-max L (t i)) 0)^(k+1)
  have hmono (i : ℕ) : F (i+1) ≤ F i :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0
      (sub_le_sub_left (max_le_max_left L (ht i)) H)) _
  have hterm (i : ℕ) (hi : i ∈ S) :
      (t (i+1)-t i)*(H-t (i+1))^k * (k+1:ℕ) ≤ F i-F (i+1) := by
    obtain ⟨hL,hH⟩ := hslice i hi
    have hm := ht i
    have hd := sub_nonneg.mpr hm
    have hp := sub_nonneg.mpr hH
    dsimp only [F]
    rw [max_eq_right hL,max_eq_right (hL.trans hm),max_eq_left (sub_nonneg.mpr (hm.trans hH)),
      max_eq_left hp]
    let a := t (i+1) - t i
    let b := H - t (i+1)
    have he : H - t i = a + b := by dsimp [a,b]; ring
    rw [he]
    change a*b^k*(k+1:ℕ) ≤ (a+b)^(k+1)-b^(k+1)
    have ha : 0 ≤ a := hd
    have hb : 0 ≤ b := hp
    interval_cases k <;> norm_num <;> nlinarith only [sq_nonneg a, mul_nonneg (sq_nonneg a) hb,
      mul_nonneg (sq_nonneg a) ha]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ S, (F i - F (i+1)) := sum_le_sum hterm
    _ ≤ ∑ i ∈ range R, (F i - F (i+1)) := sum_le_sum_of_subset_of_nonneg hS
      (fun i _ _ => sub_nonneg.mpr (hmono i))
    _ = F 0 - F R := by
      clear hS
      induction R with
      | zero => simp
      | succ r ih => rw [sum_range_succ,ih]; ring
    _ ≤ (H-L)^(k+1) := by
      have hR : 0 ≤ F R := pow_nonneg (le_max_right _ _) _
      refine (sub_le_self _ hR).trans ?_
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le
        (sub_le_sub_left (le_max_left _ _) H) (sub_nonneg.mpr hLH)) _

private noncomputable def firstAxis (N : ℕ) (L M : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter (fun a => L ≤ primeSum a ∧ primeSum (a+1) ≤ M/4)

private noncomputable def secondAxis (N a : ℕ) (M h : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter (fun b => primeSum (a+1) ≤ primeSum b+h ∧
    primeSum (b+1)+h ≤ (M-primeSum (a+1))/3)

private noncomputable def thirdAxis (N a b : ℕ) (M h : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter (fun c => primeSum (b+1)+h ≤ primeSum c+2*h ∧
    primeSum (c+1)+2*h ≤ (M-primeSum (a+1)-(primeSum (b+1)+h))/2)

/- The three successive slices have degrees zero, one and two. Their endpoint
   differences give the ordered chamber volume with denominator 144. -/
private lemma chamberBound (N : ℕ) (L M h : ℝ) (hLM : L ≤ M/4) :
    (∑ a ∈ firstAxis N L M, primeStep a *
      ∑ b ∈ secondAxis N a M h, primeStep b * ∑ c ∈ thirdAxis N a b M h, primeStep c) ≤
      (M-4*L)^3/144 := by
  have ht (h : ℝ) (i : ℕ) : primeSum i+h ≤ primeSum (i+1)+h := by
    rw [primeSumStep]; linarith only [primeStepNonneg i]
  have hm (i : ℕ) : primeSum i ≤ primeSum (i+1) := by rw [primeSumStep]; linarith only [primeStepNonneg i]
  have hinner (a b : ℕ) (hb : b ∈ secondAxis N a M h) :
      (∑ c ∈ thirdAxis N a b M h, primeStep c) ≤ (3/2)*((M-primeSum (a+1))/3-(primeSum (b+1)+h)) := by
    have hh := (mem_filter.mp hb).2.2
    have H := sliceBound (fun i => primeSum i+2*h) (ht _) (thirdAxis N a b M h) N 0
      (filter_subset _ _) (by decide) (primeSum (b+1)+h) ((M-primeSum (a+1)-(primeSum (b+1)+h))/2)
      (by linarith) (fun c hc => (mem_filter.mp hc).2)
    simp only [primeSumStep, add_sub_add_right_eq_sub, add_sub_cancel_left, pow_zero, mul_one,
      Nat.zero_add, Nat.cast_one, pow_one, div_one] at H
    simp only [primeSumStep]
    linarith only [H]
  have hmiddle (a : ℕ) (ha : a ∈ firstAxis N L M) :
      (∑ b ∈ secondAxis N a M h, primeStep b * ∑ c ∈ thirdAxis N a b M h, primeStep c) ≤
        (4/3)*(M/4-primeSum (a+1))^2 := by
    have hh := (mem_filter.mp ha).2.2
    have H := sliceBound (fun i => primeSum i+h) (ht _) (secondAxis N a M h) N 1
      (filter_subset _ _) (by decide) (primeSum (a+1)) ((M-primeSum (a+1))/3)
      (by linarith) (fun b hb => (mem_filter.mp hb).2)
    simp only [add_sub_add_right_eq_sub, primeSumStep, add_sub_cancel_left, pow_one] at H
    calc
      _ ≤ ∑ b ∈ secondAxis N a M h, (3/2)* (primeStep b*((M-primeSum (a+1))/3-(primeSum (b+1)+h))) := by
        apply sum_le_sum
        intro b hb
        exact (mul_le_mul_of_nonneg_left (hinner a b hb) (primeStepNonneg _)).trans_eq (by ring)
      _ = _ := (mul_sum ..).symm
      _ ≤ (3/2)*(((M-primeSum (a+1))/3-primeSum (a+1))^2/2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [primeSumStep,Nat.reduceAdd,Nat.cast_ofNat] using H
      _ = _ := by ring
  have H := sliceBound primeSum hm (firstAxis N L M) N 2 (filter_subset _ _) (by decide) L (M/4)
    hLM (fun a ha => (mem_filter.mp ha).2)
  simp only [primeSumStep,add_sub_cancel_left] at H
  calc
    _ ≤ ∑ a ∈ firstAxis N L M, (4/3)*(primeStep a*(M/4-primeSum (a+1))^2) := by
      apply sum_le_sum
      intro a ha
      exact (mul_le_mul_of_nonneg_left (hmiddle a ha) (primeStepNonneg _)).trans_eq (by ring)
    _ = _ := (mul_sum ..).symm
    _ ≤ (4/3)*((M/4-L)^3/3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [primeSumStep,Nat.reduceAdd,Nat.cast_ofNat] using H
    _ = _ := by ring

private lemma psiRelative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, |Chebyshev.psi y - y| ≤ ε*y := by
  obtain ⟨K,Y,hK,_,h⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_pnt
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K/ε))] with y hy h1 hl
  have hl1 : 1 ≤ Real.log y := (le_max_left _ _).trans hl
  have hlp : 0 < Real.log y := by linarith
  have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hl)
  have hb := h y hy
  apply hb.trans
  rw [Real.rpow_neg hlp.le,Real.rpow_two,← div_eq_mul_inv]
  apply (div_le_iff₀ (sq_pos_of_pos hlp)).mpr
  have hεlog : K ≤ ε*(Real.log y)^2 := by
    nlinarith only [hh,mul_le_mul_of_nonneg_left (show Real.log y ≤ (Real.log y)^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl1) hlp.le]) hε.le]
  nlinarith only [mul_le_mul_of_nonneg_right hεlog (by linarith : 0≤y)]

private noncomputable def lastPrimes (N : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter fun p => p.Prime ∧ N < p^5 ∧ 333/1000*x < p ∧ (p:ℝ) ≤ 667/1000*x

private lemma lastPrimeMass :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      (∑ p ∈ lastPrimes N x, Real.log p) ≤ 335/1000*x := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (psiRelative (1/1000) (by norm_num))
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4*max Y 1)
  filter_upwards [ht] with N hN x hx
  by_cases hem : (lastPrimes N x).Nonempty
  · obtain ⟨d,hd⟩ := hem
    obtain ⟨hdp,hrough,hlo,hhi⟩ := (mem_filter.mp hd).2
    have hroot := Nat.lt_floor_add_one ((N:ℝ)^(1/5:ℝ))
    have hdreal : (N:ℝ)^(1/5:ℝ) < d := hroot.trans_le (by exact_mod_cast aboveFifth.mpr hrough)
    change 4*max Y 1 ≤ (N:ℝ)^(1/5:ℝ) at hN
    let u := 667/1000*x
    let l := 333/1000*x
    have hy1 : Y ≤ l := by dsimp [l]; linarith only [hhi,hdreal,hN,le_max_left Y 1,hx]
    have hlu : l ≤ u := by dsimp [l,u]; linarith
    have hfloor := Nat.floor_mono hlu
    have hdis : Disjoint (Ioc 0 ⌊l⌋₊) (Ioc ⌊l⌋₊ ⌊u⌋₊) := disjoint_left.mpr (fun n h1 h2 => (not_lt_of_ge (mem_Ioc.mp h1).2) (mem_Ioc.mp h2).1)
    have hsub : lastPrimes N x ⊆ Ioc ⌊l⌋₊ ⌊u⌋₊ := by
      intro p hp
      obtain ⟨_,_,hl',hu'⟩ := (mem_filter.mp hp).2
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (by dsimp [l]; positivity)).mpr hl', Nat.le_floor hu'⟩
    have hpsi : ∑ p ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (ArithmeticFunction.vonMangoldt p:ℝ) =
        Chebyshev.psi u - Chebyshev.psi l := by
      have hun : Ioc 0 ⌊l⌋₊ ∪ Ioc ⌊l⌋₊ ⌊u⌋₊ = Ioc 0 ⌊u⌋₊ := by
        ext n
        simp only [mem_union,mem_Ioc]
        omega
      have hh := sum_union (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℝ)) hdis
      rw [hun] at hh
      change _ = (∑ n ∈ Ioc 0 ⌊u⌋₊, (ArithmeticFunction.vonMangoldt n:ℝ)) - _
      unfold Chebyshev.psi
      linarith only [hh]
    calc
      _ = ∑ p ∈ lastPrimes N x, (ArithmeticFunction.vonMangoldt p:ℝ) := sum_congr rfl
        (fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1).symm)
      _ ≤ ∑ p ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, (ArithmeticFunction.vonMangoldt p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := by
        rw [hpsi]
        have h1 := (abs_le.mp (hY l hy1)).1
        have h2 := (abs_le.mp (hY u (hy1.trans hlu))).2
        dsimp [l,u] at *
        linarith only [h1,h2]
  · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty]
    positivity

private abbrev Quartet := Σ _a : ℕ, Σ _b : ℕ, Σ _c : ℕ, ℕ

private noncomputable def endScale (N a b c : ℕ) : ℝ := (N:ℝ)/((a:ℝ)*b*c)

private noncomputable def quartets (N : ℕ) (L M h : ℝ) : Finset Quartet :=
  (firstAxis N L M).sigma fun a => (secondAxis N a M h).sigma fun b =>
    (thirdAxis N a b M h).sigma fun c => lastPrimes N (endScale N a b c)

private noncomputable def quartetWeight (v : Quartet) : ℝ :=
  (v.1:ℝ)*primeStep v.1*((v.2.1:ℝ)*primeStep v.2.1)*
    ((v.2.2.1:ℝ)*primeStep v.2.2.1)*Real.log v.2.2.2

private lemma quartetNonneg {N : ℕ} {L M h : ℝ} {v : Quartet} (hv : v ∈ quartets N L M h) :
    0 ≤ quartetWeight v := by
  obtain ⟨_,hd⟩ := mem_sigma.mp (mem_sigma.mp (mem_sigma.mp hv).2).2
  have hp : v.2.2.2.Prime := (mem_filter.mp hd).2.1
  have hl := Real.log_nonneg (show 1≤(v.2.2.2:ℝ) by exact_mod_cast hp.one_le)
  unfold quartetWeight
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))) (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))) hl

private lemma weightedQuartets :
    ∀ᶠ N : ℕ in atTop, ∀ L M h : ℝ, L ≤ M/4 →
      (∑ v ∈ quartets N L M h, quartetWeight v) ≤
        (335/1000)*(N:ℝ)*(M-4*L)^3/144 := by
  filter_upwards [lastPrimeMass] with N hlast L M h hLM
  let w := fun a b c : ℕ => (a:ℝ)*primeStep a*((b:ℝ)*primeStep b)*((c:ℝ)*primeStep c)
  have hw (a b c : ℕ) : 0 ≤ w a b c := by
    dsimp [w]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))) (mul_nonneg (Nat.cast_nonneg _) (primeStepNonneg _))
  have hinner (a b c : ℕ) :
      (∑ d ∈ lastPrimes N (endScale N a b c), w a b c * Real.log d) ≤
      (335/1000)*(N:ℝ)*primeStep a*primeStep b*primeStep c := by
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (hlast (endScale N a b c)
      (by dsimp [endScale]; positivity)) (hw a b c)).trans
    dsimp [w,endScale]
    by_cases hz : (a:ℝ)*b*c = 0
    · rw [hz,div_zero,mul_zero,mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (primeStepNonneg _)) (primeStepNonneg _))
        (primeStepNonneg _)
    · apply le_of_eq
      obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hz
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
      field_simp [ha,hb,hc]
  unfold quartets
  simp only [sum_sigma,quartetWeight]
  change (∑ a ∈ firstAxis N L M, ∑ b ∈ secondAxis N a M h, ∑ c ∈ thirdAxis N a b M h,
    ∑ d ∈ lastPrimes N (endScale N a b c), w a b c * Real.log d) ≤ _
  calc
    _ ≤ ∑ a ∈ firstAxis N L M, ∑ b ∈ secondAxis N a M h, ∑ c ∈ thirdAxis N a b M h,
        (335/1000)*(N:ℝ)*primeStep a*primeStep b*primeStep c := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      exact sum_le_sum (fun c _ => hinner a b c)
    _ = (335/1000)*(N:ℝ) * (∑ a ∈ firstAxis N L M, primeStep a *
        ∑ b ∈ secondAxis N a M h, primeStep b * ∑ c ∈ thirdAxis N a b M h, primeStep c) := by
      simp only [mul_sum,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (chamberBound N L M h hLM) (by positivity :
      0≤(335/1000:ℝ)*N)).trans_eq (by ring)

private lemma logProductLower {x a b c d : ℝ} (hx : 0 < x)
    (ha : x/5 ≤ a) (hb : x/5 ≤ b) (hc : x/5 ≤ c) (hd : x/5 ≤ d)
    (hsum : (999/1000)*x ≤ a+b+c+d) : x^4/314 ≤ a*b*c*d := by
  let t := x/5
  have ht : 0 < t := by dsimp [t]; positivity
  have ha' : 0 ≤ a-t := by dsimp [t]; linarith
  have hb' : 0 ≤ b-t := by dsimp [t]; linarith
  have hc' : 0 ≤ c-t := by dsimp [t]; linarith
  have hd' : 0 ≤ d-t := by dsimp [t]; linarith
  have h2 : t*(a+b-t) ≤ a*b := by nlinarith only [mul_nonneg ha' hb']
  have h3 : t^2*(a+b+c-2*t) ≤ a*b*c := by
    nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0≤c by linarith),
      mul_nonneg ht.le (mul_nonneg (show 0≤a+b-2*t by linarith) hc')]
  have h4 : t^3*(a+b+c+d-3*t) ≤ a*b*c*d := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 (show 0≤d by linarith),
      mul_nonneg (sq_nonneg t) (mul_nonneg (show 0≤a+b+c-3*t by linarith) hd')]
  apply le_trans _ h4
  dsimp [t]
  nlinarith only [mul_le_mul_of_nonneg_left hsum (pow_nonneg hx.le 3),pow_nonneg hx.le 4]

private noncomputable def boxPairs (N j : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 1 (TSw_M N j) ×ˢ Icc 1 (TSw_U N j)).filter (fun v =>
    tripleWeight N j v.1 = 1 ∧ Taske724d7d203de1af512de02c5_primeInd (boxLower N j) (TSw_U N j) v.2 = 1)

private noncomputable def entries (N : ℕ) := (range (TSw_J N)).sigma (boxPairs N)

private lemma boxExpansion (x j : ℕ) :
    ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), boxWeight x j n =
      ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
        tripleWeight x j p.1 * Taske724d7d203de1af512de02c5_primeInd (boxLower x j) (TSw_U x j) p.2 := by
  calc ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), boxWeight x j n
      = ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
          ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            if p.1 * p.2 = n then tripleWeight x j p.1 * Taske724d7d203de1af512de02c5_primeInd (boxLower x j) (TSw_U x j) p.2 else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold boxWeight boxSeq Taske724d7d203de1af512de02c5_convSeq
        rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
          ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
            if p.1 * p.2 = n then tripleWeight x j p.1 * Taske724d7d203de1af512de02c5_primeInd (boxLower x j) (TSw_U x j) p.2 else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
          tripleWeight x j p.1 * Taske724d7d203de1af512de02c5_primeInd (boxLower x j) (TSw_U x j) p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hm := (Finset.mem_product.mp hp).1
        have hk := (Finset.mem_product.mp hp).2
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j) :=
          Finset.mem_Icc.mpr ⟨by calc 1 = 1 * 1 := rfl
              _ ≤ p.1 * p.2 := Nat.mul_le_mul hm1 hk1,
            Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
        rw [Finset.sum_eq_single (p.1 * p.2)]
        · rw [ite_eq_left rfl]
        · intro n _ hn
          simp [Ne.symm hn]
        · intro h
          exact absurd hmem h

private lemma entryMass (N : ℕ) : (∑ j ∈ range (TSw_J N), boxMass N j) = ((entries N).card:ℝ) := by
  unfold entries
  rw [card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  unfold boxMass boxPairs
  rw [boxExpansion,natCast_card_filter]
  apply sum_congr rfl
  intro v _
  unfold tripleWeight Taske724d7d203de1af512de02c5_primeInd
  split_ifs <;> simp_all

private abbrev Entry := Σ _j : ℕ, ℕ × ℕ

private def Fits (N : ℕ) (e : Entry) (v : Quartet) : Prop :=
  let j := e.1
  let a := v.1
  let b := v.2.1
  let c := v.2.2.1
  let d := v.2.2.2
  a = e.2.2 ∧ b*c*d = e.2.1 ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
  boxLower N j ≤ a ∧ a ≤ TSw_U N j ∧ boxLower N j ≤ b ∧ b < c ∧ c < d ∧
  N < 3*TSw_U N j*e.2.1 ∧ 3*TSw_L N j*e.2.1 < 2*N

private lemma entryExists {N : ℕ} {e : Entry} (he : e ∈ entries N) : ∃ v, Fits N e v := by
  obtain ⟨_,h⟩ := mem_sigma.mp he
  obtain ⟨hα,hβ⟩ := (mem_filter.mp h).2
  unfold tripleWeight at hα
  split_ifs at hα with ht
  · obtain ⟨_,hlo,hhi,_,b,c,d,hb,hc,hd,hbL,hbc,hcd,hbcd⟩ := ht
    unfold Taske724d7d203de1af512de02c5_primeInd at hβ
    split_ifs at hβ with hq
    · exact ⟨⟨e.2.2,b,c,d⟩,rfl,hbcd,hq.2.2,hb,hc,hd,hq.1,hq.2.1,hbL,hbc,hcd,hlo,hhi⟩
    · norm_num at hβ
  · norm_num at hα

private noncomputable def entryQuartet (N : ℕ) (e : Entry) : Quartet := by
  classical
  exact if he : e ∈ entries N then (entryExists he).choose else ⟨0,0,0,0⟩

private lemma entryFits {N : ℕ} {e : Entry} (he : e ∈ entries N) : Fits N e (entryQuartet N e) := by
  unfold entryQuartet
  rw [dite_eq_left he]
  exact (entryExists he).choose_spec

private lemma boxIndex {N j a : ℕ} (hN : 0 < N) (hδ : 0 < TSw_delta N)
    (haL : boxLower N j ≤ a) (haU : a ≤ TSw_U N j) : j = TSw_idx N a := by
  have hl : TSw_L N j ≤ a := (le_max_left _ _).trans haL
  have hz := (TSw_L_ge (x:=N) (j:=j)).trans hl
  have hu := haU.trans (TSw_U_le_root N j)
  have hzp : (0:ℝ)< Taske724d7d203de1af512de02c5_z N := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) (1/8:ℝ)) (Nat.le_ceil _)
  exact (TSw_mem_box_iff (by linarith) hzp (by exact_mod_cast hz) (by exact_mod_cast hu)).mp ⟨hl,haU⟩

private lemma entryInjective {N : ℕ} (hN : 0 < N) (hδ : 0 < TSw_delta N) :
    Set.InjOn (entryQuartet N) (entries N : Finset Entry) := by
  intro e he e' he' heq
  let v := entryQuartet N e
  have hf : Fits N e v := entryFits he
  have hf' : Fits N e' v := by change Fits N e' (entryQuartet N e); rw [heq]; exact entryFits he'
  obtain ⟨ha,hu,_,_,_,_,hl,hh,_⟩ := hf
  obtain ⟨ha',hu',_,_,_,_,hl',hh',_⟩ := hf'
  have hj := (boxIndex hN hδ hl hh).trans (boxIndex hN hδ hl' hh').symm
  obtain ⟨j,u,a⟩ := e
  obtain ⟨j',u',a'⟩ := e'
  change j = j' at hj
  change v.1 = a at ha
  change v.1 = a' at ha'
  have h1 := ha.symm.trans ha'
  have h2 : u = u' := hu.symm.trans hu'
  cases hj
  cases h1
  cases h2
  rfl

private lemma meshTiny : ∀ᶠ N : ℕ in atTop, TSw_delta N ≤ 1/10000 := by
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_ge_atTop 2] with N hN
  change 2 ≤ Real.log (N:ℝ) at hN
  unfold TSw_delta
  rw [Real.rpow_neg (by linarith), show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hN 20
  exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by norm_num at h ⊢; linarith)

private lemma boxGeometry {N : ℕ} {e : Entry} {v : Quartet} (hfit : Fits N e v)
    (hN : 0 < N) (hδ : 0 < TSw_delta N) (hsmall : TSw_delta N ≤ 1/10000) :
    let a := (v.1:ℝ)
    let b := (v.2.1:ℝ)
    let c := (v.2.2.1:ℝ)
    let d := (v.2.2.2:ℝ)
    a ≤ 2*b ∧ (333/1000)*(N:ℝ) < a*b*c*d ∧ a*b*c*d ≤ (667/1000)*(N:ℝ) := by
  obtain ⟨_,hu,ha,hb,hc,hd,haL,haU,hbL,_,_,hlo,hhi⟩ := hfit
  dsimp only
  let a : ℝ := v.1
  let b : ℝ := v.2.1
  let c : ℝ := v.2.2.1
  let d : ℝ := v.2.2.2
  let u : ℝ := e.2.1
  let L : ℝ := TSw_L N e.1
  let U : ℝ := TSw_U N e.1
  change a ≤ 2*b ∧ 333/1000*(N:ℝ) < a*b*c*d ∧ a*b*c*d ≤ 667/1000*(N:ℝ)
  have hu' : b*c*d=u := by dsimp only [b,c,d,u]; exact_mod_cast hu
  have hupos : 0 ≤ u := Nat.cast_nonneg _
  have hLpos : 0 ≤ L := Nat.cast_nonneg _
  have hz : 1 ≤ Taske724d7d203de1af512de02c5_z N := Nat.ceil_pos.mpr
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hw : U ≤ L*(1+TSw_delta N) := TSw_U_le_L_mul hδ.le hz
  have hUL : U ≤ (10001/10000)*L := hw.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hLpos])
  have hLa : L ≤ a := by dsimp only [L,a]; exact_mod_cast (show TSw_L N e.1 ≤ v.1 from (le_max_left _ _).trans haL)
  have hLb : L ≤ b := by dsimp only [L,b]; exact_mod_cast (show TSw_L N e.1 ≤ v.2.1 from (le_max_left _ _).trans hbL)
  have haU' : a ≤ U := by dsimp only [a,U]; exact_mod_cast haU
  have hlo' : (N:ℝ)<3*U*u := by dsimp only [U,u]; exact_mod_cast hlo
  have hhi' : 3*L*u<2*(N:ℝ) := by dsimp only [L,u]; exact_mod_cast hhi
  have hprod : a*b*c*d=a*u := by rw [← hu']; ring
  rw [hprod]
  obtain ⟨h1,h2,h3⟩ := And.intro (mul_le_mul_of_nonneg_right hUL hupos)
    (And.intro (mul_le_mul_of_nonneg_right hLa hupos) (mul_le_mul_of_nonneg_right haU' hupos))
  constructor
  · linarith only [hUL,haU',hLb,hLpos]
  · constructor <;> nlinarith only [h1,h2,h3,hlo',hhi',mul_nonneg hLpos hupos]

private noncomputable def chamberShift (C : ℝ) := 2*C+3
private noncomputable def chamberStart (N : ℕ) (C : ℝ) := Real.log N / 5-C-1
private noncomputable def chamberEnd (N : ℕ) (C : ℝ) := Real.log N + 4*C+5*chamberShift C

private lemma fittedQuartet {N : ℕ} {e : Entry} {v : Quartet} {C : ℝ}
    (hfit : Fits N e v) (hN : 2 ≤ N) (hδ : 0 < TSw_delta N) (hsmall : TSw_delta N ≤ 1/10000)
    (hlarge : 1000 * Real.log 4 ≤ Real.log N)
    (hC : ∀ p : ℕ, 2 ≤ p → |primeSum (p+1)-Real.log p| ≤ C) :
    v ∈ quartets N (chamberStart N C) (chamberEnd N C) (chamberShift C) ∧
    (Real.log N)^4/314 ≤ quartetWeight v := by
  obtain ⟨a,b,c,d⟩ := v
  obtain ⟨hab,hl,hu⟩ := boxGeometry hfit (by omega) hδ hsmall
  change (a:ℝ) ≤ 2*b at hab
  change 333/1000*(N:ℝ)<(a:ℝ)*b*c*d at hl
  change (a:ℝ)*b*c*d≤667/1000*(N:ℝ) at hu
  obtain ⟨_,_,ha,hb,hc,hd,haL,_,hbL,hbc,hcd,_⟩ := hfit
  change a.Prime at ha
  change b.Prime at hb
  change c.Prime at hc
  change d.Prime at hd
  change b<c at hbc
  change c<d at hcd
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hnp : (a:ℝ)*b*c*d < N := by linarith only [hu,hNpos]
  have hprodN : a*b*c*d < N := by exact_mod_cast hnp
  have haN : a < N := (Nat.le_mul_of_pos_right a (Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos)).trans_lt
    (by simpa only [Nat.mul_assoc] using hprodN)
  have hbN : b < N := by
    have hdiv : b ∣ a*b*c*d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos) hdiv).trans_lt hprodN
  have hcN : c < N := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans_lt hprodN
  have hdN : d < N := (Nat.le_mul_of_pos_left d (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos)).trans_lt hprodN
  have har : N<a^5 := aboveFifth.mp ((le_max_right _ _).trans haL)
  have hbr : N<b^5 := aboveFifth.mp ((le_max_right _ _).trans hbL)
  have hcr : N<c^5 := hbr.trans_le (Nat.pow_le_pow_left hbc.le _)
  have hdr : N<d^5 := hcr.trans_le (Nat.pow_le_pow_left hcd.le _)
  have hlogp (p : ℕ) (hr : N<p^5) : Real.log N /5 ≤ Real.log p := by
    have h := Real.log_le_log hNpos (show (N:ℝ) ≤ (p:ℝ)^5 by exact_mod_cast hr.le)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hap : 0<(a:ℝ) := by exact_mod_cast ha.pos
  have hbp : 0<(b:ℝ) := by exact_mod_cast hb.pos
  have hcp : 0<(c:ℝ) := by exact_mod_cast hc.pos
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd.pos
  have hlogs : Real.log ((a:ℝ)*b*c*d) = Real.log a+Real.log b+Real.log c+Real.log d := by
    rw [Real.log_mul (by positivity) hdp.ne',Real.log_mul (by positivity) hcp.ne',Real.log_mul hap.ne' hbp.ne']
  have low := Real.log_le_log (div_pos hNpos (by norm_num : (0:ℝ)<4))
    (show (N:ℝ)/4 ≤ (a:ℝ)*b*c*d by linarith only [hl,hNpos])
  rw [Real.log_div hNpos.ne' (by norm_num),hlogs] at low
  have high := Real.log_le_log (mul_pos (mul_pos (mul_pos hap hbp) hcp) hdp) hnp.le
  rw [hlogs] at high
  have hcdlog := Real.log_le_log hcp (by exact_mod_cast hcd.le : (c:ℝ)≤d)
  have hgeom : Real.log a ≤ Real.log b+1 := by
    have ht := Real.log_le_log hap hab
    rw [Real.log_mul (by norm_num) hbp.ne'] at ht
    linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let shift := chamberShift C
  let L := chamberStart N C
  let M := chamberEnd N C
  have hbound (p : ℕ) (hp : p.Prime) :
      Real.log p-C-1 ≤ primeSum p ∧ primeSum (p+1) ≤ Real.log p+C := by
    have hh := abs_le.mp (hC p hp.two_le)
    have hz := primeSumStep p
    exact ⟨by linarith only [hh.1,hz,primeStepLeOne p],by linarith only [hh.2]⟩
  have ha' := hbound a ha
  have hb' := hbound b hb
  have hc' := hbound c hc
  have hab' : primeSum (a+1) ≤ primeSum b+shift := by dsimp [shift,chamberShift]; linarith only [ha'.2,hb'.1,hgeom]
  have hbc' : primeSum (b+1)+shift ≤ primeSum c+2*shift := by
    dsimp [shift,chamberShift]
    linarith only [hb'.2,hc'.1,Real.log_le_log hbp (by exact_mod_cast hbc.le : (b:ℝ)≤c)]
  have he : primeSum (a+1)+(primeSum (b+1)+shift)+2*(primeSum (c+1)+2*shift) ≤ M := by
    dsimp [M,chamberEnd,shift]
    linarith only [ha'.2,hb'.2,hc'.2,hcdlog,high]
  have hmono (p : ℕ) : primeSum p ≤ primeSum (p+1) := by rw [primeSumStep]; linarith only [primeStepNonneg p]
  constructor
  · apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr haN,?_,?_⟩,mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hbN,hab',?_⟩,mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hcN,hbc',?_⟩,mem_filter.mpr ⟨mem_range.mpr hdN,hd,hdr,?_,?_⟩⟩⟩⟩
    · change L ≤ primeSum a
      dsimp [L,chamberStart]
      linarith only [ha'.1,hlogp a har]
    · change primeSum (a+1) ≤ M/4
      linarith only [he,hab',hbc',hmono b,hmono c]
    · change primeSum (b+1)+shift ≤ (M-primeSum (a+1))/3
      linarith only [he,hbc',hmono c]
    · change primeSum (c+1)+2*shift ≤ (M-primeSum (a+1)-(primeSum (b+1)+shift))/2
      linarith only [he]
    · change 333/1000*((N:ℝ)/((a:ℝ)*b*c)) < d
      rw [← mul_div_assoc,div_lt_iff₀ (mul_pos (mul_pos hap hbp) hcp)]
      linarith only [hl]
    · change (d:ℝ) ≤ 667/1000*((N:ℝ)/((a:ℝ)*b*c))
      rw [← mul_div_assoc,le_div_iff₀ (mul_pos (mul_pos hap hbp) hcp)]
      linarith only [hu]
  · have hprime (p : ℕ) (hp : p.Prime) : (p:ℝ)*primeStep p = Real.log p := by
      simp only [primeStep,hp,ite_true]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    change _ ≤ (a:ℝ)*primeStep a*((b:ℝ)*primeStep b)*((c:ℝ)*primeStep c)*Real.log d
    rw [hprime a ha,hprime b hb,hprime c hc]
    exact logProductLower (Real.log_pos (by exact_mod_cast hN : 1 < (N:ℝ)))
      (hlogp a har) (hlogp b hbr) (hlogp c hcr) (hlogp d hdr) (by linarith only [low,hlarge])

private lemma massBound :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range (TSw_J N), boxMass N j) ≤ (9/500:ℝ)*((N:ℝ)/3/Real.log N) := by
  classical
  obtain ⟨C,hCpos,hC⟩ := primeSumMertens
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [weightedQuartets,meshSmall,meshTiny,eventually_ge_atTop 2,
    ht.eventually_ge_atTop (1000*Real.log 4),
    ht.eventually_ge_atTop (1000*(8*C+5*chamberShift C+4))] with N hW hδ hsmall hN hlog hsize _
  let L := chamberStart N C
  let M := chamberEnd N C
  let h := chamberShift C
  let Q := quartets N L M h
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  have hnp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLM : L ≤ M/4 := by dsimp [L,M,chamberStart,chamberEnd,chamberShift]; linarith only [hCpos,hl]
  have hwidth : M-4*L ≤ (201/1000)*Real.log N := by
    dsimp [L,M,chamberStart,chamberEnd]
    change 1000*(8*C+5*chamberShift C+4) ≤ Real.log N at hsize
    linarith only [hsize]
  have hentry (e : Entry) (he : e ∈ entries N) : entryQuartet N e ∈ Q ∧
      (Real.log N)^4/314 ≤ quartetWeight (entryQuartet N e) :=
    fittedQuartet (entryFits he) hN hδ.1 hsmall hlog hC
  have H : ((entries N).card:ℝ) * ((Real.log N)^4/314) ≤
      (335/1000)*(N:ℝ)*((201/1000)*Real.log N)^3/144 := by
    calc
      _ = ∑ _e ∈ entries N, ((Real.log N)^4/314) := by simp
      _ ≤ ∑ e ∈ entries N, quartetWeight (entryQuartet N e) := sum_le_sum (fun e he => (hentry e he).2)
      _ = ∑ v ∈ (entries N).image (entryQuartet N), quartetWeight v :=
        (sum_image (entryInjective (by omega) hδ.1)).symm
      _ ≤ ∑ v ∈ Q, quartetWeight v := sum_le_sum_of_subset_of_nonneg
        (fun v hv => by obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact (hentry e he).1)
        (fun _ hv _ => quartetNonneg hv)
      _ ≤ _ := (hW L M h hLM).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hLM]) hwidth 3)
          (by positivity)) (by norm_num))
  rw [entryMass]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hl).mpr
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < (Real.log N)^3))
  nlinarith only [H,mul_nonneg hnp.le (pow_nonneg hl.le 3)]

private lemma fourthLogError (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → K*N/(Real.log N)^4 ≤ ε * scale N := by
  obtain ⟨b,hb,hden⟩ := sieveDensity_invlog_lower
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 6, ht.eventually_ge_atTop (max 1 (3*K/(ε*b)))]
    with N hN hh he
  have h1 : 1 ≤ Real.log N := (le_max_left _ _).trans hh
  have hl : 0 < Real.log N := by linarith
  have hL : 3*K ≤ Real.log N*(ε*b) := (div_le_iff₀ (mul_pos hε hb)).mp
    ((le_max_right _ _).trans hh)
  have H : 3*K ≤ (Real.log N)^2*(ε*b) := hL.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hl.le]) (mul_pos hε hb).le)
  calc
    _ ≤ ε * ((N:ℝ)/3/Real.log N * (b/Real.log N)) := by
      field_simp [hl.ne']
      linarith only [H]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hden N hN he)
      (by positivity : 0 ≤ (N:ℝ)/3/Real.log N)) hε.le

private lemma switchedUpperOfBoxMass
    (hmass : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range (TSw_J N), boxMass N j) ≤ (9/500:ℝ)*((N:ℝ)/3/Real.log N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      ((switched N).card : ℝ) ≤ (upperConstant + ε) * scale N := by
  intro ε hε
  obtain ⟨K,hK,hu⟩ := allBoxesUpper ε hε
  obtain ⟨b,hb,hden⟩ := sieveDensity_invlog_lower
  filter_upwards [hu,hmass,coveredCard,fourthLogError K (ε/2) (by positivity),
    eventually_ge_atTop 6] with N hU hM hC hE hN he
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  have hW := (div_pos hb hl).le.trans (hden N hN he)
  have hs : 0 ≤ scale N := by dsimp [scale]; positivity
  have hA := amplitudePositive
  have H := (hC he).trans ((hU he).trans (add_le_add
    (mul_le_mul_of_nonneg_right (hM he)
      (show 0 ≤ (suzukiLowerSieveAmplitude/(49/20)+ε)*sieveDensity N by positivity)) (hE he)))
  unfold upperConstant
  have heq : (9/500:ℝ)*((N:ℝ)/3/Real.log N) * ((suzukiLowerSieveAmplitude/(49/20)+ε)*sieveDensity N)
      = (9/500)*(suzukiLowerSieveAmplitude/(49/20)+ε)*scale N := by unfold scale; ring
  rw [heq] at H
  nlinarith only [H,mul_nonneg hε.le hs]

private lemma fromSwitched
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      ((switched N).card : ℝ) ≤ (upperConstant + ε) * scale N) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1000 < N → Even N →
      (((hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 4)).card : ℝ) ≤
        (1/20:ℝ) * ((hits N).card : ℝ) := by
  let f := suzukiLowerSieveAmplitude * Real.log (29/20) / (49/20)
  have hA := amplitudePositive
  have hf : 0 < f := by dsimp [f]; have := Real.log_pos (show (1:ℝ) < 29/20 by norm_num); positivity
  have hgap : 20 * upperConstant < f := by
    have hlog : 20*(9/500:ℝ) < Real.log (49/20-1) := by
      have H := Real.le_log_one_add_of_nonneg (show (0:ℝ)≤9/20 by norm_num)
      norm_num at H ⊢
      linarith
    have h := mul_lt_mul_of_pos_left hlog
      (show 0 < suzukiLowerSieveAmplitude / (49/20) by positivity)
    norm_num at h
    dsimp [upperConstant,f]
    linarith only [h]
  obtain ⟨k,hleft,hkf⟩ := exists_between (max_lt hf hgap)
  have hk := (le_max_left _ _).trans_lt hleft
  have hkU := (le_max_right _ _).trans_lt hleft
  let ε := (k/20-upperConstant)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  suffices h : ∀ᶠ N : ℕ in atTop, Even N →
      (((hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 4)).card : ℝ) ≤
        (1/20:ℝ) * ((hits N).card : ℝ) by
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp h
    exact ⟨N₀, fun N hN _ => hN₀ N hN⟩
  filter_upwards [centralLower hk hkf, hupper ε hε, squareErrorSmall ε hε] with N hl hu hs he
  have h := fourCount N
  have hh : ((((hits N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 4)).card : ℝ)) ≤
      ((switched N).card : ℝ) + ((hits N).filter (fun p => ¬ Squarefree (N-p))).card := by exact_mod_cast h
  have hup := hu he
  have hsq := hs he
  dsimp [ε] at hup hsq
  linarith only [hh, hup, hsq, hl he]

end Conjectures.Cuts.FourFactorEstimate

theorem Conjectures.Cuts.Task8d07a28158b09287eb165feb : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → Even x2 → ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x6) = (4 : ℕ)}.card ≤ (1 / 20 : ℝ) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card) := by
  exact Conjectures.Cuts.FourFactorEstimate.fromSwitched
    (Conjectures.Cuts.FourFactorEstimate.switchedUpperOfBoxMass Conjectures.Cuts.FourFactorEstimate.massBound)
