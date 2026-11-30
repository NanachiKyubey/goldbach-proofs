import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.BinaryShiftThirteen

private abbrev thinTriplePrimorial : ℕ → ℕ := primorial


section

noncomputable section
open Filter Finset
open scoped BigOperators Topology Asymptotics

namespace GoldbachFifthThinTriple

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

private lemma log145_lower : (37/100:ℝ) < Real.log (29/20:ℝ) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  let x : ℝ := 37/100
  have hn : ‖(x:ℂ)‖ = x := by
    norm_num [Complex.norm_real, Real.norm_eq_abs, x]
  have hm : ‖(x:ℂ)‖ / (((8:ℕ).succ):ℝ) ≤ 1/2 := by rw [hn]; norm_num [x]
  have h := Complex.exp_bound' (x:=(x:ℂ)) (n:=8) hm
  let A : ℝ := ∑ k ∈ Finset.range 8, x^k/(k.factorial:ℝ)
  have hf : (A:ℂ) = ∑ k ∈ Finset.range 8, (x:ℂ)^k/(k.factorial:ℂ) := by
    unfold A
    push_cast
    rfl
  rw [←hf] at h
  rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hn] at h
  have ha := (le_abs_self _).trans h
  simp only [A, x, Finset.sum_range_succ] at ha
  norm_num [Nat.factorial] at ha
  linarith only [ha]

private lemma gamma_exp_lower : (1/2:ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
  have hlog : (2/3:ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hγ : Real.eulerMascheroniConstant < Real.log 2 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans hlog
  have h := Real.exp_lt_exp.mpr (neg_lt_neg hγ)
  rwa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), ← one_div] at h

private lemma lowerFactor_gt : (9/20:ℝ) < suzukiContinuousLowerFactor (49/20) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  have hA : (3:ℝ) ≤ suzukiLowerSieveAmplitude := by
    unfold suzukiLowerSieveAmplitude
    have h : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 :=
      tsum_nonneg suzuki_oddLayer_at_three_nonneg
    linarith only [h]
  have hlog : (37/100:ℝ) < Real.log ((49:ℝ)/20-1) := by
    convert log145_lower using 2 <;> norm_num
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<49/20)).2
  have hmul := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ Real.log ((49:ℝ)/20-1))
  linarith only [hmul,hlog]

theorem quantitativeLowerDensity {K : ℝ} (hK : 2 ≤ K) :
    ∀ᶠ D : ℕ in atTop, ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / (49 / 20 : ℝ))⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / (49 / 20 : ℝ))⌉₊
      (9/20:ℝ) * suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  let s : ℝ := 49/20
  let δ := suzukiContinuousLowerFactor s - 9/20
  have hδ : 0 < δ := sub_pos.mpr lowerFactor_gt
  have hs : 0 < s := by norm_num [s]
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) hs δ hδ)
  filter_upwards [eventually_ge_atTop (max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊))] with D hD
  intro S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ s (by norm_num [s]) (hσ (D : ℝ) hDσ) hz
  have hprod := (suzukiVProduct_pos S (z : ℝ)).le
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤ _ at hmain
  change (9/20:ℝ) * suzukiVProduct S (z : ℝ) ≤ _
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left ?_ hprod).trans hmain
  dsimp only [δ,depth,z] at herror
  linarith only [herror]

noncomputable def thinTripleLevel (N : ℕ) : ℕ := ⌊(N:ℝ)^(491/1000:ℝ)⌋₊

theorem tendsto_thinTripleLevel : Tendsto thinTripleLevel atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 491/1000)).comp tendsto_natCast_atTop_atTop)

theorem thinTriple_power_lt_level :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(49/100:ℝ) < (thinTripleLevel N:ℝ) := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop (3:ℝ), eventually_ge_atTop (1:ℕ)] with N h hn
  change 3 ≤ (N : ℝ)^(1/1000:ℝ) at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hNpos : (0:ℝ) < N := by linarith
  have hbig := Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 49/100)
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^(49/100:ℝ))
  have hf := Nat.lt_floor_add_one ((N:ℝ)^(491/1000:ℝ))
  change (N:ℝ)^(491/1000:ℝ) < (thinTripleLevel N:ℝ)+1 at hf
  rw [show (491/1000:ℝ) = 49/100 + 1/1000 by norm_num, Real.rpow_add hNpos] at hf
  linarith

theorem thinTriple_prime_cutoffs :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q^5 ≤ N →
      q < ⌈(thinTripleLevel N:ℝ)^(1/(49/20:ℝ))⌉₊ ∧ q < thinTripleLevel N := by
  filter_upwards [thinTriple_power_lt_level, eventually_ge_atTop (1:ℕ)] with N hlevel hn
  intro q hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hqpow : (q:ℝ)^(5:ℝ) ≤ (N:ℝ) := by norm_cast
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

end GoldbachFifthThinTriple


noncomputable section
open Filter Finset Binary13.Products GoldbachRoughFifth
open scoped BigOperators Topology

namespace GoldbachFifthThinTriple

noncomputable def fifthCutoff (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/5:ℝ)⌋₊

theorem tendsto_fifthCutoff : Tendsto fifthCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp tendsto_natCast_atTop_atTop)

theorem le_fifthCutoff_iff (N p : ℕ) : p ≤ fifthCutoff N ↔ p^5 ≤ N := by
  rw [fifthCutoff, Nat.le_floor_iff (by positivity)]
  have hpEq : ((p:ℝ)^(5:ℕ))^(1/5:ℝ) = (p:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have hNEq : (((N:ℝ)^(1/5:ℝ))^5) = (N:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  constructor
  · intro h
    have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ p by positivity) h 5
    rw [hNEq] at hp
    exact_mod_cast hp
  · intro h
    rw [←hpEq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

theorem density_eq_Iq (N : ℕ) (he : Even N) : sieveDensity N = Iq N (fifthCutoff N) := by
  unfold sieveDensity Iq
  congr 1
  ext p
  simp only [sievingPrimes, mem_filter, mem_range, Binary13.Products.qu, le_fifthCutoff_iff]
  constructor
  · rintro ⟨hpN, hp, hpow, hd⟩
    exact ⟨⟨hpow,hp,by
      have ht := hp.two_le
      have hne : p ≠ 2 := fun h => hd (h ▸ even_iff_two_dvd.mp he)
      omega⟩,hd⟩
  · rintro ⟨⟨hpow,hp,h₂⟩,hd⟩
    have : p^1 ≤ p^5 := Nat.pow_le_pow_right (by omega : 0 < p) (by norm_num)
    exact ⟨by simpa using this.trans_lt (Nat.lt_succ_of_le hpow),hp,hpow,hd⟩

private noncomputable def largeFactorTail (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 2 < p ∧ fifthCutoff N < p)

private lemma tail_card {N : ℕ} (hN : 0 < N) : (largeFactorTail N).card ≤ 4 := by
  by_contra! hc
  let S := largeFactorTail N
  change 4 < S.card at hc
  have hlower : (fifthCutoff N + 1)^S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod fun p hp => ?_
    exact (mem_filter.mp hp).2.2
  have hu : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd hN
    ((prod_dvd_prod_of_subset S N.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N))
  have hp : (fifthCutoff N + 1)^5 ≤ N := by
    exact (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ S.card)).trans (hlower.trans hu)
  exact (Nat.not_succ_le_self _) ((le_fifthCutoff_iff _ _).2 hp)

private lemma singular_split {N : ℕ} (hN : 0 < N) :
    singular N = (∏ p ∈ (Binary13.Products.lG (fifthCutoff N)).filter (fun p => p ∣ N),
      ((p:ℝ)-1)/((p:ℝ)-2)) *
      ∏ p ∈ largeFactorTail N, ((p:ℝ)-1)/((p:ℝ)-2) := by
  unfold singular
  let S := N.primeFactors.filter (fun p => 2 < p)
  have hsmall : S.filter (fun p => p ≤ fifthCutoff N) =
      (Binary13.Products.lG (fifthCutoff N)).filter (fun p => p ∣ N) := by
    ext p
    simp only [S,mem_filter,Binary13.Products.qu,Nat.mem_primeFactors]
    have hn : N ≠ 0 := Nat.ne_of_gt hN
    tauto
  have hlarge : S.filter (fun p => ¬ p ≤ fifthCutoff N) = largeFactorTail N := by
    ext p
    simp only [S,largeFactorTail,mem_filter,not_le]
    tauto
  rw [←hsmall,←hlarge,Finset.prod_filter_mul_prod_filter_not]

private theorem tail_eventually_le : ∀ᶠ N : ℕ in atTop,
    (∏ p ∈ largeFactorTail N, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ 50/49 := by
  filter_upwards [tendsto_fifthCutoff.eventually (eventually_ge_atTop 1001),
    eventually_gt_atTop (0:ℕ)] with N hcap hN
  let S := largeFactorTail N
  have hlocal p (hp : p ∈ S) : ((p:ℝ)-1)/((p:ℝ)-2) ≤ 1001/1000 := by
    have hn : 1002 ≤ p := le_trans (by omega : 1002 ≤ fifthCutoff N + 1) (mem_filter.mp hp).2.2
    have hr : (1002:ℝ) ≤ p := by exact_mod_cast hn
    apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-2)).2
    nlinarith only [hr]
  calc
    _ ≤ ∏ p ∈ S, (1001/1000:ℝ) := by
      apply prod_le_prod₀ (fun p hp => ?_) hlocal
      have hpos : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
      exact div_nonneg (by linarith) (by linarith)
    _ = (1001/1000:ℝ)^S.card := Finset.prod_const _
    _ ≤ (1001/1000:ℝ)^4 := pow_le_pow_right₀ (by norm_num) (tail_card hN)
    _ ≤ _ := by norm_num

theorem density_log_eventually_ge : ∀ᶠ N : ℕ in atTop, Even N →
    (49/10:ℝ) * dO * singular N ≤ sieveDensity N * Real.log N := by
  have hlog : (2/3:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hγ : Real.eulerMascheroniConstant < Real.log 2 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans hlog
  have hhalf : (1/2:ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hγ)
    rwa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), ← one_div] at h
  have hlim : dO < 2*dO*Real.exp (-Real.eulerMascheroniConstant) := by
    have h := mul_pos qQ (sub_pos.mpr hhalf)
    nlinarith only [h]
  filter_upwards [(aDu.comp tendsto_fifthCutoff).eventually_const_lt hlim,
    tail_eventually_le,tendsto_fifthCutoff.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2:ℕ)] with N hD htail hcap hN he
  let t := fifthCutoff N
  let U := (Binary13.Products.lG t).filter (fun p => p ∣ N)
  let P := ∏ p ∈ U, ((p:ℝ)-1)/((p:ℝ)-2)
  let R := ∏ p ∈ largeFactorTail N, ((p:ℝ)-1)/((p:ℝ)-2)
  have hs : singular N = P*R := singular_split (by omega)
  have hP : 0 ≤ P := by
    apply prod_nonneg
    intro p hp
    have hp₂ : (2:ℝ) < p := by exact_mod_cast (qu.mp (mem_filter.mp hp).1).2.2
    exact div_nonneg (by linarith) (by linarith)
  have hz : (t:ℝ) ≤ (N:ℝ)^(1/5:ℝ) := Nat.floor_le (by positivity)
  have hz' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hl := Real.log_le_log hz' hz
  rw [Real.log_rpow (by positivity : 0 < (N:ℝ))] at hl
  have hLQ : LQ t * Real.log t ≤ LQ t * (Real.log N/5) :=
    mul_le_mul_of_nonneg_left (by linarith) (aQC _).le
  change dO < LQ t * Real.log t at hD
  have hstrong : 5*dO ≤ LQ t * Real.log N := by nlinarith only [hLQ,hD]
  rw [density_eq_Iq N he,aRI,hs]
  change (49/10:ℝ)*dO*(P*R) ≤ (LQ t*P)*Real.log N
  have h1 := mul_le_mul_of_nonneg_right hstrong hP
  have h2 := mul_le_mul_of_nonneg_left htail
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 49/10) qQ.le) hP)
  nlinarith only [h1,h2]

end GoldbachFifthThinTriple


noncomputable section
open Filter Finset OAI.LargePrimeGaps GoldbachRoughFifth
open scoped Topology Asymptotics BigOperators

namespace GoldbachFifthThinTriple

theorem thinTriplePrimePower_cost (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(491/1000 : ℝ) →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (show 0 < (9/1000 : ℝ) by norm_num)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (9/1000 : ℝ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have h20 : (491/1000 : ℝ) + 1/2 + 9/1000 = 1 := by norm_num
  calc
    _ ≤ ((N : ℝ)^(491/1000 : ℝ)) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^(491/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^(491/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(9/1000 : ℝ)) := by
      gcongr
    _ = ε * (((N : ℝ)^(491/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(9/1000 : ℝ)) := by ring
    _ = ε * N := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, h20, Real.rpow_one]

private theorem thinTripleBV_cutoff_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, N ≤ 4*x →
      (N : ℝ)^(491/1000 : ℝ) ≤ (x : ℝ)^(99/200 : ℝ) := by
  have h := ((tendsto_rpow_atTop (show 0 < (1/250 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((4 : ℝ)^(491/1000 : ℝ))
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  intro N hN
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  change (4 : ℝ)^((491:ℝ)/1000) ≤ (x : ℝ)^(1/250 : ℝ) at hx
  calc
    (N : ℝ)^(491/1000 : ℝ) ≤ (4*(x : ℝ))^(491/1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
    _ = (4 : ℝ)^(491/1000 : ℝ) * (x : ℝ)^(491/1000 : ℝ) := Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ (x : ℝ)^(1/250 : ℝ) * (x : ℝ)^(491/1000 : ℝ) := by gcongr
    _ = (x : ℝ)^(99/200 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num

private theorem thinTripleBV_log_compare {x N : ℕ} (hx : 4 ≤ x) (hN : N ≤ 4*x) (hNgt : 1 < N)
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

private theorem thinTripleBV_prefix_bound {x N D P : ℕ} (hcop : N.Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^(99/200 : ℝ)) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - ((x : ℝ)/d.totient)|) ≤
    ∑ d ∈ Icc 1 ⌊(x : ℝ)^(99/200 : ℝ)⌋₊, (endpointError x d : ℝ) := by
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
        have hrec : d.gcd N = (Nat.mod N d).gcd d := Nat.gcd_rec d N
        rwa [← hrec, Nat.gcd_comm]
      exact endpointClassError_le x (Nat.mod_lt N hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

theorem thinTripleCentralPrimeDistribution (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ)^(491/1000 : ℝ) → N.Coprime P →
      let u := (2*N-1)/3
      let l := N/3
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight l u d N - ((u : ℝ) - l)/d.totient|) ≤
          C*N/(Real.log N)^A := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (99/200) A (by norm_num) hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and thinTripleBV_cutoff_eventually)
  refine ⟨2*M*2^A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3*T + 20), thinTriplePrimePower_cost A 1 zero_lt_one]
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
    apply (thinTripleBV_prefix_bound hcop (hD.trans (hc N hNx))).trans
    apply hb.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hM.le)
      (thinTripleBV_log_compare h4x hNx (by omega) A hA) (Real.rpow_nonneg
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

end GoldbachFifthThinTriple


namespace GoldbachFifthThinTriple

open Filter Finset GoldbachRoughFifth Binary13.Products
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open scoped BigOperators Topology Asymptotics

private lemma thinTriple_mass_lower (N : ℕ) (hN : 300 ≤ N) (he : Even N) :
    (33/100:ℝ)*(N:ℝ) ≤ (centralSieve N he).totalMass := by
  have hn : 33*N + 100*(N/3) ≤ 100*((2*N-1)/3) := by omega
  have hr : 33*(N:ℝ) + 100*((N/3:ℕ):ℝ) ≤ 100*(((2*N-1)/3:ℕ):ℝ) := by
    exact_mod_cast hn
  change (33/100:ℝ)*(N:ℝ) ≤ (((2*N-1)/3:ℕ):ℝ) - ((N/3:ℕ):ℝ)
  linarith only [hr]

private lemma thinTriple_sifted_le_hits (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (centralSieve N he).siftedSum ≤ ((hits N).card:ℝ)*Real.log N := by
  rw [centralSieve_siftedSum N hN he]
  change (∑ p ∈ hits N, Real.log (p:ℝ)) ≤ _
  calc
    _ ≤ ∑ _p ∈ hits N, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp

theorem thinTripleCentral_lower : ∀ᶠ N : ℕ in atTop, Even N →
    (18/25:ℝ) * dO * singular N * (N:ℝ) / Real.log (N:ℝ)^2 ≤ (hits N).card := by
  obtain ⟨K,hK,hlocal⟩ := GoldbachRoughFifth.short_interval_product_input
  obtain ⟨C,hC,hBV⟩ := thinTripleCentralPrimeDistribution 2 (by norm_num)
  have hError := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1000*C/(7*dO))
  filter_upwards [tendsto_thinTripleLevel.eventually (quantitativeLowerDensity hK),
    thinTriple_prime_cutoffs,density_log_eventually_ge,hBV,hError,eventually_ge_atTop (300:ℕ)]
    with N hQuant hcut hDensity hBV hError hN he
  let D := thinTripleLevel N
  let z : ℕ := ⌈(D:ℝ)^(1/(49/20:ℝ))⌉₊
  let P := GoldbachRoughFifth.primorial N
  let S := centralSieve N he
  let ℓ := Real.log (N:ℝ)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hd : 0 < dO := qQ
  have hs : 0 ≤ singular N := (Qy N).le
  have hpow (p) (hp : p ∈ P.primeFactors) : p^5 ≤ N := by
    have hh : p ∈ (GoldbachRoughFifth.primorial N).primeFactors := hp
    rw [primorial_factors] at hh
    exact (mem_filter.mp hh).2.2.1
  have hpf (p) (hp : p ∈ P.primeFactors) := hcut p (hpow p hp)
  have hz : 2 ≤ z := le_of_lt (hcut 2 (by norm_num; omega)).1
  have hmain := hQuant S (hlocal N he) hz
  obtain ⟨hprod,htab⟩ := local_sieve_table N he D z (fun p hp => (hpf p hp).1)
  change (9/20:ℝ) * suzukiVProduct S (z:ℝ) ≤
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hmain
  rw [show S = centralSieve N he from rfl, hprod, ← htab] at hmain
  have hFin := finite_lower_for_central N (by omega) he D (fun p hp => (hpf p hp).2) hmain
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  have hrem := hBV D P (Nat.floor_le (by positivity)) (primorial_coprime N).symm
  have hSum : (∑ d ∈ G, |S.rem d|) ≤ C*(N:ℝ)/ℓ^2 := by
    convert hrem using 1
    · apply sum_congr rfl
      intro d hd'
      rw [show S = centralSieve N he from rfl,
        centralSieve_rem_bv (by omega) he d]
    · norm_num [ℓ, Real.rpow_two]
  have hError' : C/ℓ ≤ (7/1000:ℝ) * dO := by
    change 1000*C/(7*dO) ≤ ℓ at hError
    have h := (div_le_iff₀ (by positivity : 0 < 7*dO)).mp hError
    apply (div_le_iff₀ hℓ).2
    nlinarith only [h]
  have hDen : (49/10:ℝ)*dO*singular N/ℓ ≤ sieveDensity N :=
    (div_le_iff₀ hℓ).2 (hDensity he)
  have hMass := thinTriple_mass_lower N hN he
  have hm0 : 0≤(33/100:ℝ)*(N:ℝ) := by positivity
  have hd0 : 0≤(49/10:ℝ)*dO*singular N/ℓ := by positivity
  have hW := (mul_le_mul_of_nonneg_left (mul_le_mul hMass hDen hd0 (hm0.trans hMass))
    (by norm_num : (0:ℝ)≤9/20))
  have hErr : C*(N:ℝ)/ℓ^2 ≤ (7/1000:ℝ)*dO*singular N*(N:ℝ)/ℓ := by
    have ha := mul_le_mul_of_nonneg_right hError' (by positivity : 0≤(N:ℝ)/ℓ)
    have hb := mul_le_mul_of_nonneg_right (P7 N) (by positivity : 0≤(7/1000:ℝ)*dO*((N:ℝ)/ℓ))
    calc
      _ = (C/ℓ)*((N:ℝ)/ℓ) := by ring
      _ ≤ (7/1000:ℝ)*dO*((N:ℝ)/ℓ) := ha
      _ ≤ _ := by convert hb using 1 <;> ring
  have hBound := thinTriple_sifted_le_hits N (by omega) he
  change (9/20:ℝ) * S.totalMass * sieveDensity N - (∑ d ∈ G, |S.rem d|) ≤ S.siftedSum at hFin
  change S.siftedSum ≤ ((hits N).card:ℝ)*ℓ at hBound
  let B := dO*singular N*(N:ℝ)/ℓ
  have h0 : 0 ≤ B := by dsimp [B]; positivity
  have hW' : (72765/100000:ℝ)*B ≤ (9/20:ℝ)*S.totalMass*sieveDensity N := by
    simp only [mul_assoc, S] at hW ⊢
    convert hW using 1 <;> dsimp [B] <;> ring
  have hErr' : (∑ d ∈ G, |S.rem d|) ≤ (7/1000:ℝ)*B := by
    apply hSum.trans
    convert hErr using 1
    dsimp [B]
    ring
  have hcalc : (18/25:ℝ)*dO*singular N*(N:ℝ)/ℓ ≤ ((hits N).card:ℝ)*ℓ := by
    have hfirst : (18/25:ℝ)*B ≤ (72765/100000:ℝ)*B-(7/1000:ℝ)*B := by
      linarith only [h0]
    have h := hfirst.trans ((sub_le_sub hW' hErr').trans (hFin.trans hBound))
    convert h using 1
    dsimp [B]
    ring
  apply (div_le_iff₀ (pow_pos hℓ 2)).2
  have hh := (div_le_iff₀ hℓ).mp hcalc
  convert hh using 1 <;> ring

end GoldbachFifthThinTriple

end

noncomputable section
open Filter Finset
open scoped BigOperators Topology Asymptotics

section
namespace GoldbachFifthThinTriple


open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

private noncomputable def primeBand (X : ℕ) (a b : ℝ) : Finset ℕ :=
  primesUpTo ⌊(X:ℝ)^b⌋₊ \ primesUpTo ⌊(X:ℝ)^a⌋₊

private lemma mem_primeBand {X q : ℕ} {a b : ℝ} :
    q ∈ primeBand X a b ↔ q.Prime ∧ (X:ℝ)^a < (q:ℝ) ∧ (q:ℝ) ≤ (X:ℝ)^b := by
  have hl : (0:ℝ)≤(X:ℝ)^a := Real.rpow_nonneg (by positivity) _
  have hu : (0:ℝ)≤(X:ℝ)^b := Real.rpow_nonneg (by positivity) _
  show q ∈ primesUpTo ⌊(X:ℝ)^b⌋₊ \ primesUpTo ⌊(X:ℝ)^a⌋₊ ↔ _
  rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo,
    Nat.le_floor_iff hl,Nat.le_floor_iff hu]
  constructor
  · rintro ⟨⟨hp,hu⟩,hm⟩
    exact ⟨hp,lt_of_not_ge (fun h => hm ⟨hp,h⟩),hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hp,hu⟩,fun h => (not_le_of_gt hl) h.2⟩

private theorem primeBand_eventually_le {a b δ : ℝ} (ha : 0 < a) (hab : a≤b) (hδ : 0<δ) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ primeBand X a b, 1/(q:ℝ)) ≤ (b-a)/a+δ := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hb : 0<b := ha.trans_le hab
  have h1 := ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  have h2 := ((tendsto_rpow_atTop hb).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  have h3 := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*C/(a*δ))
  filter_upwards [h1,h2,h3,eventually_ge_atTop (2:ℕ)] with X h1 h2 h3 hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (by omega : 0 < X)
  have hXOne : (1:ℝ)≤X := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hlogA : Real.log ((X:ℝ)^a) = a * Real.log X := Real.log_rpow hXpos a
  have hlogB : Real.log ((X:ℝ)^b) = b * Real.log X := Real.log_rpow hXpos b
  have hhin : primesUpTo ⌊(X:ℝ)^a⌋₊ ⊆ primesUpTo ⌊(X:ℝ)^b⌋₊ := by
    intro q hq
    obtain ⟨hp,hq⟩ := mem_primesUpTo.mp hq
    exact mem_primesUpTo.mpr ⟨hp,hq.trans
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXOne hab))⟩
  have herrA : C/Real.log ((X:ℝ)^a) ≤ δ/2 := by
    rw [hlogA]
    apply (div_le_iff₀ (mul_pos ha hlog)).2
    change 2*C/(a*δ) ≤ Real.log (X:ℝ) at h3
    have h := (div_le_iff₀ (mul_pos ha hδ)).mp h3
    nlinarith only [h]
  have herrB : C/Real.log ((X:ℝ)^b) ≤ δ/2 := by
    refine (div_le_div_of_nonneg_left hC.le (by rw [hlogA]; positivity) ?_).trans herrA
    rw [hlogA,hlogB]
    gcongr
  have hre := hM ((X:ℝ)^b) h2
  have hle := hM ((X:ℝ)^a) h1
  have hl := ((abs_le.mp hle).1.trans' (neg_le_neg herrA))
  have hu := (abs_le.mp hre).2.trans herrB
  have hsub : Real.log (Real.log ((X:ℝ)^b)) - Real.log (Real.log ((X:ℝ)^a)) ≤ (b-a)/a := by
    rw [hlogA,hlogB,Real.log_mul hb.ne' hlog.ne',Real.log_mul ha.ne' hlog.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    calc
      _ ≤ b/a-1 := by linarith only [h]
      _ = _ := by field_simp [ha.ne']
  unfold primeBand
  rw [Finset.sum_sdiff_eq_sub hhin]
  change primeReciprocalSum ⌊(X:ℝ)^b⌋₊ - primeReciprocalSum ⌊(X:ℝ)^a⌋₊ ≤ _
  linarith only [hl,hu,hsub]

noncomputable def thinTriplePairFactors (N : ℕ) : Finset (ℕ×ℕ) :=
  ((primesUpTo N).product (primesUpTo N)).filter fun a =>
    N < a.1^5 ∧ a.1 < a.2 ∧ (a.1*a.2)^12 ≤ N^5

private noncomputable def boxLo (i : Fin 8) : ℝ := (192+(i:ℝ))/960

private noncomputable def pairBox (N : ℕ) (i : Fin 8) : Finset (ℕ×ℕ) :=
  (primeBand N (boxLo i) (boxLo i+1/960)).product
    (primeBand N (boxLo i) (5/12-boxLo i))

private theorem pairBox_cover {N : ℕ} (hN : 1≤N) :
    thinTriplePairFactors N ⊆ Finset.univ.biUnion (pairBox N) := by
  rintro ⟨p,q⟩ h
  obtain ⟨⟨hp,hq⟩,h5,hord,hprod⟩ := mem_filter.mp h |>.imp_left (fun h => mem_product.mp h)
  have hpP := (mem_primesUpTo.mp hp).1
  have hqP := (mem_primesUpTo.mp hq).1
  have hN₀ : (0:ℝ)≤N := by positivity
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hXpos : (0:ℝ)<N := by linarith
  have hP1 : (N:ℝ)^(1/5:ℝ)<(p:ℝ) := by
    have h5' : (N:ℝ) < (p:ℝ)^(5:ℝ) := by norm_cast
    have h := Real.rpow_lt_rpow hN₀ h5' (by norm_num : (0:ℝ)<1/5)
    rwa [←Real.rpow_mul (by positivity : (0:ℝ)≤p),show (5:ℝ)*(1/5)=1 by norm_num,
      Real.rpow_one] at h
  have hprod' : (p:ℝ)*(q:ℝ) ≤ (N:ℝ)^(5/12:ℝ) := by
    have h12' : ((p:ℝ)*(q:ℝ))^(12:ℝ) ≤ (N:ℝ)^(5:ℝ) := by norm_cast
    have h := Real.rpow_le_rpow (by positivity) h12' (by norm_num : (0:ℝ)≤1/12)
    rw [←Real.rpow_mul (by positivity : (0:ℝ)≤(p:ℝ)*q),
      ←Real.rpow_mul hN₀,show (12:ℝ)*(1/12)=1 by norm_num,Real.rpow_one] at h
    simpa only [show (5:ℝ)*(1/12)=5/12 by norm_num] using h
  have hpSq : (p:ℝ)^2 ≤ (N:ℝ)^(5/12:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hord.le : (p:ℝ) ≤ q) (by positivity : (0:ℝ)≤p)
    linarith only [h,hprod']
  have hpLimit : (p:ℝ) ≤ (N:ℝ)^(5/24:ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity) hpSq (by norm_num : (0:ℝ)≤1/2)
    rw [← Real.rpow_natCast, ←Real.rpow_mul (by positivity : (0:ℝ)≤p),
      ←Real.rpow_mul hN₀] at hh
    norm_num at hh ⊢
    exact hh
  have assign (i : Fin 8) (hl : (N:ℝ)^(boxLo i)<(p:ℝ))
      (hu : (p:ℝ) ≤ (N:ℝ)^(boxLo i+1/960)) :
      (p,q) ∈ Finset.univ.biUnion (pairBox N) := by
    have hqLo : (N:ℝ)^(boxLo i)<(q:ℝ) := hl.trans (by exact_mod_cast hord)
    have hden : 0<(N:ℝ)^(boxLo i) := Real.rpow_pos_of_pos hXpos _
    have hqHi : (q:ℝ) ≤ (N:ℝ)^(5/12-boxLo i) := by
      have h := (mul_le_mul_of_nonneg_right hl.le (by positivity : 0≤(q:ℝ))).trans hprod'
      apply le_of_mul_le_mul_left _ hden
      rw [←(Real.rpow_add hXpos),show boxLo i+(5/12-boxLo i) = (5/12:ℝ) by ring]
      exact h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
      ⟨mem_primeBand.mpr ⟨hpP,hl,hu⟩,mem_primeBand.mpr ⟨hqP,hqLo,hqHi⟩⟩⟩
  by_cases hBound0 : (p:ℝ)≤(N:ℝ)^(193/960:ℝ)
  · refine assign (0:Fin 8) ?_ ?_
    · rw [show boxLo (0:Fin 8) = (192/960:ℝ) by norm_num [boxLo]]
      convert hP1 using 2 <;> norm_num
    · rw [show boxLo (0:Fin 8)+1/960 = (193/960:ℝ) by norm_num [boxLo]]
      exact hBound0
  by_cases hBound1 : (p:ℝ)≤(N:ℝ)^(194/960:ℝ)
  · refine assign (1:Fin 8) ?_ ?_
    · rw [show boxLo (1:Fin 8) = (193/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound0
    · rw [show boxLo (1:Fin 8)+1/960 = (194/960:ℝ) by norm_num [boxLo]]
      exact hBound1
  by_cases hBound2 : (p:ℝ)≤(N:ℝ)^(195/960:ℝ)
  · refine assign (2:Fin 8) ?_ ?_
    · rw [show boxLo (2:Fin 8) = (194/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound1
    · rw [show boxLo (2:Fin 8)+1/960 = (195/960:ℝ) by norm_num [boxLo]]
      exact hBound2
  by_cases hBound3 : (p:ℝ)≤(N:ℝ)^(196/960:ℝ)
  · refine assign (3:Fin 8) ?_ ?_
    · rw [show boxLo (3:Fin 8) = (195/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound2
    · rw [show boxLo (3:Fin 8)+1/960 = (196/960:ℝ) by norm_num [boxLo]]
      exact hBound3
  by_cases hBound4 : (p:ℝ)≤(N:ℝ)^(197/960:ℝ)
  · refine assign (4:Fin 8) ?_ ?_
    · rw [show boxLo (4:Fin 8) = (196/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound3
    · rw [show boxLo (4:Fin 8)+1/960 = (197/960:ℝ) by norm_num [boxLo]]
      exact hBound4
  by_cases hBound5 : (p:ℝ)≤(N:ℝ)^(198/960:ℝ)
  · refine assign (5:Fin 8) ?_ ?_
    · rw [show boxLo (5:Fin 8) = (197/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound4
    · rw [show boxLo (5:Fin 8)+1/960 = (198/960:ℝ) by norm_num [boxLo]]
      exact hBound5
  by_cases hBound6 : (p:ℝ)≤(N:ℝ)^(199/960:ℝ)
  · refine assign (6:Fin 8) ?_ ?_
    · rw [show boxLo (6:Fin 8) = (198/960:ℝ) by norm_num [boxLo]]
      exact lt_of_not_ge hBound5
    · rw [show boxLo (6:Fin 8)+1/960 = (199/960:ℝ) by norm_num [boxLo]]
      exact hBound6
  refine assign (7:Fin 8) ?_ ?_
  · rw [show boxLo (7:Fin 8) = (199/960:ℝ) by norm_num [boxLo]]
    exact lt_of_not_ge hBound6
  · rw [show boxLo (7:Fin 8)+1/960 = (200/960:ℝ) by norm_num [boxLo]]
    convert hpLimit using 2 <;> norm_num

theorem thinTriple_reciprocal_le : ∀ᶠ N : ℕ in atTop,
    (∑ a ∈ thinTriplePairFactors N, 1/((a.1:ℝ)*a.2)) ≤ 197/100000 := by
  let δ : ℝ := 1/1000000
  have hlo (i : Fin 8) : (1/5:ℝ)≤boxLo i := by
    have hi : (0:ℝ)≤(i.val:ℝ) := by positivity
    dsimp [boxLo]
    linarith
  have hhi (i : Fin 8) : boxLo i ≤ (5/24:ℝ) := by
    have hi : (i.val:ℝ)≤8 := by exact_mod_cast i.isLt.le
    dsimp [boxLo]
    linarith
  have hA := Filter.eventually_all.2 (fun i : Fin 8 =>
    primeBand_eventually_le (a := boxLo i) (b := boxLo i+1/960) (δ := δ)
      (by linarith [hlo i]) (by linarith) (by norm_num [δ]))
  have hB := Filter.eventually_all.2 (fun i : Fin 8 =>
    primeBand_eventually_le (a := boxLo i) (b := 5/12-boxLo i) (δ := δ)
      (by linarith [hlo i]) (by linarith [hhi i]) (by norm_num [δ]))
  filter_upwards [hA,hB,eventually_ge_atTop 1] with N hA hB hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hDisjAux (i j : Fin 8) (hij : i<j) : Disjoint (pairBox N i) (pairBox N j) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have ha := (mem_primeBand.mp (mem_product.mp hp).1).2.2
    have hb := (mem_primeBand.mp (mem_product.mp hq).1).2.1
    have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
    have hExp : boxLo i+1/960 ≤ boxLo j := by
      dsimp [boxLo]
      linarith
    exact (not_lt_of_ge (ha.trans (Real.rpow_le_rpow_of_exponent_le hN' hExp))) hb
  have hDisjoint : (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint (pairBox N) := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hDisjAux i j h
    · exact (hDisjAux j i h).symm
  have hBox (i : Fin 8) :
      (∑ a ∈ pairBox N i, 1/((a.1:ℝ)*a.2)) ≤ (1/192+δ)*((8-(i:ℝ))/96+δ) := by
    have hA' : (∑ q ∈ primeBand N (boxLo i) (boxLo i+1/960), 1/(q:ℝ)) ≤ 1/192+δ := by
      refine (hA i).trans ?_
      apply fun h => add_le_add_left h δ
      apply (div_le_iff₀ (by linarith [hlo i])).2
      linarith only [hlo i]
    have hB' : (∑ q ∈ primeBand N (boxLo i) (5/12-boxLo i), 1/(q:ℝ)) ≤ (8-(i:ℝ))/96+δ := by
      refine (hB i).trans ?_
      apply fun h => add_le_add_left h δ
      have h0 : 0 ≤ (8-(i:ℝ))/96 := by
        have hreal : (i.val:ℝ)≤8 := by exact_mod_cast i.isLt.le
        linarith
      apply (div_le_iff₀ (by linarith [hlo i])).2
      have hh := mul_le_mul_of_nonneg_left (hlo i) h0
      dsimp [boxLo] at hh ⊢
      nlinarith only [hh]
    unfold pairBox
    simp_rw [one_div, mul_inv]
    change (∑ x ∈ (primeBand N (boxLo i) (boxLo i+960⁻¹) ×ˢ
        primeBand N (boxLo i) (5/12-boxLo i)), (x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹) ≤ _
    rw [Finset.sum_product]
    simp only [Prod.fst, Prod.snd]
    rw [←Finset.sum_mul_sum]
    simp_rw [←one_div]
    exact mul_le_mul hA' hB' (sum_nonneg (by intros; positivity)) (by norm_num [δ])
  calc
    _ ≤ ∑ a ∈ Finset.univ.biUnion (pairBox N), 1/((a.1:ℝ)*a.2) :=
      sum_le_sum_of_subset_of_nonneg (pairBox_cover hN) (by intros; positivity)
    _ = ∑ i : Fin 8, ∑ a ∈ pairBox N i, 1/((a.1:ℝ)*a.2) := sum_biUnion hDisjoint
    _ ≤ ∑ i : Fin 8, (1/192+δ)*((8-(i:ℝ))/96+δ) := sum_le_sum (fun i _ => hBox i)
    _ ≤ _ := by norm_num [δ,Fin.sum_univ_succ]


end GoldbachFifthThinTriple
end
section
namespace GoldbachFifthThinTriple

open GoldbachRoughFifth Binary13.Products
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

private def thinTripleFilter (N p : ℕ) : Prop :=
  let m := N-p
  let q₁ := m.minFac
  let q₂ := (m/q₁).minFac
  let q₃ := m/q₁/q₂
  q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₁<q₂ ∧ q₂<q₃ ∧ q₁*q₂*q₃=m ∧ (q₁*q₂)^12≤N^5

private instance (N p : ℕ) : Decidable (thinTripleFilter N p) := by
  unfold thinTripleFilter
  infer_instance

private def thinTripleTargets (N : ℕ) : Finset ℕ := (hits N).filter (thinTripleFilter N)

private def thinTripleFiber (N d : ℕ) : Finset ℕ := (range (N+1)).filter (fun q =>
  q.Prime ∧ (N-d*q).Prime ∧ N < 3*(d*q) ∧ 3*(d*q)<2*N)

private def thinTripleCodes (N : ℕ) : Finset ((ℕ×ℕ)×ℕ) :=
  (thinTriplePairFactors N).biUnion fun a => (thinTripleFiber N (a.1*a.2)).image (fun q => (a,q))

private theorem thinTriple_count_le (N : ℕ) :
    (thinTripleTargets N).card ≤ ∑ a∈thinTriplePairFactors N,(thinTripleFiber N (a.1*a.2)).card := by
  classical
  let φ : ℕ → (ℕ×ℕ)×ℕ := fun p =>
    let m := N-p
    let q₁ := m.minFac
    let q₂ := (m/q₁).minFac
    ((q₁,q₂),m/q₁/q₂)
  have hF (p : ℕ) (hp : p∈thinTripleTargets N) :
      p<N ∧ p.Prime ∧ N<3*p ∧ 3*p<2*N ∧
        (φ p).1.1.Prime ∧ (φ p).1.2.Prime ∧ (φ p).2.Prime ∧
        (φ p).1.1<(φ p).1.2 ∧ (φ p).1.2<(φ p).2 ∧ (φ p).1.1*(φ p).1.2*(φ p).2=N-p ∧
        N<((φ p).1.1)^5 ∧ ((φ p).1.1*(φ p).1.2)^12≤N^5 := by
    obtain ⟨hmem,hF⟩ := mem_filter.mp hp
    obtain ⟨hr,hp,hlo,hhi,_,hrough⟩ := mem_filter.mp hmem
    obtain ⟨hq₁,hq₂,hq₃,hord,hord₂,hfact,hthin⟩ := hF
    exact ⟨mem_range.mp hr,hp,hlo,hhi,hq₁,hq₂,hq₃,hord,hord₂,hfact,hrough,hthin⟩
  have hφ (p : ℕ) (hp : p∈thinTripleTargets N) : φ p∈thinTripleCodes N := by
    obtain ⟨hpN,hpP,hlo,hhi,h1,h2,h3,h12,h23,hfact,hrough,hthin⟩ := hF p hp
    have hN : (φ p).1.1*(φ p).1.2*(φ p).2≤N := hfact.trans_le (Nat.sub_le ..)
    have hq₃N : (φ p).2≤N := (Nat.le_mul_of_pos_left _ (Nat.mul_pos h1.pos h2.pos)).trans hN
    have hpEq : N-(φ p).1.1*(φ p).1.2*(φ p).2=p := by rw [hfact]; omega
    have ha : (φ p).1 ∈ thinTriplePairFactors N := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨?_,?_⟩,hrough,h12,hthin⟩
      · exact mem_primesUpTo.mpr ⟨h1,h12.le.trans (h23.le.trans hq₃N)⟩
      · exact mem_primesUpTo.mpr ⟨h2,h23.le.trans hq₃N⟩
    have hb : (φ p).2 ∈ thinTripleFiber N ((φ p).1.1*(φ p).1.2) := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hq₃N),h3,?_,?_,?_⟩
      · rwa [hpEq]
      · rw [hfact]
        omega
      · rw [hfact]
        omega
    exact mem_biUnion.mpr ⟨(φ p).1,ha,mem_image.mpr ⟨(φ p).2,hb,rfl⟩⟩
  have hinj : Set.InjOn φ ↑(thinTripleTargets N) := by
    intro p hp q hq hφ
    have h := (hF p hp).2.2.2.2.2.2.2.2.2.1
    have h' := (hF q hq).2.2.2.2.2.2.2.2.2.1
    rw [hφ] at h
    have hpN := (hF p hp).1
    have hqN := (hF q hq).1
    omega
  have hCard := Finset.card_le_card (image_subset_iff.mpr hφ : (thinTripleTargets N).image φ ⊆ thinTripleCodes N)
  rw [card_image_of_injOn hinj] at hCard
  apply hCard.trans
  unfold thinTripleCodes
  apply (Finset.card_biUnion_le).trans_eq
  apply sum_congr rfl
  intro a _
  exact card_image_of_injective _ (fun b c h => congrArg Prod.snd h)

private theorem thinTriple_final_from_fibers
    (hFiber : ∀ᶠ N : ℕ in atTop, Even N → ∀ a ∈ thinTriplePairFactors N,
      ((thinTripleFiber N (a.1*a.2)).card:ℝ) ≤
          (18:ℝ)*dO*singular N*(N:ℝ)/Real.log (N:ℝ)^2 / ((a.1:ℝ)*a.2)) :
    ∀ᶠ N : ℕ in atTop, Even N → ((thinTripleTargets N).card:ℝ) ≤ (1/20:ℝ)*(hits N).card := by
  filter_upwards [hFiber,thinTripleCentral_lower,thinTriple_reciprocal_le,eventually_ge_atTop (2:ℕ)]
    with N hF hL hR hN he
  let C := dO*singular N*(N:ℝ)/Real.log (N:ℝ)^2
  have hC : 0≤C := by
    have hd := qQ.le
    have hs := (Qy N).le
    dsimp [C]
    positivity
  have hF' (a) (ha : a∈thinTriplePairFactors N) :
      ((thinTripleFiber N (a.1*a.2)).card:ℝ) ≤ (18*C)*(1/((a.1:ℝ)*a.2)) := by
    refine (hF he a ha).trans_eq ?_
    dsimp [C]
    ring
  have hL' : (18/25:ℝ)*C≤(hits N).card := by
    convert hL he using 1
    dsimp [C]
    ring
  calc
    _ ≤ ∑ a∈thinTriplePairFactors N,((thinTripleFiber N (a.1*a.2)).card:ℝ) := by
      exact_mod_cast thinTriple_count_le N
    _ ≤ ∑ a∈thinTriplePairFactors N,(18*C)*(1/((a.1:ℝ)*a.2)) := sum_le_sum hF'
    _ ≤ (18*C)*(197/100000) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ (1/20)*((18/25)*C) := by nlinarith only [hC]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by norm_num)


end GoldbachFifthThinTriple
end
section
namespace GoldbachFifthThinTriple
open Conjectures.Goldbach.ShiftPairSieve.Foundation OAI.Problem337



private def TwistedRoot (N d q : ℕ) :=
  {x : ZMod q // x * ((N : ZMod q) - (d : ZMod q) * x) = 0}

private noncomputable def twistedRootCount (N d q : ℕ) : ℕ :=
  Nat.card (TwistedRoot N d q)

private theorem twistedRootCount_mul (N d a b : ℕ) (hab : a.Coprime b) :
    twistedRootCount N d (a*b) = twistedRootCount N d a * twistedRootCount N d b := by
  let e := ZMod.chineseRemainder hab
  have he : TwistedRoot N d (a*b) ≃ TwistedRoot N d a × TwistedRoot N d b := by
    apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro x
    change x * ((N : ZMod (a*b)) - d*x) = 0 ↔
      (e x).1 * ((N : ZMod a) - d*(e x).1) = 0 ∧
      (e x).2 * ((N : ZMod b) - d*(e x).2) = 0
    have h := e.injective.eq_iff (a := x * ((N : ZMod (a*b)) - d*x)) (b := 0)
    simpa only [map_mul,map_sub,map_natCast,map_zero,Prod.mk_zero_zero,Prod.mul_def,
      Prod.sub_def,Prod.fst_natCast,Prod.snd_natCast,Prod.mk.injEq,Prod.ext_iff,
      Prod.fst_zero,Prod.snd_zero] using h.symm
  unfold twistedRootCount
  rw [Nat.card_congr he,Nat.card_prod]

private theorem twistedRootCount_one (N d : ℕ) : twistedRootCount N d 1 = 1 := by
  unfold twistedRootCount TwistedRoot
  have e : {x : ZMod 1 // x*((N:ZMod 1)-d*x)=0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e,Nat.card_zmod]

private theorem twistedRootCount_prime (N d p : ℕ) (hcop : N.Coprime d) (hp : p.Prime) :
    twistedRootCount N d p = goldbachSieveRootCount (N*d) p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [goldbachSieveRootCount_prime _ _ hp]
  unfold twistedRootCount TwistedRoot
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  let a : ZMod p := N
  let b : ZMod p := d
  have hab : (p ∣ N*d) ↔ a*b=0 := by
    change p ∣ N*d ↔ (N:ZMod p)*(d:ZMod p)=0
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  by_cases hb : b=0
  · have hpd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hb
    have ha : a ≠ 0 := by
      intro ha
      have hpN := (ZMod.natCast_eq_zero_iff N p).mp ha
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpN hpd)
    have hh : ∀ x : ZMod p, x*(a-b*x)=0 ↔ x=0 := by
      intro x
      simp [hb,ha]
    have hset : (Finset.univ.filter (fun x : ZMod p => x*(a-b*x)=0)) = {0} := by
      ext x
      simp [hh]
    rw [if_pos (hab.mpr (by simp [hb]))]
    change (Finset.univ.filter (fun x : ZMod p => x*(a-b*x)=0)).card = 1
    rw [hset,card_singleton]
  · have hh : ∀ x : ZMod p, x*(a-b*x)=0 ↔ x=0 ∨ x=a/b := by
      intro x
      rw [mul_eq_zero,sub_eq_zero,eq_div_iff hb,mul_comm x b,eq_comm (a:=a)]
    have hset : (Finset.univ.filter (fun x : ZMod p => x*(a-b*x)=0)) = {0,a/b} := by
      ext x
      simp [hh]
    change (Finset.univ.filter (fun x : ZMod p => x*(a-b*x)=0)).card = _
    rw [hset]
    by_cases ha : a=0
    · rw [if_pos (hab.mpr (by simp [ha]))]
      simp [ha]
    · rw [if_neg (fun h => mul_ne_zero ha hb (hab.mp h))]
      simp [card_insert_of_notMem,div_ne_zero ha hb,Ne.symm (div_ne_zero ha hb)]

private theorem twistedRootCount_squarefree (N d q : ℕ) (hcop : N.Coprime d) (hq : Squarefree q) :
    twistedRootCount N d q = goldbachSieveRootCount (N*d) q := by
  have hprod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      twistedRootCount N d (∏ p ∈ s,p) = ∏ p ∈ s, twistedRootCount N d p := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [twistedRootCount_one]
    | @insert p s hp ih =>
      have hpp := hs p (mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      have hcp : p.Coprime (∏ q ∈ s,q) :=
        Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes hpp (hsp q hq)).mpr
          (fun heq => hp (heq ▸ hq)))
      rw [prod_insert hp,twistedRootCount_mul N d p _ hcp,ih hsp,prod_insert hp]
  rw [← Nat.prod_primeFactors_of_squarefree hq,
    hprod _ (fun p hp => Nat.prime_of_mem_primeFactors hp),
    goldbachSieveRootCount_prod_primes _ _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  exact prod_congr rfl (fun p hp => twistedRootCount_prime N d p hcop (Nat.prime_of_mem_primeFactors hp))

private theorem twistedRootCount_eq_filter_card (N d q : ℕ) [NeZero q] :
    twistedRootCount N d q = (Finset.univ.filter
      (fun x : ZMod q => x*((N:ZMod q)-d*x)=0)).card := by
  classical
  simp only [twistedRootCount,TwistedRoot,Nat.card_eq_fintype_card,Fintype.card_subtype]

private noncomputable def twistedSieve (N d a T P : ℕ) (he : 2 ∣ N) (hP : Squarefree P) :
    BoundingSieve :=
  PrimePairSieve.imageSieve (Ico a (a+T)) (fun x => x*(N-d*x)) P hP
    (goldbachSieveDensity (N*d)) (goldbachSieveDensity_isMultiplicative (N*d))
    (fun p hp _ => goldbachSieveDensity_prime_pos _ _ hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one _ _ hp (fun _ => dvd_mul_of_dvd_left he d))

private theorem twistedRemainder (N d a T P q : ℕ) [NeZero q] (he : 2 ∣ N)
    (hP : Squarefree P) (hd : N.Coprime d) (hq : Squarefree q) (hU : d*(a+T) ≤ N+1) :
    |(twistedSieve N d a T P he hP).rem q| ≤ goldbachSieveRootCount (N*d) q := by
  classical
  have hfilter : (Ico a (a+T)).filter (fun x => q ∣ x*(N-d*x)) =
      (Ico a (a+T)).filter (fun x : ℕ => (x : ZMod q)*((N : ZMod q)-d*x)=0) := by
    apply filter_congr
    intro x hx
    have hx' : d*x ≤ N := by
      have hh := (mem_Ico.mp hx).2
      by_cases hd0 : d=0
      · simp [hd0]
      · have hdpos : 0<d := Nat.pos_of_ne_zero hd0
        have h := Nat.mul_lt_mul_of_pos_left hh hdpos
        omega
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_sub hx',Nat.cast_mul]
  unfold twistedSieve
  rw [PrimePairSieve.imageSieve_rem,hfilter,Nat.card_Ico,Nat.add_sub_cancel_left]
  have h := zmod_predicate_Ico_discrepancy q (fun x : ZMod q => x*((N:ZMod q)-d*x)=0) a T
  rw [← twistedRootCount_eq_filter_card,twistedRootCount_squarefree N d q hd hq] at h
  simpa only [goldbachSieveDensity_apply,div_mul_eq_mul_div,←mul_div_assoc,mul_comm] using h

theorem twistedSifted_bound (N d a T P z : ℕ) (he : 2 ∣ N) (hP : Squarefree P)
    (hd : N.Coprime d) (hU : d*(a+T) ≤ N+1) (hz : 1≤z) :
    (((Ico a (a+T)).filter (fun x => P.Coprime (x*(N-d*x)))).card : ℝ) ≤
      (T:ℝ) / GoldbachSelberg.denominator (N*d) P z + (z:ℝ)^2*(1+Real.log z)^4 := by
  let s := twistedSieve N d a T P he hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator (N*d) P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro l hl
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro k hk l hl
    change k ∈ P.divisors at hk
    change l ∈ P.divisors at hl
    let : NeZero k := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
    let : NeZero l := ⟨(Nat.pos_of_mem_divisors hl).ne'⟩
    let : NeZero (k.lcm l) := ⟨Nat.lcm_ne_zero (NeZero.ne k) (NeZero.ne l)⟩
    have hkd := Nat.dvd_of_mem_divisors hk
    have hld := Nat.dvd_of_mem_divisors hl
    have hk' := goldbachSieveRootCount_le_two_pow (N*d) k (hP.squarefree_of_dvd hkd)
    have hl' := goldbachSieveRootCount_le_two_pow (N*d) l (hP.squarefree_of_dvd hld)
    calc
      _ ≤ (goldbachSieveRootCount (N*d) (k.lcm l) : ℝ) :=
        twistedRemainder N d a T P _ he hP hd (hP.squarefree_of_dvd (Nat.lcm_dvd hkd hld)) hU
      _ ≤ _ := by exact_mod_cast
        (goldbachSieveRootCount_lcm_le (N*d) k l).trans (Nat.mul_le_mul hk' hl'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ := PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = T := by change ((Ico a (a+T)).card : ℝ) = T; simp
  rwa [hm] at h


end GoldbachFifthThinTriple
end
section
namespace GoldbachFifthThinTriple
open Conjectures.Goldbach.ShiftPairSieve.Foundation OAI.Problem337



private noncomputable def arithmeticOfLocal (f : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun n := if n=0 then 0 else n.factorization.prod f
  map_zero' := by simp

private theorem arithmeticOfLocal_mult (f : ℕ → ℕ → ℝ) :
    (arithmeticOfLocal f).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [arithmeticOfLocal],?_⟩
  intro a b ha hb h
  simp only [arithmeticOfLocal,ArithmeticFunction.coe_mk,ha,hb,mul_ne_zero ha hb,ite_false]
  rw [Nat.factorization_mul_of_coprime h,←Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

private theorem arithmeticOfLocal_pow (f : ℕ → ℕ → ℝ) {p j : ℕ} (hp : p.Prime)
    (h0 : f p 0 = 1) : arithmeticOfLocal f (p^j) = f p j := by
  simp [arithmeticOfLocal,hp.ne_zero,Nat.Prime.factorization_pow hp,
    Finsupp.prod_single_index,h0]

private theorem arithmeticOfLocal_nonneg (f : ℕ → ℕ → ℝ) (hf : ∀ p k, 0 ≤ f p k) (n : ℕ) :
    0 ≤ arithmeticOfLocal f n := by
  by_cases h : n=0
  · simp [h]
  · simp only [arithmeticOfLocal,ArithmeticFunction.coe_mk,h,ite_false]
    exact prod_nonneg fun p _ => hf p _

private theorem arithmetic_le_of_prime_power_le {f g : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (hf0 : ∀ n, 0 ≤ f n)
    (h : ∀ p j : ℕ, p.Prime → f (p^j) ≤ g (p^j)) (n : ℕ) : f n ≤ g n := by
  by_cases hn : n=0
  · simp [hn]
  · rw [hf.multiplicative_factorization f hn,hg.multiplicative_factorization g hn]
    exact Finset.prod_le_prod₀ (fun _ _ => hf0 _) (fun p hp => h p _ (Nat.prime_of_mem_primeFactors hp))

private theorem arithmetic_prime_power_mul (f g : ArithmeticFunction ℝ) {p j : ℕ}
    (hp : p.Prime) :
    (f*g) (p^j) = ∑ i ∈ range (j+1), f (p^i)*g (p^(j-i)) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [ArithmeticFunction.mul_apply]
  have hmap : (range (j+1)).image (fun i => (p^i,p^(j-i))) = (p^j).divisorsAntidiagonal := by
    ext ⟨a,b⟩
    simp only [mem_image, mem_range, Nat.mem_divisorsAntidiagonal, Prod.mk.injEq]
    constructor
    · rintro ⟨i,hi,rfl,rfl⟩
      refine ⟨?_,pow_ne_zero _ hp0⟩
      rw [←pow_add,Nat.add_sub_of_le (by omega : i≤j)]
    · rintro ⟨heq,_⟩
      have hdiv : a ∣ p^j := ⟨b,heq.symm⟩
      obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hdiv
      have hb : b=p^(j-i) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos)
        rw [heq,←pow_add,Nat.add_sub_of_le hi]
      exact ⟨i,by omega,rfl,hb.symm⟩
  rw [←hmap,sum_image]
  intro a _ b _ h
  exact (pow_right_injective₀ hp.pos hp.ne_one) (congrArg Prod.fst h)

private noncomputable def pairHarmonic : ArithmeticFunction ℝ :=
  arithmeticOfLocal fun p k => ((k:ℝ)+1)*(p:ℝ)⁻¹^k

private noncomputable def largePairHarmonic (M : ℕ) : ArithmeticFunction ℝ :=
  arithmeticOfLocal fun p k => if k=0 then 1 else
    if M<p then ((k:ℝ)+1)*(p:ℝ)⁻¹^k else 0

private noncomputable def smallPairHarmonic (M : ℕ) : ArithmeticFunction ℝ :=
  arithmeticOfLocal fun p k => if k=0 then 1 else
    if p≤M then ((k:ℝ)+1)*(p:ℝ)⁻¹^k else 0

private noncomputable def sieveFactor (N p : ℕ) : ℝ := (if p ∣ N then 1 else 2)

private noncomputable def largeSieveWeight (N M : ℕ) : ArithmeticFunction ℝ :=
  arithmeticOfLocal fun p k => if k=0 then 1 else
    if M<p ∧ k=1 then max (CentralSelberg.wgt N p) 0 else 0

private noncomputable def largeSieveCorrection (N M : ℕ) : ArithmeticFunction ℝ :=
  arithmeticOfLocal fun p k => if k=0 then 1 else if M<p then
    if k=1 then (2-sieveFactor N p)*(p:ℝ)⁻¹ else (2*(p:ℝ)⁻¹)^k else 0

private theorem pairHarmonic_pow  {p k : ℕ} (hp : p.Prime) :
    pairHarmonic (p^k) = (((k:ℝ)+1)*(p:ℝ)⁻¹^k) := by
  exact arithmeticOfLocal_pow _ hp (by norm_num)

private theorem largePairHarmonic_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    largePairHarmonic M (p^k) = (if k=0 then 1 else if M<p then ((k:ℝ)+1)*(p:ℝ)⁻¹^k else 0) := by
  exact arithmeticOfLocal_pow _ hp (by norm_num)

private theorem smallPairHarmonic_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    smallPairHarmonic M (p^k) = (if k=0 then 1 else if p≤M then ((k:ℝ)+1)*(p:ℝ)⁻¹^k else 0) := by
  exact arithmeticOfLocal_pow _ hp (by norm_num)

private theorem largeSieveWeight_pow (N M : ℕ) {p k : ℕ} (hp : p.Prime) :
    largeSieveWeight N M (p^k) = (if k=0 then 1 else if M<p ∧ k=1 then max (CentralSelberg.wgt N p) 0 else 0) := by
  exact arithmeticOfLocal_pow _ hp (by norm_num)

private theorem largeSieveCorrection_pow (N M : ℕ) {p k : ℕ} (hp : p.Prime) :
    largeSieveCorrection N M (p^k) = (if k=0 then 1 else if M<p then
      if k=1 then (2-sieveFactor N p)*(p:ℝ)⁻¹ else (2*(p:ℝ)⁻¹)^k else 0) := by
  exact arithmeticOfLocal_pow _ hp (by norm_num)

private theorem sieveFactor_bounds (N p : ℕ) : 1 ≤ sieveFactor N p ∧ sieveFactor N p ≤ 2 := by
  unfold sieveFactor
  split <;> norm_num

private theorem largeSieveWeight_nonneg (N M n : ℕ) : 0≤largeSieveWeight N M n := by
  apply arithmeticOfLocal_nonneg
  intro p k
  split_ifs <;> positivity

private theorem largeSieveCorrection_nonneg (N M n : ℕ) : 0≤largeSieveCorrection N M n := by
  apply arithmeticOfLocal_nonneg
  intro p k
  have h : 0 ≤ 2-sieveFactor N p := sub_nonneg.mpr (sieveFactor_bounds N p).2
  split_ifs <;> positivity

private theorem largePairHarmonic_nonneg (M n : ℕ) : 0≤largePairHarmonic M n := by
  apply arithmeticOfLocal_nonneg
  intro p k
  split_ifs <;> positivity

private theorem smallPairHarmonic_nonneg (M n : ℕ) : 0 ≤ smallPairHarmonic M n := by
  apply arithmeticOfLocal_nonneg
  intro p k
  split_ifs <;> positivity

private theorem pairHarmonic_eq_mul (M : ℕ) : pairHarmonic = largePairHarmonic M * smallPairHarmonic M := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (arithmeticOfLocal_mult _)
    _ ((arithmeticOfLocal_mult _).mul (arithmeticOfLocal_mult _))).mpr
  intro p j hp
  change pairHarmonic (p^j) = (largePairHarmonic M * smallPairHarmonic M) (p^j)
  rw [arithmetic_prime_power_mul _ _ hp]
  simp only [pairHarmonic_pow hp,largePairHarmonic_pow M hp,smallPairHarmonic_pow M hp]
  by_cases h : M<p
  · simp only [h,not_le_of_gt h,if_false,if_true]
    rw [sum_eq_single j]
    · cases j <;> simp
    · intro i hi hin
      have hj : i≤j := Nat.le_of_lt_succ (mem_range.mp hi)
      simp [show j-i ≠ 0 by omega]
    · simp
  · have hh : p ≤ M := le_of_not_gt h
    simp only [h,hh,if_true,if_false]
    rw [sum_eq_single 0]
    · cases j <;> simp
    · intro i _ hi
      simp [hi]
    · simp

private theorem localDensity_le_weight {N p : ℕ} (he : 2 ∣ N) (hp : p.Prime) :
    sieveFactor N p*(p:ℝ)⁻¹ ≤ CentralSelberg.wgt N p := by
  have h₁ := goldbachSieveDensity_prime_pos N p hp
  have h₂ := goldbachSieveDensity_prime_lt_one N p hp (fun _ => he)
  have hρ : goldbachSieveDensity N p = sieveFactor N p*(p:ℝ)⁻¹ := by
    rw [goldbachSieveDensity_prime N p hp]
    unfold sieveFactor
    split_ifs <;> ring
  rw [←hρ,CentralSelberg.wgt,CentralSelberg.rho,←div_eq_mul_inv]
  apply (le_div_iff₀ (by linarith)).2
  nlinarith [sq_nonneg (goldbachSieveDensity N p)]

private theorem nat_succ_le_pow_two (j : ℕ) : j+1 ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    omega

private theorem largePairHarmonic_le_mul (N M n : ℕ) (he : 2 ∣ N) :
    largePairHarmonic M n ≤ (largeSieveWeight N M * largeSieveCorrection N M) n := by
  apply arithmetic_le_of_prime_power_le (arithmeticOfLocal_mult _)
    ((arithmeticOfLocal_mult _).mul (arithmeticOfLocal_mult _)) (largePairHarmonic_nonneg M) _ n
  intro p j hp
  cases j with
  | zero =>
    rw [pow_zero,(arithmeticOfLocal_mult _).1,
      ((arithmeticOfLocal_mult _).mul (arithmeticOfLocal_mult _)).1]
  | succ j =>
    change largePairHarmonic M (p^(j+1)) ≤
      (largeSieveWeight N M * largeSieveCorrection N M) (p^(j+1))
    rw [arithmetic_prime_power_mul _ _ hp]
    have hfun (i : ℕ) : 0 ≤ largeSieveWeight N M (p^i)*largeSieveCorrection N M (p^(j+1-i)) :=
      mul_nonneg (largeSieveWeight_nonneg _ _ _) (largeSieveCorrection_nonneg _ _ _)
    by_cases h : M<p
    · cases j with
      | zero =>
        simp only [show 0+1=1 by decide,show (1:ℕ)+1=2 by decide,show range 2 = {0,1} by decide,
          sum_insert (show (0:ℕ) ∉ ({1}:Finset ℕ) by decide),sum_singleton,
          largePairHarmonic_pow M hp,largeSieveWeight_pow N M hp,largeSieveCorrection_pow N M hp,
          Nat.sub_zero, Nat.sub_self, Nat.cast_one, h,true_and,ite_false,ite_true,
          Nat.one_ne_zero, pow_one,one_mul,mul_one]
        have hh := (localDensity_le_weight he hp).trans (le_max_left _ 0)
        have hp1 := largePairHarmonic_pow M (k:=1) hp
        simp [h] at hp1
        linarith only [hh,hp1]
      | succ j =>
        have hb := single_le_sum (fun i _ => hfun i) (mem_range.mpr (by omega : 0<j+1+1+1))
        apply le_trans _ hb
        simp only [largePairHarmonic_pow M hp,largeSieveWeight_pow N M hp,largeSieveCorrection_pow N M hp,
          Nat.succ_ne_zero,ite_false,h,ite_true,Nat.sub_zero,one_mul,
          show ¬j+1+1=1 by omega]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast nat_succ_le_pow_two (j+1+1)
        · positivity
    · have hh : largePairHarmonic M (p^(j+1)) = 0 := by
        simp [largePairHarmonic_pow M hp,h]
      rw [hh]
      exact sum_nonneg fun i _ => hfun i


private theorem pairHarmonic_eq_divisor (n : ℕ) :
    pairHarmonic n = divisorHarmonicWeight 1 n := by
  let q : ArithmeticFunction ℝ := ⟨divisorHarmonicWeight 1,by simp [divisorHarmonicWeight]⟩
  have hq : q.IsMultiplicative := ⟨divisorHarmonicWeight_one 1,fun h => divisorHarmonicWeight_mul 1 h⟩
  change pairHarmonic n = q n
  suffices h : pairHarmonic=q from congrArg (fun f : ArithmeticFunction ℝ => f n) h
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (arithmeticOfLocal_mult _) _ hq).2
  intro p j hp
  have h := divisorHarmonicWeight_prime_power 1 hp j 0
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  simp only [Real.rpow_zero,mul_one,pow_one,zero_sub,Real.rpow_neg_one,Nat.cast_add,Nat.cast_one] at h
  exact (arithmeticOfLocal_pow _ hp (by simp)).trans h.symm

private theorem pairHarmonic_antidiagonal (n : ℕ) :
    pairHarmonic n = ∑ ab ∈ n.divisorsAntidiagonal,(ab.1:ℝ)⁻¹*(ab.2:ℝ)⁻¹ := by
  rw [pairHarmonic_eq_divisor,divisorHarmonicWeight,pow_one,div_eq_mul_inv]
  calc
    _ = ∑ ab ∈ n.divisorsAntidiagonal,(n:ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (n:ℝ)⁻¹)]
      simp [nsmul_eq_mul]
    _ = _ := by
      apply sum_congr rfl
      intro ab hab
      rw [←(Nat.mem_divisorsAntidiagonal.mp hab).1,Nat.cast_mul,mul_inv]

private theorem antidiagonal_sum_eq {f : ℕ → ℕ → ℝ} {Y : ℕ} :
    (∑ n ∈ Icc 1 Y, ∑ ab ∈ n.divisorsAntidiagonal,f ab.1 ab.2) =
      ∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 (Y/a), f a b := by
  let S := Icc 1 Y
  let w := fun ab : ℕ×ℕ => f ab.1 ab.2
  have hf (n : ℕ) (hn : n∈S) :
      n.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab => ab.1*ab.2=n) := by
    obtain ⟨hn0,hnY⟩ := mem_Icc.mp hn
    ext ab
    constructor
    · intro hab
      have ha := Nat.fst_mem_divisors_of_mem_antidiagonal hab
      have hb := Nat.snd_mem_divisors_of_mem_antidiagonal hab
      have hm (a : ℕ) (h : a∈n.divisors) : a∈S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,(Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors h)).trans hnY⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ ha,hm _ hb⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hab
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hab).2, by omega⟩
  calc
    _ = ∑ n ∈ S, ∑ ab ∈ (S ×ˢ S).filter (fun ab => ab.1*ab.2=n), w ab :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ ab ∈ (S ×ˢ S).filter (fun ab => ab.1*ab.2∈S), w ab :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = ∑ a ∈ S, ∑ b ∈ Icc 1 (Y/a), f a b := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro a ha
      rw [←sum_filter]
      have ha0 : 0<a := (mem_Icc.mp ha).1
      apply sum_congr _ (fun _ _ => rfl)
      ext b
      simp only [S,mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨hb0,hbY⟩,hab0,habY⟩
        exact ⟨hb0, (Nat.le_div_iff_mul_le ha0).mpr (by rwa [mul_comm])⟩
      · rintro ⟨hb0,hbY⟩
        have hab := (Nat.le_div_iff_mul_le ha0).mp hbY
        exact ⟨⟨hb0,(Nat.le_mul_of_pos_right _ ha0).trans hab⟩,
          Nat.mul_pos ha0 hb0, by rwa [mul_comm]⟩

private theorem pairHarmonic_mass_lower (Y : ℕ) (hY : 1≤Y) :
    (Real.log (Y:ℝ))^2/2 ≤ ∑ n ∈ Icc 1 Y,pairHarmonic n := by
  have hYR : (1:ℝ)≤Y := by exact_mod_cast hY
  have hY0 : (0:ℝ)<Y := by linarith
  have hInner (a : ℕ) (ha : a ∈ Icc 1 Y) :
      (a:ℝ)⁻¹*(Real.log Y-Real.log a) ≤ ∑ b ∈ Icc 1 (Y/a),(a:ℝ)⁻¹*(b:ℝ)⁻¹ := by
    have ha0 : (0:ℝ)<a := by exact_mod_cast (mem_Icc.mp ha).1
    have h := log_le_harmonic_floor ((Y:ℝ)/a) (by positivity)
    rw [Real.log_div hY0.ne' ha0.ne',Nat.floor_div_natCast, Nat.floor_natCast] at h
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h
  let f := fun x : ℝ => x⁻¹*(Real.log Y-Real.log x)
  have hanti : AntitoneOn f (Set.Icc (1:ℝ) Y) := by
    intro a ha b hb hab
    have ha0 : 0<a := zero_lt_one.trans_le ha.1
    have hb0 : 0<b := ha0.trans_le hab
    have hlog := Real.log_le_log ha0 hab
    have hlog' := Real.log_le_log hb0 hb.2
    exact mul_le_mul (inv_anti₀ ha0 hab) (by linarith only [hlog]) (by linarith only [hlog']) (by positivity)
  have hsumInt : (∫ x in (1:ℕ)..↑Y,f x) ≤ ∑ a ∈ Ico 1 Y,f a :=
    hanti.integral_le_sum_Ico hY
  have hsumMono : (∑ a ∈ Ico 1 Y,f a) ≤ ∑ a ∈ Icc 1 Y,f a := by
    apply sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
    intro a ha _
    have ha0 : (0:ℝ)<a := by exact_mod_cast (mem_Icc.mp ha).1
    have h := Real.log_le_log ha0 (show (a:ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp ha).2)
    dsimp [f]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hInt : (∫ x in (1:ℕ)..↑Y,f x) = (Real.log (Y:ℝ))^2/2 := by
    let F := fun x : ℝ => -((Real.log Y-Real.log x)^2)/2
    have hder (x : ℝ) (hx : x∈Set.uIcc (1:ℝ) Y) : HasDerivAt F (f x) x := by
      rw [Set.uIcc_of_le hYR] at hx
      have hx0 : 0<x := zero_lt_one.trans_le hx.1
      have h := ((((hasDerivAt_const (x:=x) (Real.log (Y:ℝ))).sub
        (Real.hasDerivAt_log hx0.ne')).pow 2).neg).div_const (2:ℝ)
      convert h using 1
      dsimp [f]
      ring
    rw [Nat.cast_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
    · simp [F]
      ring
    · exact ContinuousOn.intervalIntegrable (by
        have h₀ : ∀ x ∈ Set.uIcc (1:ℝ) (Y:ℝ), x ≠ 0 := by
          intro x hx
          rw [Set.uIcc_of_le hYR] at hx
          exact (zero_lt_one.trans_le hx.1).ne'
        exact (continuous_id.continuousOn.inv₀ h₀).mul
          (continuousOn_const.sub (Real.continuousOn_log.mono (fun x hx => h₀ x hx))))
  calc
    _ = ∫ x in (1:ℕ)..↑Y,f x := hInt.symm
    _ ≤ ∑ a ∈ Ico 1 Y,f a := hsumInt
    _ ≤ ∑ a ∈ Icc 1 Y,f a := hsumMono
    _ ≤ ∑ a ∈ Icc 1 Y,∑ b ∈ Icc 1 (Y/a),(a:ℝ)⁻¹*(b:ℝ)⁻¹ := sum_le_sum hInner
    _ = _ := by simp_rw [pairHarmonic_antidiagonal]; exact antidiagonal_sum_eq.symm


private theorem convolution_mass_le (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0≤f n) (hg : ∀ n, 0≤g n) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y,(f*g) n) ≤
      (∑ n ∈ Icc 1 Y,f n)*(∑ n ∈ Icc 1 Y,g n) := by
  simp_rw [ArithmeticFunction.mul_apply]
  rw [antidiagonal_sum_eq (f:=fun x y => f x*g y),sum_mul]
  simp_rw [mul_sum]
  exact sum_le_sum (fun a ha => sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) (fun b _ _ => mul_nonneg (hf a) (hg b)))

private theorem invPrime_lt_one {p : ℕ} (hp : p.Prime) : (p:ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private theorem smallPairHarmonic_local (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => smallPairHarmonic M (p^k))
      (if p≤M then ((1-(p:ℝ)⁻¹)⁻¹)^2 else 1) := by
  by_cases h : p≤M
  · have hp1 : ‖(p:ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact invPrime_lt_one hp
    have hs := hasSum_choose_mul_geometric_of_norm_lt_one' 1 hp1
    rw [ite_eq_left h]
    convert hs using 1
    · ext k
      rw [smallPairHarmonic_pow M hp]
      cases k <;> simp [h,Nat.choose_one_right]
    · simp
  · rw [ite_eq_right h]
    convert (hasSum_ite_eq (0:ℕ) (1:ℝ)) using 1
    ext k
    cases k
    · change smallPairHarmonic M 1=1
      exact (arithmeticOfLocal_mult _).1
    · simp [smallPairHarmonic_pow M hp,h]

private theorem largeSieveCorrection_local (N M : ℕ) (hM : 4≤M) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => largeSieveCorrection N M (p^k))
      (if M<p then 1+(2-sieveFactor N p)*(p:ℝ)⁻¹+
          (2*(p:ℝ)⁻¹)^2/(1-2*(p:ℝ)⁻¹) else 1) := by
  by_cases h : M<p
  · have hpR : (4:ℝ)<p := by exact_mod_cast (show 4<p by omega)
    have hq0 : 0≤2*(p:ℝ)⁻¹ := by positivity
    have hq1 : 2*(p:ℝ)⁻¹<1 := by
      rw [← div_eq_mul_inv]
      exact (div_lt_one (by linarith)).2 (by linarith)
    have hs := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((2*(p:ℝ)⁻¹)^2)
    have hsum (i : ℕ) : largeSieveCorrection N M (p^(i+2)) =
        (2*(p:ℝ)⁻¹)^2 * (2*(p:ℝ)⁻¹)^i := by
      rw [largeSieveCorrection_pow N M hp,ite_eq_right (by omega),ite_eq_left h,
        ite_eq_right (by omega),pow_add,mul_comm]
    have hs' : HasSum (fun i => largeSieveCorrection N M (p^(i+2)))
        ((2*(p:ℝ)⁻¹)^2*(1-2*(p:ℝ)⁻¹)⁻¹) :=
      hs.congr_fun (fun i => hsum i)
    have hn := (hasSum_nat_add_iff (f:=fun i => largeSieveCorrection N M (p^i)) 2).mp hs'
    have hzero : largeSieveCorrection N M (p^0) = 1 := by rw [largeSieveCorrection_pow N M hp]; norm_num
    have hone : largeSieveCorrection N M (p^1) = (2-sieveFactor N p)*(p:ℝ)⁻¹ := by
      rw [largeSieveCorrection_pow N M hp]; simp [h]
    rw [ite_eq_left h]
    convert hn using 1
    rw [sum_range_succ,sum_range_one,hzero,hone,div_eq_mul_inv]
    ring
  · rw [ite_eq_right h]
    convert (hasSum_ite_eq (0:ℕ) (1:ℝ)) using 1
    ext k
    cases k
    · change largeSieveCorrection N M 1=1
      exact (arithmeticOfLocal_mult _).1
    · simp [largeSieveCorrection_pow N M hp,h]

private theorem smooth_range (Y n : ℕ) (hn : n∈Icc 1 Y) : n∈(Y+1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers]
  refine ⟨Nat.ne_of_gt ((mem_Icc.mp hn).1 : 0<n),?_⟩
  intro p hp
  exact ((Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactorsList hp)).trans
    (mem_Icc.mp hn).2).trans_lt (Nat.lt_succ_self Y)

private theorem primesBelow_succ (Y : ℕ) : (Y+1).primesBelow = Y.primesLE := by
  ext p
  simp [Nat.mem_primesLE,Nat.mem_primesBelow,Nat.lt_succ_iff]

private theorem smallPairHarmonic_mass_le (M Y : ℕ) :
    ∑ n ∈ Icc 1 Y,smallPairHarmonic M n ≤ ∏ p ∈ M.primesLE, ((1-(p:ℝ)⁻¹)⁻¹)^2 := by
  have hh := smooth_sum_le_euler_product (smallPairHarmonic M)
    (smallPairHarmonic_nonneg M) (arithmeticOfLocal_mult _).1 (fun h => (arithmeticOfLocal_mult _).2 h)
    (fun hp => (smallPairHarmonic_local M hp).summable.norm) (Y+1) (Icc 1 Y) (smooth_range Y)
  rw [primesBelow_succ] at hh
  refine hh.trans ?_
  have he : (∏ p ∈ Y.primesLE, ∑' k : ℕ, smallPairHarmonic M (p^k)) =
      ∏ p ∈ (Y.primesLE).filter (·≤M), ((1-(p:ℝ)⁻¹)⁻¹)^2 := by
    rw [prod_filter]
    exact prod_congr rfl (fun p hp => (smallPairHarmonic_local M (Nat.prime_of_mem_primesLE hp)).tsum_eq)
  rw [he]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,
      Nat.prime_of_mem_primesLE (mem_filter.mp hp).1⟩
  · intro p _
    exact sq_nonneg _
  · intro p hp _
    have h := invPrime_lt_one (Nat.prime_of_mem_primesLE hp)
    have hp0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
    have h₁ : 1 ≤ (1-(p:ℝ)⁻¹)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
    exact one_le_pow₀ h₁

private noncomputable def localRatio (N p : ℕ) : ℝ :=
  (1-goldbachSieveDensity N p) * ((1-(p:ℝ)⁻¹)⁻¹)^2

private theorem localRatio_eq (N p : ℕ) (hp : p.Prime) :
    localRatio N p = (1-sieveFactor N p*(p:ℝ)⁻¹) / (1-(p:ℝ)⁻¹)^2 := by
  have hρ : goldbachSieveDensity N p = sieveFactor N p*(p:ℝ)⁻¹ := by
    rw [goldbachSieveDensity_prime N p hp]
    unfold sieveFactor
    split_ifs <;> ring
  simp [localRatio,hρ,div_eq_mul_inv,inv_pow]

private theorem localRatio_nonneg (N p : ℕ) (he : 2∣N) (hp : p.Prime) :
    0≤localRatio N p :=
  mul_nonneg (sub_nonneg.mpr (goldbachSieveDensity_prime_lt_one _ _ hp (fun _ => he)).le) (sq_nonneg _)

private theorem localRatio_weight (N p : ℕ) (he : 2∣N) (hp : p.Prime) :
    localRatio N p*(1+CentralSelberg.wgt N p) = ((1-(p:ℝ)⁻¹)⁻¹)^2 := by
  have h := goldbachSieveDensity_prime_lt_one N p hp (fun _ => he)
  unfold localRatio CentralSelberg.wgt CentralSelberg.rho
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem localCorrection_le (N M p : ℕ) (hM : 4≤M) (hp : p.Prime) (h : M<p) :
    (∑' k : ℕ, largeSieveCorrection N M (p^k)) ≤
      localRatio N p * Real.exp (12*(p:ℝ)⁻¹^2) := by
  rw [(largeSieveCorrection_local N M hM hp).tsum_eq,ite_eq_left h,localRatio_eq N p hp]
  let b : ℝ := (p:ℝ)⁻¹
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb : b≤1/4 := by
    have hpR : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    dsimp [b]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hpR)
  have hA : 0<1-2*b := by linarith
  have hB : 0<(1-b)^2 := sq_pos_of_pos (by linarith)
  have he : 1+12*b^2 ≤ Real.exp (12*b^2) := by simpa [add_comm] using Real.add_one_le_exp (12*b^2)
  have htail : (2*b)^2/(1-2*b) ≤ 8*b^2 := by
    apply (div_le_iff₀ hA).2
    nlinarith only [mul_nonneg (sq_nonneg b) (show 0≤1-4*b by linarith)]
  have hl (k : ℝ) (hk : k = 1 ∨ k = 2) :
      1+(2-k)*b+8*b^2 ≤ ((1-k*b)/(1-b)^2)*(1+12*b^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hB]
    have h₀ := mul_nonneg (sq_nonneg b) (show 0 ≤ 1-4*b by linarith)
    have h₁ := mul_nonneg (sq_nonneg b) (show 0 ≤ b-b^2 by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)])
    have h₂ := mul_nonneg (sq_nonneg b) (show 0 ≤ 1/16-b^2 by nlinarith [mul_nonneg (show 0≤1/4-b by linarith) (show 0≤1/4+b by linarith)])
    rcases hk with rfl|rfl
    · nlinarith only [h₀,h₁,h₂,sq_nonneg b,mul_nonneg (sq_nonneg b) hb0]
    · nlinarith only [h₀,h₁,h₂,sq_nonneg b,mul_nonneg (sq_nonneg b) hb0]
  change 1+(2-sieveFactor N p)*b+(2*b)^2/(1-2*b) ≤
    ((1-sieveFactor N p*b)/(1-b)^2)*Real.exp (12*b^2)
  have hk : sieveFactor N p=1 ∨ sieveFactor N p=2 := by unfold sieveFactor; split <;> simp
  refine (add_le_add_right htail _).trans ((hl _ hk).trans
    (mul_le_mul_of_nonneg_left he (div_nonneg ?_ hB.le)))
  rcases hk with h|h <;> rw [h] <;> linarith

private theorem correction_weight_sum (N M Y : ℕ) (hM : 4≤M) (he : 2∣N) :
    (∑ n ∈ Icc 1 Y, largeSieveCorrection N M n) ≤
      (∏ p ∈ Y.primesLE.filter (M<·), localRatio N p) * Real.exp (12/(M:ℝ)) := by
  have hh := smooth_sum_le_euler_product (largeSieveCorrection N M)
    (largeSieveCorrection_nonneg N M) (arithmeticOfLocal_mult _).1 (fun h => (arithmeticOfLocal_mult _).2 h)
    (fun hp => (largeSieveCorrection_local N M hM hp).summable.norm)
    (Y+1) (Icc 1 Y) (smooth_range Y)
  rw [primesBelow_succ] at hh
  have heq : (∏ p ∈ Y.primesLE, ∑' k : ℕ, largeSieveCorrection N M (p^k)) =
      ∏ p ∈ Y.primesLE.filter (M<·), ∑' k : ℕ, largeSieveCorrection N M (p^k) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    split_ifs with h
    · rfl
    · rw [(largeSieveCorrection_local N M hM (Nat.prime_of_mem_primesLE hp)).tsum_eq,ite_eq_right h]
  rw [heq] at hh
  let P := Y.primesLE.filter (M<·)
  have hp (p : ℕ) (hp : p∈P) : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpos : (∏ p ∈ P, localRatio N p) ≥ 0 := prod_nonneg fun p hp' => localRatio_nonneg N p he (hp p hp')
  have htail : (∑ p ∈ P, (p:ℝ)⁻¹^2) ≤ (M:ℝ)⁻¹ := by
    by_cases hmY : M≤Y
    · have htel (j : ℕ) (hj : M≤j) :
          (∑ p ∈ Ico (M+1) (j+1), (((p-1:ℕ):ℝ)⁻¹-(p:ℝ)⁻¹)) = (M:ℝ)⁻¹-(j:ℝ)⁻¹ := by
        induction j, hj using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          rw [sum_Ico_succ_top (by omega : M+1≤j+1),ih]
          simp
      calc
        _ ≤ ∑ p ∈ P, (((p-1:ℕ):ℝ)⁻¹-(p:ℝ)⁻¹) := by
          apply sum_le_sum
          intro p hpp
          have hpm : M<p := (mem_filter.mp hpp).2
          have hp2 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
          rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
          field_simp [sub_ne_zero.mpr (ne_of_gt hp2)]
          nlinarith
        _ ≤ ∑ p ∈ Ico (M+1) (Y+1), (((p-1:ℕ):ℝ)⁻¹-(p:ℝ)⁻¹) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp'
            exact mem_Ico.mpr ⟨(mem_filter.mp hp').2, Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp').1).1⟩
          · intro p hp' _
            have hp0 : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast (show 0<p-1 by have := (mem_Ico.mp hp').1; omega)
            exact sub_nonneg.mpr (inv_anti₀ hp0 (by exact_mod_cast Nat.sub_le p 1))
        _ = _ := htel Y hmY
        _ ≤ _ := sub_le_self _ (by positivity)
    · have hE : P=∅ := eq_empty_iff_forall_notMem.mpr fun p hp' =>
        hmY ((Nat.le_of_lt (mem_filter.mp hp').2).trans (Nat.mem_primesLE.mp (mem_filter.mp hp').1).1)
      rw [hE,sum_empty]
      positivity
  have hprod := prod_le_prod₀ (s:=P)
    (fun p _ => tsum_nonneg (fun _ => largeSieveCorrection_nonneg N M _))
    (fun p hp' => localCorrection_le N M p hM (hp p hp') (mem_filter.mp hp').2)
  calc
    _ ≤ ∏ p ∈ P, ∑' k : ℕ, largeSieveCorrection N M (p^k) := hh
    _ ≤ _ := hprod
    _ = (∏ p ∈ P,localRatio N p)*Real.exp (12*(∑ p ∈ P,(p:ℝ)⁻¹^2)) := by
      rw [prod_mul_distrib,mul_sum,Real.exp_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpos
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left htail (by norm_num)


private theorem largeSieveWeight_support (N M b : ℕ) (hb : b≠0) (hpos : largeSieveWeight N M b ≠ 0) :
    Squarefree b ∧ ∀ p ∈ b.primeFactors, M<p := by
  have hv (p : ℕ) (hp : p∈b.primeFactors) : M<p ∧ b.factorization p=1 := by
    have hlocal : largeSieveWeight N M (p^(b.factorization p)) ≠ 0 := by
      intro hz
      apply hpos
      rw [(arithmeticOfLocal_mult _).multiplicative_factorization (largeSieveWeight N M) hb]
      exact prod_eq_zero hp hz
    rw [largeSieveWeight_pow N M (Nat.prime_of_mem_primeFactors hp),
      ite_eq_right (Finsupp.mem_support_iff.mp hp)] at hlocal
    by_contra h
    exact hlocal (ite_eq_right h)
  refine ⟨(Nat.squarefree_iff_factorization_le_one hb).2 (fun p => ?_),
    fun p hp => (hv p hp).1⟩
  by_cases hp : p∈b.primeFactors
  · rw [(hv p hp).2]
  · have h : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (show p∉b.factorization.support from hp)
    omega

private theorem largeSieveWeight_squarefree (N M b : ℕ) (he : 2∣N)
    (hs : Squarefree b) (h : ∀ p∈b.primeFactors, M<p) :
    largeSieveWeight N M b = ∏ p ∈ b.primeFactors, CentralSelberg.wgt N p := by
  have hw : (largeSieveWeight N M).IsMultiplicative := arithmeticOfLocal_mult _
  rw [←hw.prod_primeFactors hs]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hw := CentralSelberg.wgt_pos N he p hpp
  rw [←pow_one p,largeSieveWeight_pow N M hpp]
  simp [h p hp,hw.le]

private theorem smallSieveWeight_mass (N M : ℕ) :
    (∑ a ∈ (thinTriplePrimorial M).divisors, ∏ p ∈ a.primeFactors, CentralSelberg.wgt N p) =
      ∏ p ∈ M.primesLE, (1+CentralSelberg.wgt N p) := by
  classical
  let S := M.primesLE
  let i : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  have hfac (t : Finset ℕ) (ht : t∈S.powerset) : (i t).primeFactors=t := by
    have hpp : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primesLE ((mem_powerset.mp ht) hp)
    simpa [i] using Nat.primeFactors_prod hpp
  have hmap : (thinTriplePrimorial M).divisors = S.powerset.image i := by
    ext d
    constructor
    · intro hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hsq := (squarefree_primorial M).squarefree_of_dvd hdvd
      refine mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
      have h := Nat.primeFactors_mono hdvd (primorial_ne_zero M)
      simpa only [primeFactors_primorial] using h
    · rintro hd
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht),primorial_ne_zero M⟩
  rw [hmap, sum_image (fun a ha b hb hh => (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  calc
    _ = ∑ t ∈ S.powerset,∏ p∈t,CentralSelberg.wgt N p := by
      apply sum_congr rfl
      intro t ht
      rw [hfac t ht]
    _ = _ := (Finset.prod_one_add _).symm

private theorem largeSieveWeight_mass_le_denominator (N M Y Z : ℕ) (he : 2∣N)
    (hYZ : (thinTriplePrimorial M)*Y≤Z) :
    (∏ p ∈ M.primesLE, (1+CentralSelberg.wgt N p)) *
      (∑ b ∈ Icc 1 Y,largeSieveWeight N M b) ≤ GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z := by
  classical
  let P := thinTriplePrimorial M
  let A := P.divisors
  let B := (Icc 1 Y).filter (fun b => largeSieveWeight N M b ≠ 0)
  let w (b : ℕ) := ∏ p∈b.primeFactors,CentralSelberg.wgt N p
  let F := fun b => if Squarefree b then w b else 0
  have hB (b : ℕ) (hb : b∈B) := largeSieveWeight_support N M b
    (Nat.ne_of_gt (show 0<b from (mem_Icc.mp (mem_filter.mp hb).1).1)) (mem_filter.mp hb).2
  have hcop (b : ℕ) (hb : b∈B) : b.Coprime P := by
    apply Nat.coprime_of_dvd (fun p hp hpb hpP => ?_)
    have hpm := hp.dvd_primorial_iff.mp hpP
    have hbn : b≠0 := Nat.ne_of_gt (show 0<b from (mem_Icc.mp (mem_filter.mp hb).1).1)
    exact (not_lt_of_ge hpm) ((hB b hb).2 p (Nat.mem_primeFactors.mpr ⟨hp,hpb,hbn⟩))
  have hden : GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z = ∑ b∈Icc 1 Z,F b := by
    rw [GoldbachSelberg.denominator_primorial]
    apply sum_congr rfl
    intro b hb
    by_cases h : Squarefree b
    · rw [ite_eq_left h,show F b=w b from ite_eq_left h]
      rw [←(goldbachSieveDensity_isMultiplicative N).prod_primeFactors h]
      exact (prod_mul_distrib).symm
    · simp [h,F]
  have hmem (ab : ℕ×ℕ) (hab : ab∈A×ˢB) : ab.1*ab.2∈Icc 1 Z := by
    have ha := (mem_product.mp hab).1
    have hb := (mem_filter.mp (mem_product.mp hab).2).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors ha) (mem_Icc.mp hb).1,
      (Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero (primorial_ne_zero M)) (Nat.dvd_of_mem_divisors ha)) (mem_Icc.mp hb).2).trans hYZ⟩
  have hGcd (ab : ℕ×ℕ) (hab : ab∈A×ˢB) : (ab.1*ab.2).gcd P=ab.1 := by
    rw [mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (hcop _ (mem_product.mp hab).2)
      (Nat.dvd_of_mem_divisors (mem_product.mp hab).1)
  have hinj : Set.InjOn (fun ab : ℕ×ℕ => ab.1*ab.2) ↑(A×ˢB) := by
    intro ab hab cd hcd hh
    have h₁ := (hGcd ab hab).symm.trans ((congrArg (fun k : ℕ => k.gcd P) hh).trans (hGcd cd hcd))
    change ab.1*ab.2=cd.1*cd.2 at hh
    have h₂ : ab.2=cd.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (mem_product.mp hab).1)
      (by rw [hh,h₁])
    exact Prod.ext h₁ h₂
  have hw (ab : ℕ×ℕ) (hab : ab∈A×ˢB) :
      F (ab.1*ab.2)=w ab.1 * largeSieveWeight N M ab.2 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hc := (hcop _ hb).coprime_dvd_right (Nat.dvd_of_mem_divisors ha)
    have hs₁ := (squarefree_primorial M).squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hs₂ := (hB _ hb).1
    have hs := (Nat.squarefree_mul hc.symm).2 ⟨hs₁,hs₂⟩
    rw [show F (ab.1*ab.2)=w (ab.1*ab.2) from ite_eq_left hs,
      largeSieveWeight_squarefree N M _ he hs₂ (hB _ hb).2]
    unfold w
    rw [Nat.primeFactors_mul hs₁.ne_zero hs₂.ne_zero,prod_union hc.symm.disjoint_primeFactors]
  have hbSum : (∑ b∈Icc 1 Y,largeSieveWeight N M b)=∑ b∈B,largeSieveWeight N M b := by
    rw [show B = _ from rfl,sum_filter]
    apply sum_congr rfl
    intro b hb
    split_ifs with h <;> simp_all
  rw [hden,←smallSieveWeight_mass,hbSum,sum_mul_sum,←sum_product']
  calc
    _ = ∑ ab ∈ A×ˢB,F (ab.1*ab.2) := sum_congr rfl (fun _ h => (hw _ h).symm)
    _ = ∑ b ∈ (A×ˢB).image (fun ab => ab.1*ab.2),F b := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
      (fun b hb _ => by
        unfold F w
        split_ifs <;> first | positivity | exact prod_nonneg (fun p hp =>
          (CentralSelberg.wgt_pos N he p (Nat.prime_of_mem_primeFactors hp)).le))

private theorem thinTripleNormalizer_finite (N M Y Z : ℕ) (he : 2∣N) (hM : 4≤M)
    (hMY : M≤Y) (hYZ : (thinTriplePrimorial M)*Y≤Z) :
    (Real.log (Y:ℝ))^2/2 ≤ (GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z) *
      (∏ p∈Y.primesLE, localRatio N p) * Real.exp (12/(M:ℝ)) := by
  have hY : 1≤Y := by omega
  let R := ∏ p∈Y.primesLE.filter (M<·), localRatio N p
  let S := ∏ p∈M.primesLE, localRatio N p
  let W := ∏ p∈M.primesLE, (1+CentralSelberg.wgt N p)
  let H := ∏ p∈M.primesLE, ((1-(p:ℝ)⁻¹)⁻¹)^2
  let E := Real.exp (12/(M:ℝ))
  let D := GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z
  let U := ∑ b∈Icc 1 Y,largeSieveWeight N M b
  have hR : 0≤R := prod_nonneg (fun p hp => localRatio_nonneg N p he
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  have hS : 0≤S := prod_nonneg (fun p hp => localRatio_nonneg N p he (Nat.prime_of_mem_primesLE hp))
  have hU : 0≤U := sum_nonneg (fun b _ => largeSieveWeight_nonneg N M b)
  have hW : 0≤W := prod_nonneg (fun p hp => by
    have hh := CentralSelberg.wgt_pos N he p (Nat.prime_of_mem_primesLE hp)
    linarith)
  have hH : 0≤H := prod_nonneg (fun p hp => sq_nonneg _)
  have hE : 0≤E := (Real.exp_pos _).le
  have hHW : H=S*W := by
    rw [show S*W = ∏ p∈M.primesLE,localRatio N p*(1+CentralSelberg.wgt N p) from prod_mul_distrib.symm]
    exact prod_congr rfl (fun p hp => (localRatio_weight N p he (Nat.prime_of_mem_primesLE hp)).symm)
  have hRS : R*S = ∏ p∈Y.primesLE,localRatio N p := by
    have hsub : M.primesLE⊆Y.primesLE := fun p hp => by
      obtain ⟨hpM,hpP⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpM.trans hMY,hpP⟩
    have heq : Y.primesLE.filter (M<·) = Y.primesLE \ M.primesLE := by
      ext p
      rw [Finset.mem_filter,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
      constructor
      · rintro ⟨hp,hgt⟩
        exact ⟨hp,fun hh => (not_le_of_gt hgt) hh.1⟩
      · rintro ⟨hp,hm⟩
        exact ⟨hp,lt_of_not_ge (fun hh => hm ⟨hh,hp.2⟩)⟩
    change (∏ p∈Y.primesLE.filter (M<·),localRatio N p)*S = _
    rw [heq]
    exact Finset.prod_sdiff hsub
  have hmain := pairHarmonic_mass_lower Y hY
  simp_rw [pairHarmonic_eq_mul M] at hmain
  have hg := convolution_mass_le (largePairHarmonic M) (smallPairHarmonic M)
    (largePairHarmonic_nonneg M) (smallPairHarmonic_nonneg M) Y
  have hp := sum_le_sum (s:=Icc 1 Y) fun n _ => largePairHarmonic_le_mul N M n he
  have hc := convolution_mass_le (largeSieveWeight N M) (largeSieveCorrection N M)
    (largeSieveWeight_nonneg N M) (largeSieveCorrection_nonneg N M) Y
  have he₁ : (∑ b∈Icc 1 Y,largeSieveCorrection N M b)≤R*E := correction_weight_sum N M Y hM he
  have ha : (∑ b∈Icc 1 Y,largePairHarmonic M b) ≤ U*(R*E) :=
    hp.trans (hc.trans (mul_le_mul_of_nonneg_left he₁ hU))
  have hb : (∑ b∈Icc 1 Y,smallPairHarmonic M b)≤H := smallPairHarmonic_mass_le M Y
  have hUV : W*U≤D := largeSieveWeight_mass_le_denominator N M Y Z he hYZ
  calc
    _ ≤ _ := hmain.trans hg
    _ ≤ U*(R*E)*H := mul_le_mul ha hb (sum_nonneg (fun b _ => smallPairHarmonic_nonneg M b)) (by positivity)
    _ = W*U*(R*S)*E := by rw [hHW]; ring
    _ ≤ D*(R*S)*E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUV (mul_nonneg hR hS)) hE
    _ = _ := by rw [hRS]


private theorem localRatio_prod_le (N Y : ℕ) (hN : 0<N) (he : 2∣N) (hy : 2≤Y) :
    (∏ p∈Y.primesLE, localRatio N p) ≤ 2*Binary13.Products.Eh Y*Binary13.Products.singular N := by
  have hpoint (p : ℕ) (hp : p ∈ Y.primesLE) :
      localRatio N p = (if p=2 then 2 else 1) *
        (if 2<p then (1-1/((p:ℝ)-1)^2) else 1) * CentralSelberg.loc N p := by
    have hpP := Nat.prime_of_mem_primesLE hp
    rw [localRatio_eq N p hpP]
    by_cases h : p=2
    · subst p
      norm_num [sieveFactor,he,CentralSelberg.loc]
    · have hp2 : 2<p := lt_of_le_of_ne hpP.two_le (Ne.symm h)
      have hpR : (2:ℝ)<p := by exact_mod_cast hp2
      have h1 : (p:ℝ)-1≠0 := by linarith
      have h2 : (p:ℝ)-2≠0 := by linarith
      have h0 : (p:ℝ)≠0 := by linarith
      have h3 : 1-(p:ℝ)⁻¹ ≠ 0 := by
        have h := invPrime_lt_one hpP
        linarith
      simp only [h,hp2,ite_false,ite_true,one_mul,CentralSelberg.loc,true_and,sieveFactor]
      by_cases hd : p∣N
      · simp only [hd,ite_true]
        field_simp [h0,h1,h2,h3]
        ring
      · simp only [hd,ite_false,mul_one]
        field_simp [h0,h1,h2,h3]
        ring
  have htwo : (∏ p∈Y.primesLE, if p=2 then (2:ℝ) else 1)=2 := by
    rw [prod_ite_eq']
    simp [Nat.mem_primesLE,hy,Nat.prime_two]
  have hEh : (∏ p∈Y.primesLE, if 2<p then (1-1/((p:ℝ)-1)^2) else 1) =
      Binary13.Products.Eh Y := by
    rw [←prod_filter]
    unfold Binary13.Products.Eh
    congr 1
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Binary13.Products.qu,and_assoc]
  have hloc := CentralSelberg.local_correction N Y hN
  have hs : CentralSelberg.singular N = Binary13.Products.singular N := by
    rw [CentralSelberg.singular,Binary13.Products.singular]
    apply prod_congr rfl
    intro p hp
    have h := (mem_filter.mp hp).2
    have hR : (2:ℝ)<p := by exact_mod_cast h
    field_simp [show (p:ℝ)-2≠0 by linarith]
    ring
  rw [hs] at hloc
  calc
    _ = ∏ p∈Y.primesLE, (if p=2 then 2 else 1) *
        (if 2<p then (1-1/((p:ℝ)-1)^2) else 1) * CentralSelberg.loc N p :=
      prod_congr rfl hpoint
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_mul_distrib,htwo,hEh]
      exact mul_le_mul_of_nonneg_left hloc (mul_nonneg (by norm_num)
        ((by norm_num : (0:ℝ)≤13/20).trans (Binary13.Products.Yb.trans (Binary13.Products.aSY Y))))

private theorem tendsto_natDiv_atTop (P : ℕ) (hP : 0<P) :
    Tendsto (fun Z : ℕ => Z/P) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (P*b)] with Z hZ
  exact (Nat.le_div_iff_mul_le hP).2 (by simpa only [mul_comm] using hZ)

private theorem floorLog_ratio_eventually (P : ℕ) (hP : 0<P) :
    ∀ᶠ Z : ℕ in atTop, (199/200:ℝ)*Real.log Z ≤ Real.log (Z/P:ℕ) := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (200*Real.log (2*(P:ℝ)))
  filter_upwards [hL,(tendsto_natDiv_atTop P hP).eventually (eventually_ge_atTop 1)] with Z hL hY
  let Y := Z/P
  have hz : 0<Z := by
    have hm := (Nat.le_div_iff_mul_le hP).mp hY
    simp only [one_mul] at hm
    exact hP.trans_le hm
  have hYZ : Z ≤ 2*P*Y := by
    have hr : Nat.mod Z P < P := Nat.mod_lt Z hP
    have hd := Nat.div_add_mod Z P
    have hP' : P≤P*Y := by simpa using Nat.mul_le_mul_left P hY
    change P*Y+Nat.mod Z P=Z at hd
    rw [show 2*P*Y = P*Y +P*Y by ring]
    omega
  have hz0 : 0<(Z:ℝ) := by exact_mod_cast hz
  have hy0 : 0<(Y:ℝ) := by exact_mod_cast hY
  have hP0 : 0<(P:ℝ) := by exact_mod_cast hP
  have hh := Real.log_le_log hz0 (show (Z:ℝ)≤(2*(P:ℝ))*Y by exact_mod_cast hYZ)
  rw [Real.log_mul (by positivity) hy0.ne'] at hh
  change (199/200:ℝ)*Real.log Z ≤ Real.log (Y:ℝ)
  change 200*Real.log (2*(P:ℝ))≤Real.log (Z:ℝ) at hL
  linarith only [hh,hL]

theorem thinTripleNormalizer_eventually :
    ∀ᶠ Z : ℕ in atTop, ∀ N : ℕ, 0<N → 2∣N →
      (Real.log (Z:ℝ))^2 ≤ (41/10:ℝ)*Binary13.Products.dO*Binary13.Products.singular N *
        GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z := by
  have he : Tendsto (fun M : ℕ => Real.exp (12/(M:ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
      (a:= (12:ℝ))).rexp
    simpa using h
  obtain ⟨M,hM,hE⟩ := ((eventually_ge_atTop (4:ℕ)).and
    (he.eventually_lt_const (show (1:ℝ)<201/200 by norm_num))).exists
  let P := thinTriplePrimorial M
  have hP : 0<P := Nat.pos_of_ne_zero (primorial_ne_zero M)
  have hY := tendsto_natDiv_atTop P hP
  have hEh := (Binary13.Products.ano.comp hY).eventually_lt_const
    (by nlinarith [Binary13.Products.qQ] : Binary13.Products.dO < (201/200:ℝ)*Binary13.Products.dO)
  filter_upwards [hEh,hY.eventually (eventually_ge_atTop M),floorLog_ratio_eventually P hP,
    eventually_ge_atTop 2] with Z hEh hMY hlog hZ N hN hEven
  let Y := Z/P
  let D := GoldbachSelberg.denominator N (thinTriplePrimorial Z) Z
  let E := Real.exp (12/(M:ℝ))
  let P₀ := Binary13.Products.dO
  let S := Binary13.Products.singular N
  have hYZ : thinTriplePrimorial M *Y≤Z := Nat.mul_div_le _ _
  have hY₂ : 2≤Y := by omega
  have hD := (GoldbachSelberg.denominator_pos N (thinTriplePrimorial Z) hEven
    (squarefree_primorial Z) (show 1≤Z by omega)).le
  have hS := (Binary13.Products.Qy N).le
  have he0 : 0≤E := (Real.exp_pos _).le
  have hh := thinTripleNormalizer_finite N M Y Z hEven hM hMY hYZ
  have hU := (localRatio_prod_le N Y hN hEven hY₂).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEh.le (by norm_num : (0:ℝ)≤2)) hS)
  have hF : (Real.log (Y:ℝ))^2/2 ≤ D*(2*((201/200:ℝ)*P₀)*S)*(201/200:ℝ) := by
    apply hh.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hU hD) hE.le he0
      (mul_nonneg hD (by dsimp [P₀,S]; exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) Binary13.Products.qQ.le)) hS))
  have hL : 0≤Real.log (Z:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤Z by omega))
  have hs := pow_le_pow_left₀ (show 0≤(199/200:ℝ)*Real.log Z by positivity) hlog 2
  have hnonneg : 0≤D*P₀*S := mul_nonneg (mul_nonneg hD Binary13.Products.qQ.le) hS
  dsimp [P₀,S,D] at *
  nlinarith only [hF,hs,hnonneg]


end GoldbachFifthThinTriple
end
section
namespace GoldbachFifthThinTriple
open Conjectures.Goldbach.ShiftPairSieve.Foundation OAI.Problem337

open Binary13.Products
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

private theorem pairFactors_data {N : ℕ} (hN : 0 < N) {a : ℕ×ℕ}
    (ha : a∈thinTriplePairFactors N) :
    a.1.Prime ∧ a.2.Prime ∧ a.1<a.2 ∧ N<a.1^5 ∧
      (a.1:ℝ)*a.2 ≤ (N:ℝ)^(5/12:ℝ) := by
  obtain ⟨hab,h5,ho,h12⟩ := mem_filter.mp ha
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  refine ⟨(mem_primesUpTo.mp ha).1,(mem_primesUpTo.mp hb).1,ho,h5,?_⟩
  have h12' : ((a.1:ℝ)*a.2)^(12:ℝ) ≤ (N:ℝ)^(5:ℝ) := by norm_cast
  have h := Real.rpow_le_rpow (by positivity) h12' (by norm_num : (0:ℝ)≤1/12)
  rw [←Real.rpow_mul (by positivity : (0:ℝ)≤(a.1:ℝ)*a.2),
    ←Real.rpow_mul (by positivity : (0:ℝ)≤N),
    show (12:ℝ)*(1/12)=1 by norm_num,Real.rpow_one] at h
  simpa only [show (5:ℝ)*(1/12)=5/12 by norm_num] using h

private theorem thinFiber_mem {N d q : ℕ} (hq : q∈thinTripleFiber N d) :
    q.Prime ∧ (N-d*q).Prime ∧ N < 3*(d*q) ∧ 3*(d*q)<2*N := (mem_filter.mp hq).2

private noncomputable def thinFiberStart (N d : ℕ) : ℕ := N/(3*d)+1
private noncomputable def thinFiberEnd (N d : ℕ) : ℕ := 2*N/(3*d)+1
private noncomputable def thinFiberLength (N d : ℕ) : ℕ := thinFiberEnd N d - thinFiberStart N d

private theorem thinFiber_window_le {N d : ℕ} (hd : 0<d) (hND : 3*d≤N) :
    d*(thinFiberStart N d+thinFiberLength N d) ≤ N+1 ∧
      (thinFiberLength N d:ℝ) ≤ (N:ℝ)/(3*(d:ℝ))+1 := by
  let a := thinFiberStart N d
  let b := thinFiberEnd N d
  let T := thinFiberLength N d
  have hab : a≤b := Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  have hb : a+T=b := Nat.add_sub_of_le hab
  have hd3 := Nat.mul_div_le (2*N) (3*d)
  have hmul : 3*(d*(b-1))≤2*N := by
    simpa only [b,thinFiberEnd,Nat.add_sub_cancel_right,Nat.mul_assoc] using hd3
  have hb₀ : b-1+1=b := Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))
  have hdb : d*b=d*(b-1)+d := by
    calc
      _ = d*(b-1+1) := congrArg (d*·) hb₀.symm
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have h₁ : d*(a+T) ≤ N+1 := by rw [hb,hdb]; omega
  refine ⟨h₁,?_⟩
  have ha : 0<a := Nat.succ_pos _
  have ha' : (a:ℝ) = (N/(3*d):ℕ)+1 := by simp [a,thinFiberStart]
  have hb' : (b:ℝ) = (2*N/(3*d):ℕ)+1 := by simp [b,thinFiberEnd]
  have h₀ : Nat.mod N (3*d) < 3*d := Nat.mod_lt N (by omega)
  have hNmod : 3*d*(a-1)+Nat.mod N (3*d)=N := by
    have heq : 3*d*(N/(3*d))+Nat.mod N (3*d)=N := Nat.div_add_mod N (3*d)
    simpa only [a,thinFiberStart,Nat.add_sub_cancel_right] using heq
  have haR : (N:ℝ)/(3*(d:ℝ)) ≤ (a:ℝ) := by
    have hn : N≤3*d*a := by
      have ht : 3*d*(a-1)+3*d=3*d*a := by
        calc
          _ = (3*d)*(a-1+1) := by rw [Nat.mul_add,Nat.mul_one]
          _ = _ := by rw [Nat.sub_add_cancel ha]
      omega
    exact (div_le_iff₀ (by positivity)).2 (by exact_mod_cast (show N≤a*(3*d) by simpa only [mul_comm] using hn))
  have hbR : (b:ℝ)≤2*(N:ℝ)/(3*(d:ℝ))+1 := by
    rw [hb']
    apply add_le_add_left _ 1
    exact (le_div_iff₀ (by positivity)).2 (by exact_mod_cast (show (2*N/(3*d))*(3*d)≤2*N by
      simpa only [mul_comm] using hd3))
  change (T:ℝ) ≤ _
  have hbR' : (a:ℝ)+(T:ℝ)=(b:ℝ) := by exact_mod_cast hb
  rw [show 2*(N:ℝ)/(3*(d:ℝ)) = 2*((N:ℝ)/(3*(d:ℝ))) by ring] at hbR
  linarith only [haR,hbR,hbR']

private theorem thinFiber_subset_window {N d : ℕ} (hd : 0<d) :
    thinTripleFiber N d ⊆ Ico (thinFiberStart N d) (thinFiberStart N d+thinFiberLength N d) := by
  intro q hq
  obtain ⟨_,_,hlo,hhi⟩ := thinFiber_mem hq
  have hab : thinFiberStart N d ≤ thinFiberEnd N d := Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  rw [thinFiberLength,Nat.add_sub_of_le hab]
  apply mem_Ico.mpr
  have h₁ : N/(3*d) < q := (Nat.div_lt_iff_lt_mul (show 0<3*d by omega)).2
    (by simpa only [Nat.mul_assoc,mul_comm, mul_left_comm] using hlo)
  have h₂ : q ≤ 2*N/(3*d) := (Nat.le_div_iff_mul_le (show 0<3*d by omega)).2
    (by simpa only [Nat.mul_assoc,mul_comm,mul_left_comm] using hhi.le)
  exact ⟨Nat.succ_le_of_lt h₁,Nat.lt_succ_of_le h₂⟩

private theorem thinFiber_nonempty_coprime {N d : ℕ} (hND : 3*d≤N)
    (hQ : (thinTripleFiber N d).Nonempty) : N.Coprime d := by
  obtain ⟨q,hq⟩ := hQ
  obtain ⟨_,hp,hlo,hhi⟩ := thinFiber_mem hq
  have hd : 0<d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at hlo
  have hb : d*q≤N := by omega
  have hp_gt_d : d<N-d*q := by omega
  have hpC : (N-d*q).Coprime d :=
    (hp.coprime_iff_not_dvd).2 (fun h => (Nat.not_le_of_lt hp_gt_d) (Nat.le_of_dvd hd h))
  have hsum : (N-d*q)+d*q=N := Nat.sub_add_cancel hb
  rw [←hsum,Nat.coprime_add_mul_left_left]
  exact hpC

private theorem prime_coprime_primorial_of_gt {p z : ℕ} (hp : p.Prime) (h : z<p) :
    (thinTriplePrimorial z).Coprime p :=
  ((hp.coprime_iff_not_dvd).2 (fun hd => (not_le_of_gt h) (hp.dvd_primorial_iff.mp hd))).symm

private theorem thinFiber_le_selberg {N d z : ℕ} (he : 2∣N) (hd : 0<d) (hND : 3*d≤N)
    (hz : 1≤z) (hz_small : 3*d*z≤N) :
    ((thinTripleFiber N d).card:ℝ) ≤
      (thinFiberLength N d:ℝ) / GoldbachSelberg.denominator (N*d) (thinTriplePrimorial z) z +
      (z:ℝ)^2*(1+Real.log z)^4 := by
  have hND2 : 2∣N*d := dvd_mul_of_dvd_left he _
  have hden := GoldbachSelberg.denominator_pos (N*d) (thinTriplePrimorial z) hND2 (squarefree_primorial z) hz
  by_cases hQ : (thinTripleFiber N d).Nonempty
  · have hc := thinFiber_nonempty_coprime hND hQ
    have hW := (thinFiber_window_le hd hND).1
    have hh := twistedSifted_bound N d (thinFiberStart N d) (thinFiberLength N d)
      (thinTriplePrimorial z) z he (squarefree_primorial _) hc hW hz
    apply le_trans _ hh
    apply Nat.cast_le.mpr (card_le_card _)
    intro q hq
    apply mem_filter.mpr
    refine ⟨thinFiber_subset_window hd hq,?_⟩
    obtain ⟨hqP,hpP,hlo,hhi⟩ := thinFiber_mem hq
    have hqz : z<q := by
      by_contra! h
      have hle := Nat.mul_le_mul_left (3*d) h
      rw [Nat.mul_assoc] at hle
      omega
    have hpz : z<N-d*q := by
      have hm : 3≤3*d := by omega
      have h : 3*z≤3*d*z := Nat.mul_le_mul_right z hm
      omega
    exact (prime_coprime_primorial_of_gt hqP hqz).mul_right
      (prime_coprime_primorial_of_gt hpP hpz)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ,card_empty,Nat.cast_zero]
    positivity

private theorem thinFiber_singular_mul {N p q : ℕ} (hN : N≠0) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2<p) (hq2 : 2<q) (hpq : p≠q) (hc : N.Coprime (p*q)) :
    singular (N*(p*q)) =
      singular N * (((p:ℝ)-1)/((p:ℝ)-2)) * (((q:ℝ)-1)/((q:ℝ)-2)) := by
  have hdp : (p*q)≠0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold singular
  rw [Nat.primeFactors_mul hN hdp,Finset.filter_union,prod_union]
  · rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
    have hset : ({p,q}:Finset ℕ).filter (fun j => 2<j)={p,q} := by
      apply filter_eq_self.mpr
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl <;> assumption
    have hunion : ({p}:Finset ℕ)∪{q}={p,q} := by ext j; simp
    rw [hunion,hset,prod_insert (by simp [hpq]),prod_singleton]
    ring
  · exact hc.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)

private theorem thinFiber_singular_le {N p q : ℕ} (hN : N≠0) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 1000≤p) (hq2 : 1000≤q) (hpq : p≠q) (hc : N.Coprime (p*q)) :
    singular (N*(p*q)) ≤ (101/100:ℝ)*singular N := by
  have hF (k : ℕ) (h : 1000≤k) : (((k:ℝ)-1)/((k:ℝ)-2)) ≤ (1002/1000:ℝ) := by
    have hk : (1000:ℝ)≤k := by exact_mod_cast h
    have h' : (k:ℝ)-2>0 := by linarith
    apply (div_le_iff₀ h').2
    nlinarith only [hk]
  have hs := (Qy N).le
  have hp0 : 0≤((p:ℝ)-1)/((p:ℝ)-2) := by
    have h : (1000:ℝ)≤p := by exact_mod_cast hp2
    apply div_nonneg <;> linarith
  have hq0 : 0≤((q:ℝ)-1)/((q:ℝ)-2) := by
    have h : (1000:ℝ)≤q := by exact_mod_cast hq2
    apply div_nonneg <;> linarith
  rw [thinFiber_singular_mul hN hp hq (by omega) (by omega) hpq hc, mul_assoc]
  have h := mul_le_mul (hF p hp2) (hF q hq2) hq0 (by norm_num : (0:ℝ)≤1002/1000)
  have h' : (((p:ℝ)-1)/((p:ℝ)-2))*(((q:ℝ)-1)/((q:ℝ)-2)) ≤ 101/100 := h.trans (by norm_num)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h' hs

private noncomputable def thinFiberCutoff (X : ℝ) : ℕ := ⌊X^(49/100:ℝ)⌋₊

private theorem thinFiberCutoff_tendsto : Tendsto thinFiberCutoff atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100))

private theorem thinFiberCutoff_eventually :
    ∀ᶠ X : ℝ in atTop, 1≤thinFiberCutoff X ∧
      (thinFiberCutoff X:ℝ)≤X^(49/100:ℝ) ∧ 3*(thinFiberCutoff X:ℝ)≤X ∧
      (489/1000:ℝ)*Real.log X≤Real.log (thinFiberCutoff X:ℝ) := by
  have hl := Real.tendsto_log_atTop.eventually_ge_atTop (1000*Real.log (2:ℝ))
  have hpow := (tendsto_rpow_atTop (show (0:ℝ)<(51/100:ℝ) by norm_num)).eventually_ge_atTop 3
  filter_upwards [thinFiberCutoff_tendsto.eventually (eventually_ge_atTop 1),hl,hpow,
    eventually_ge_atTop (2:ℝ)] with X hZ₁ hL hpow hX
  let z := thinFiberCutoff X
  have hX0 : 0<X := by linarith
  have hz0 : (0:ℝ)<z := by exact_mod_cast (show 0<z from hZ₁)
  have h₁ : (z:ℝ)≤X^(49/100:ℝ) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  have h₁' : X^(49/100:ℝ) ≤ (2:ℝ)*z := by
    have h := Nat.lt_floor_add_one (X^(49/100:ℝ))
    have hz1 : (1:ℝ)≤z := by exact_mod_cast hZ₁
    change X^(49/100:ℝ) < (z:ℝ)+1 at h
    linarith
  have hXexp : X^(51/100:ℝ)*X^(49/100:ℝ) = X := by
    rw [←Real.rpow_add hX0,show (51/100:ℝ)+49/100=1 by norm_num,Real.rpow_one]
  have h₂ : 3*(z:ℝ)≤X := by
    rw [←hXexp]
    exact mul_le_mul hpow h₁ (by positivity) (by positivity)
  have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) h₁'
  rw [Real.log_rpow hX0,Real.log_mul (by norm_num) hz0.ne'] at h
  exact ⟨hZ₁,h₁,h₂,by linarith only [h,hL]⟩

private theorem thinFiber_log_power_small :
    ∀ᶠ N : ℕ in atTop, 16*Real.log (N:ℝ)^6 ≤ (1/2:ℝ)*dO*(N:ℝ)^(7/600:ℝ) := by
  have hC : 0<dO/32 := by have hd := qQ; positivity
  have hh := (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<7/600)).bound hC
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with N h hN
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hp : 0≤(N:ℝ)^(7/600:ℝ) := by positivity
  change ‖Real.log (N:ℝ)^(6:ℝ)‖≤(dO/32)*‖(N:ℝ)^(7/600:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),Real.norm_of_nonneg hp,
    ←Real.rpow_natCast (Real.log (N:ℝ)) 6] at *
  norm_num at h ⊢
  nlinarith only [h]

private theorem thinFiber_normalization {N d z : ℕ} (hN : 1<N) (hd : 0<d)
    (hND : 3*d≤N) (hNlo : 600≤(N:ℝ)/(d:ℝ))
    (hlog : (57/200:ℝ)*Real.log (N:ℝ)≤Real.log (z:ℝ))
    (hzlog : Real.log (z:ℝ)≤Real.log (N:ℝ))
    (hz₁ : 1≤z) (he : 2∣N) (hzSmall : 3*d*z≤N)
    (hDen : (Real.log (z:ℝ))^2 ≤ (41/10:ℝ)*dO*singular (N*d)*
      GoldbachSelberg.denominator (N*d) (thinTriplePrimorial z) z)
    (hSing : singular (N*d) ≤ (101/100:ℝ)*singular N)
    (hErr : (z:ℝ)^2*(1+Real.log (z:ℝ))^4 ≤ (1/2:ℝ)*dO*singular N*
      ((N:ℝ)/(d:ℝ))/Real.log (N:ℝ)^2) :
    ((thinTripleFiber N d).card:ℝ) ≤ (18:ℝ)*dO*singular N*(N:ℝ)/Real.log (N:ℝ)^2/(d:ℝ) := by
  let X := (N:ℝ)/(d:ℝ)
  let T := (thinFiberLength N d:ℝ)
  let D := GoldbachSelberg.denominator (N*d) (thinTriplePrimorial z) z
  let K := dO*singular N
  let l := Real.log (N:ℝ)
  let lz := Real.log (z:ℝ)
  have hl : 0<l := Real.log_pos (by exact_mod_cast hN)
  have hD : 0<D := GoldbachSelberg.denominator_pos (N*d) (thinTriplePrimorial z) (dvd_mul_of_dvd_left he _)
    (squarefree_primorial z) hz₁
  have hK : 0<K := mul_pos qQ (Qy N)
  have hX : 0<X := by dsimp [X]; positivity
  have hT₀ := (thinFiber_window_le hd hND).2
  have hT : T ≤ (67/200:ℝ)*X := by
    change T≤(N:ℝ)/(3*(d:ℝ))+1 at hT₀
    have hA : (N:ℝ)/(3*(d:ℝ))=X/3 := by dsimp [X]; ring
    rw [hA] at hT₀
    change 600≤X at hNlo
    linarith only [hT₀,hNlo]
  have h₀ : ((57/200:ℝ)*l)^2 ≤ lz^2 :=
    pow_le_pow_left₀ (by positivity) hlog _
  have h₁ : ((57/200:ℝ)*l)^2 ≤ (4141/1000:ℝ)*K*D := by
    apply h₀.trans (hDen.trans _)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSing
        (by have := qQ; positivity : 0≤(41/10:ℝ)*dO)) hD.le
    convert h using 1
    dsimp [K]
    ring
  have hMD : T/D ≤ (35/2:ℝ)*K*X/l^2 := by
    apply (div_le_iff₀ hD).2
    rw [show ((35/2:ℝ)*K*X/l^2)*D = ((35/2:ℝ)*K*X*D)/l^2 by ring]
    apply (le_div_iff₀ (pow_pos hl 2)).2
    calc
      T*l^2 ≤ (67/200:ℝ)*X*l^2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
      _ ≤ (35/2:ℝ)*K*X*D := by
        have hh := mul_le_mul_of_nonneg_right
          (show l^2 ≤ ((4141/1000:ℝ)/(57/200:ℝ)^2)*K*D by
            nlinarith only [h₁]) (show 0≤(67/200:ℝ)*X by positivity)
        have hP : 0≤K*X*D := by positivity
        nlinarith only [hh,hP]
  have hmain := thinFiber_le_selberg he hd hND hz₁ hzSmall
  change _ ≤ T/D+(z:ℝ)^2*(1+Real.log (z:ℝ))^4 at hmain
  apply hmain.trans
  have hErr' : (z:ℝ)^2*(1+Real.log (z:ℝ))^4 ≤ (1/2:ℝ)*K*X/l^2 := by
    convert hErr using 1
    dsimp [K,X,l]
    ring
  refine (add_le_add hMD hErr').trans_eq ?_
  dsimp [K,X,l]
  ring

theorem thinTriple_eventual_fiber_bound :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ a ∈ thinTriplePairFactors N,
      ((thinTripleFiber N (a.1*a.2)).card:ℝ) ≤
        (18:ℝ)*dO*singular N*(N:ℝ)/Real.log (N:ℝ)^2 / ((a.1:ℝ)*a.2) := by
  obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.mp thinTripleNormalizer_eventually
  have hCut := thinFiberCutoff_eventually.and
    (thinFiberCutoff_tendsto.eventually (eventually_ge_atTop Z₀))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hCut
  have hThreshold := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/12)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max X₀ 600)
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hThreshold,thinFiber_log_power_small,hLog,eventually_ge_atTop (1000^5:ℕ)]
    with N hThreshold hSmall hLog hN he a ha
  have hN' : 1<N := by omega
  have hN₀ : (0:ℝ)<N := by positivity
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN'.le
  have h₂ := pairFactors_data (by omega : 0<N) ha
  obtain ⟨hp,hq,hord,h5,h12⟩ := h₂
  let d := a.1*a.2
  let X := (N:ℝ)/(d:ℝ)
  let z := thinFiberCutoff X
  have hd : 0<d := Nat.mul_pos hp.pos hq.pos
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hd₁ : (1:ℝ)≤d := by exact_mod_cast (show 1≤d from hd)
  have hXp : (N:ℝ)^(7/12:ℝ)≤X := by
    apply (le_div_iff₀ hdR).2
    have hh : (d:ℝ)≤(N:ℝ)^(5/12:ℝ) := by simpa [d,Nat.cast_mul] using h12
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hN₀,show (7/12:ℝ)+5/12=1 by norm_num,Real.rpow_one]
  have hXN : X≤N := div_le_self hN₀.le hd₁
  have hXbig : max X₀ 600≤X := hThreshold.trans hXp
  have hX600 : 600≤X := (le_max_right _ _).trans hXbig
  have hX0 : 0<X := by linarith
  have hconst := hX₀ X ((le_max_left _ _).trans hXbig)
  obtain ⟨⟨hz₁,hzL,hzS,hzlog⟩,hz₀⟩ := hconst
  change 1≤z at hz₁
  change (z:ℝ)≤X^(49/100:ℝ) at hzL
  change 3*(z:ℝ)≤X at hzS
  change (489/1000:ℝ)*Real.log X≤Real.log (z:ℝ) at hzlog
  have hND : 3*d≤N := by
    have h := (le_div_iff₀ hdR).mp (by linarith : (3:ℝ)≤X)
    exact_mod_cast h
  have hzSmall : 3*d*z≤N := by
    have h := (le_div_iff₀ hdR).mp hzS
    have h' : ((3:ℕ)*d*z:ℕ) ≤ N := by exact_mod_cast (show 3*(d:ℝ)*z≤N by nlinarith only [h])
    exact h'
  have hzlN : Real.log (z:ℝ) ≤ Real.log (N:ℝ) := by
    apply Real.log_le_log (by exact_mod_cast (show 0<z from hz₁))
    have hx1 : 1≤X := by linarith
    have hzX := hzL.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (49/100:ℝ)≤1))
    rw [Real.rpow_one] at hzX
    exact hzX.trans hXN
  have hzlogN : (57/200:ℝ)*Real.log (N:ℝ)≤Real.log (z:ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN₀ _) hXp
    rw [Real.log_rpow hN₀] at hh
    change 1≤Real.log (N:ℝ) at hLog
    linarith only [hh,hzlog,hLog]
  have hErr : (z:ℝ)^2*(1+Real.log (z:ℝ))^4 ≤ (1/2:ℝ)*dO*singular N*X/Real.log (N:ℝ)^2 := by
    let l := Real.log (N:ℝ)
    change 1≤l at hLog
    have hzlog0 : 0≤Real.log (z:ℝ) := Real.log_nonneg (by exact_mod_cast hz₁)
    have hL4 : (1+Real.log (z:ℝ))^4≤(2*l)^4 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hzlN,hLog]
    have hz2 : (z:ℝ)^2≤X^(98/100:ℝ) := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤(z:ℝ)) hzL 2
      rw [←Real.rpow_mul_natCast hX0.le,
        show (49/100:ℝ)*(↑(2:ℕ):ℝ)=98/100 by norm_num] at hh
      exact hh
    have hXp' : (N:ℝ)^(7/600:ℝ) ≤ X^(2/100:ℝ) := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hN₀.le _) hXp (by norm_num : (0:ℝ)≤2/100)
      rw [←Real.rpow_mul hN₀.le, show (7/12:ℝ)*(2/100)=7/600 by norm_num] at hh
      exact hh
    have hExp : X^(98/100:ℝ)*X^(2/100:ℝ)=X := by
      rw [←Real.rpow_add hX0,show (98/100:ℝ)+2/100=1 by norm_num,Real.rpow_one]
    have hK : 0<dO := qQ
    have hl : 0<l := by linarith
    have hAbs : 16*l^6 ≤ (1/2:ℝ)*dO*X^(2/100:ℝ) :=
      hSmall.trans (mul_le_mul_of_nonneg_left hXp' (by positivity))
    apply (le_div_iff₀ (pow_pos hl 2)).2
    calc
      _ ≤ (X^(98/100:ℝ)*(2*l)^4)*l^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hz2 hL4 (by positivity) (by positivity)) (sq_nonneg _)
      _ = X^(98/100:ℝ)*(16*l^6) := by ring
      _ ≤ X^(98/100:ℝ)*((1/2:ℝ)*dO*X^(2/100:ℝ)) := mul_le_mul_of_nonneg_left hAbs (by positivity)
      _ = (1/2:ℝ)*dO*X := by
        calc
          _ = (1/2:ℝ)*dO*(X^(98/100:ℝ)*X^(2/100:ℝ)) := by ring
          _ = _ := by rw [hExp]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (P7 N) (show 0≤(1/2:ℝ)*dO*X by positivity)
        convert hh using 1 <;> ring
  have hEven := even_iff_two_dvd.mp he
  by_cases hQ : (thinTripleFiber N d).Nonempty
  · have hc := thinFiber_nonempty_coprime hND hQ
    have hpbig : 1000≤a.1 := by
      by_contra! hh
      have hu := Nat.pow_le_pow_left hh.le 5
      omega
    have hS := thinFiber_singular_le (by omega : N≠0) hp hq hpbig (hpbig.trans hord.le) hord.ne hc
    have hdDen := hZ₀ z hz₀ (N*d) (by positivity) (dvd_mul_of_dvd_left hEven _)
    have h := thinFiber_normalization hN' hd hND hX600 hzlogN hzlN hz₁ hEven hzSmall hdDen hS hErr
    simpa [d,Nat.cast_mul] using h
  · change ((thinTripleFiber N d).card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hQ,card_empty,Nat.cast_zero]
    have hS := Qy N
    have hK := qQ
    positivity


end GoldbachFifthThinTriple
end
section
namespace GoldbachFifthThinTriple
theorem thinTripleFrozenEndpoint :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) =>
      {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧
        (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧
        x1 < (x1 - x2).minFac ^ (5 : ℕ)};
    ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 →
      ↑{x6 ∈ x1 x3 |
        have x7 : ℕ := x3 - x6;
        have x8 : ℕ := x7.minFac;
        have x9 : ℕ := (x7 / x8).minFac;
        have x10 : ℕ := x7 / x8 / x9;
        Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧
          x8 * x9 * x10 = x7 ∧ (x8 * x9) ^ (12 : ℕ) ≤ x3 ^ (5 : ℕ)}.card ≤
        (1 / 20 : ℝ) * ↑(x1 x3).card := by
  exact Filter.eventually_atTop.mp (thinTriple_final_from_fibers thinTriple_eventual_fiber_bound)

end GoldbachFifthThinTriple
end

theorem Conjectures.Cuts.Task9a36d10665c8c73aa181120c :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) =>
      {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧
        (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧
        x1 < (x1 - x2).minFac ^ (5 : ℕ)};
    ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 →
      ↑{x6 ∈ x1 x3 |
        have x7 : ℕ := x3 - x6;
        have x8 : ℕ := x7.minFac;
        have x9 : ℕ := (x7 / x8).minFac;
        have x10 : ℕ := x7 / x8 / x9;
        Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧
          x8 * x9 * x10 = x7 ∧ (x8 * x9) ^ (12 : ℕ) ≤ x3 ^ (5 : ℕ)}.card ≤
        (1 / 20 : ℝ) * ↑(x1 x3).card  :=
  GoldbachFifthThinTriple.thinTripleFrozenEndpoint
