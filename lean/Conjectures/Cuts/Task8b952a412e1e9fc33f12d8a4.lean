import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5

namespace Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4_aux

open Filter Finset GoldbachRoughFifth OAI.LargePrimeGaps
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

noncomputable section

/-! ### Section 1: Parameters, Sieve Primorials, and Asymptotics -/

def uEnd (N H : ℕ) : ℕ := min H (N - 2)

noncomputable def dLvl (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (81 / 200 : ℝ)⌋₊

noncomputable def zCut (N : ℕ) : ℕ := ⌈(dLvl N : ℝ) ^ (4 / 15 : ℝ)⌉₊

noncomputable def yCut (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (7 / 20 : ℝ)⌉₊

def s0 : ℝ := 15 / 4

def lamW : ℝ := 7 / 8

def dSub (N q : ℕ) : ℕ := dLvl N / q

noncomputable def ySub (N q : ℕ) : ℕ := ⌈(dSub N q : ℝ) ^ (1 / 3 : ℝ)⌉₊

def sievingPrimes (N m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun r => r.Prime ∧ ¬ (r ∣ N))

def primorialCut (N m : ℕ) : ℕ :=
  ∏ r ∈ sievingPrimes N m, r

noncomputable def sieveV (N m : ℕ) : ℝ :=
  ∏ r ∈ sievingPrimes N m, (1 - 1 / ((r : ℝ) - 1))

noncomputable def singD (N : ℕ) : ℝ :=
  ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ) - 1) / ((t : ℝ) - 2)

def qPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Ico (zCut N) (yCut N)).filter (fun q => q.Prime ∧ ¬ (q ∣ N))

noncomputable def rWeight (N q : ℕ) : ℝ :=
  lamW * (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ))

def windowPrimes (N H : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (uEnd N H)).filter Nat.Prime

def roughHits (N H : ℕ) : Finset ℕ :=
  (windowPrimes N H).filter (fun p => (N - p).Coprime (primorialCut N (zCut N)))

def qHits (N H q : ℕ) : Finset ℕ :=
  (roughHits N H).filter (fun p => q ∣ N - p)

def targetG (N H : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (0 + H)).filter (fun p =>
    p.Prime ∧ ((N - p).Prime ∨ ((N - p).minFac.Prime ∧ ((N - p) / (N - p).minFac).Prime)))

def targetT (N H : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (0 + H)).filter (fun p =>
    p.Prime ∧ ∃ q ∈ Finset.range (N + 1), ∃ r ∈ Finset.range (N + 1), ∃ s ∈ Finset.range (N + 1),
      q.Prime ∧ r.Prime ∧ s.Prime ∧ N - p = q * r * s ∧
      N ^ 73 ≤ q ^ 800 ∧ N ^ 73 ≤ r ^ 800 ∧ N ^ 73 ≤ s ^ 800)

def nonSqfreeHits (N H : ℕ) : Finset ℕ :=
  (roughHits N H).filter (fun p => ¬ (p ∣ N) ∧ ¬ Squarefree (N - p))

theorem primorialCut_squarefree (N m : ℕ) : Squarefree (primorialCut N m) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.1.squarefree

theorem primorialCut_pos (N m : ℕ) : 0 < primorialCut N m :=
  Nat.pos_of_ne_zero (primorialCut_squarefree N m).ne_zero

theorem primorialCut_coprime_N (N m : ℕ) : (primorialCut N m).Coprime N := by
  rw [primorialCut, Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨_, hp, hnd⟩ := mem_filter.mp hq
  exact hp.coprime_iff_not_dvd.mpr hnd

theorem primorialCut_factors (N m : ℕ) :
    (primorialCut N m).primeFactors = sievingPrimes N m := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hmem).2.1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(mem_filter.mp hq).2.1, Finset.dvd_prod_of_mem _ hq,
      (primorialCut_squarefree N m).ne_zero⟩

theorem sievingPrimes_mono {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sievingPrimes N m₁ ⊆ sievingPrimes N m₂ := by
  intro r hr
  obtain ⟨hm, hp, hnd⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hm) h), hp, hnd⟩

theorem primorialCut_dvd_mono {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    primorialCut N m₁ ∣ primorialCut N m₂ :=
  Finset.prod_dvd_prod_of_subset _ _ _ (sievingPrimes_mono h)

theorem mem_sievingPrimes_gt_two {N m r : ℕ} (he : Even N) (hr : r ∈ sievingPrimes N m) :
    r.Prime ∧ 2 < r ∧ r < m ∧ ¬ (r ∣ N) := by
  obtain ⟨hm, hp, hnd⟩ := mem_filter.mp hr
  have hne : r ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp he)
  have h2 := hp.two_le
  exact ⟨hp, by omega, mem_range.mp hm, hnd⟩

theorem sieveV_pos {N m : ℕ} (he : Even N) : 0 < sieveV N m := by
  apply Finset.prod_pos
  intro r hr
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by
    have := (mem_sievingPrimes_gt_two he hr).2.1
    exact_mod_cast (show 3 ≤ r by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem ySub_le_zCut {N q : ℕ} (hd : 1 ≤ dLvl N) (hq : zCut N ≤ q) :
    ySub N q ≤ zCut N := by
  have hdR : (1 : ℝ) ≤ (dLvl N : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (dLvl N : ℝ) := by linarith
  have hzpow : (dLvl N : ℝ) ^ (4 / 15 : ℝ) ≤ (zCut N : ℝ) := Nat.le_ceil _
  have hzpos : (0 : ℝ) < (zCut N : ℝ) := (Real.rpow_pos_of_pos hdpos _).trans_le hzpow
  have hqR : (zCut N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := hzpos.trans_le hqR
  have hsub_le : (dSub N q : ℝ) ≤ (dLvl N : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hdiv_le : (dLvl N : ℝ) / (q : ℝ) ≤ (dLvl N : ℝ) ^ (11 / 15 : ℝ) := by
    calc
      (dLvl N : ℝ) / (q : ℝ) ≤ (dLvl N : ℝ) / (dLvl N : ℝ) ^ (4 / 15 : ℝ) := by
        exact div_le_div_of_nonneg_left hdpos.le (Real.rpow_pos_of_pos hdpos _)
          (hzpow.trans hqR)
      _ = (dLvl N : ℝ) ^ (1 - 4 / 15 : ℝ) := by
        rw [Real.rpow_sub hdpos, Real.rpow_one]
      _ = (dLvl N : ℝ) ^ (11 / 15 : ℝ) := by norm_num
  have hcube : (dSub N q : ℝ) ^ (1 / 3 : ℝ) ≤ (zCut N : ℝ) := by
    calc
      (dSub N q : ℝ) ^ (1 / 3 : ℝ) ≤ ((dLvl N : ℝ) ^ (11 / 15 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hsub_le.trans hdiv_le) (by norm_num)
      _ = (dLvl N : ℝ) ^ (11 / 45 : ℝ) := by
        rw [← Real.rpow_mul hdpos.le]; norm_num
      _ ≤ (dLvl N : ℝ) ^ (4 / 15 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdR (by norm_num)
      _ ≤ (zCut N : ℝ) := hzpow
  exact Nat.ceil_le.mpr hcube

theorem coprime_q_primorial_ySub {N q : ℕ} (hd : 1 ≤ dLvl N) (hq : q ∈ qPrimes N) :
    q.Coprime (primorialCut N (ySub N q)) := by
  obtain ⟨hI, hpr, _⟩ := mem_filter.mp hq
  have hzq : zCut N ≤ q := (mem_Ico.mp hI).1
  have hyz : ySub N q ≤ zCut N := ySub_le_zCut hd hzq
  rw [Nat.Prime.coprime_iff_not_dvd hpr]
  intro hdvd
  have hmem : q ∈ sievingPrimes N (ySub N q) := by
    rw [← primorialCut_factors]
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, (primorialCut_squarefree N _).ne_zero⟩
  have hlt := mem_range.mp (mem_filter.mp hmem).1
  omega

theorem rWeight_bounds {N q : ℕ} (hy : 2 ≤ yCut N) (hq : q ∈ qPrimes N) :
    0 ≤ rWeight N q ∧ rWeight N q ≤ lamW := by
  obtain ⟨hI, hpr, _⟩ := mem_filter.mp hq
  have hqy : q < yCut N := (mem_Ico.mp hI).2
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.pos
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.one_le
  have hy1 : (1 : ℝ) < (yCut N : ℝ) := by exact_mod_cast (show 1 < yCut N by omega)
  have hlogy : 0 < Real.log (yCut N : ℝ) := Real.log_pos hy1
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlogle : Real.log (q : ℝ) ≤ Real.log (yCut N : ℝ) :=
    Real.log_le_log hqpos (by exact_mod_cast hqy.le)
  have hdiv0 : 0 ≤ Real.log (q : ℝ) / Real.log (yCut N : ℝ) := div_nonneg hlogq0 hlogy.le
  have hdiv1 : Real.log (q : ℝ) / Real.log (yCut N : ℝ) ≤ 1 := (div_le_one hlogy).mpr hlogle
  unfold rWeight lamW
  constructor <;> linarith

theorem eventually_rpow_ratio_ge (δ c : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop c

theorem eventually_params :
    ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧
      2 ≤ dLvl N ∧
      2 ≤ zCut N ∧
      zCut N < yCut N ∧
      yCut N < N ∧
      (N : ℝ) ^ (404 / 1000 : ℝ) ≤ (dLvl N : ℝ) ∧
      (dLvl N : ℝ) ≤ (N : ℝ) ^ (81 / 200 : ℝ) ∧
      (N : ℝ) ^ (106 / 1000 : ℝ) < (zCut N : ℝ) ∧
      (zCut N : ℝ) ≤ (N : ℝ) ^ (109 / 1000 : ℝ) ∧
      (N : ℝ) ^ (7 / 20 : ℝ) ≤ (yCut N : ℝ) ∧
      (yCut N : ℝ) < (N : ℝ) ^ (356 / 1000 : ℝ) ∧
      N ^ 73 ≤ (zCut N) ^ 800 ∧
      N < (zCut N) ^ 10 := by
  filter_upwards [
    eventually_ge_atTop (100 : ℕ),
    eventually_rpow_ratio_ge (1 / 1000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (1 / 1000 : ℝ) 10 (by norm_num),
    eventually_rpow_ratio_ge (6 / 1000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (2 / 1000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (1 / 10 : ℝ) 10 (by norm_num)
  ] with N hN100 h1 h10 h6 h2 h10b
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hd_hi : (dLvl N : ℝ) ≤ (N : ℝ) ^ (81 / 200 : ℝ) := Nat.floor_le (by positivity)
  have hd_lo : (N : ℝ) ^ (404 / 1000 : ℝ) ≤ (dLvl N : ℝ) := by
    have hf : (N : ℝ) ^ (81 / 200 : ℝ) < (dLvl N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsplit : (N : ℝ) ^ (81 / 200 : ℝ) = (N : ℝ) ^ (404 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (404 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    nlinarith [h1, hsplit, hf, hge1]
  have hd_ge2 : 2 ≤ dLvl N := by
    have hge2 : (2 : ℝ) ≤ (dLvl N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) ^ (404 / 1000 : ℝ) :=
        le_trans (by linarith : (2 : ℝ) ≤ 4) (h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
      linarith
    exact_mod_cast hge2
  have hz_lo : (N : ℝ) ^ (106 / 1000 : ℝ) < (zCut N : ℝ) := by
    have hceil : (dLvl N : ℝ) ^ (4 / 15 : ℝ) ≤ (zCut N : ℝ) := Nat.le_ceil _
    have hpow : (N : ℝ) ^ (1616 / 15000 : ℝ) ≤ (dLvl N : ℝ) ^ (4 / 15 : ℝ) := by
      calc
        (N : ℝ) ^ (1616 / 15000 : ℝ) = ((N : ℝ) ^ (404 / 1000 : ℝ)) ^ (4 / 15 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (dLvl N : ℝ) ^ (4 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) hd_lo (by norm_num)
    have hlt : (N : ℝ) ^ (106 / 1000 : ℝ) < (N : ℝ) ^ (1616 / 15000 : ℝ) := by
      have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      exact Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num)
    exact hlt.trans_le (hpow.trans hceil)
  have hz_hi : (zCut N : ℝ) ≤ (N : ℝ) ^ (109 / 1000 : ℝ) := by
    have hceil : (zCut N : ℝ) < (dLvl N : ℝ) ^ (4 / 15 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow : (dLvl N : ℝ) ^ (4 / 15 : ℝ) ≤ (N : ℝ) ^ (27 / 250 : ℝ) := by
      calc
        (dLvl N : ℝ) ^ (4 / 15 : ℝ) ≤ ((N : ℝ) ^ (81 / 200 : ℝ)) ^ (4 / 15 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hd_hi (by norm_num)
        _ = (N : ℝ) ^ (27 / 250 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    have hsplit : (N : ℝ) ^ (109 / 1000 : ℝ) = (N : ℝ) ^ (27 / 250 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (27 / 250 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    nlinarith [h1, hsplit, hceil, hpow, hge1]
  have hz_ge2 : 2 ≤ zCut N := by
    have : (2 : ℝ) ≤ (zCut N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) ^ (106 / 1000 : ℝ) :=
        le_trans (by linarith : (2 : ℝ) ≤ 4) (h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
      linarith
    exact_mod_cast this
  have hy_lo : (N : ℝ) ^ (7 / 20 : ℝ) ≤ (yCut N : ℝ) := Nat.le_ceil _
  have hy_hi : (yCut N : ℝ) < (N : ℝ) ^ (356 / 1000 : ℝ) := by
    have hceil : (yCut N : ℝ) < (N : ℝ) ^ (7 / 20 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsplit : (N : ℝ) ^ (356 / 1000 : ℝ) = (N : ℝ) ^ (7 / 20 : ℝ) * (N : ℝ) ^ (6 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 20 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    nlinarith [h6, hsplit, hceil, hge1]
  have hzy : zCut N < yCut N := by
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have : (zCut N : ℝ) < (yCut N : ℝ) :=
      hz_hi.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num : (109 / 1000 : ℝ) < 7 / 20)).trans_le hy_lo)
    exact_mod_cast this
  have hyN : yCut N < N := by
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have : (yCut N : ℝ) < (N : ℝ) := by
      refine hy_hi.trans ?_
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num : (356 / 1000 : ℝ) < 1)
    exact_mod_cast this
  have h73 : N ^ 73 ≤ (zCut N) ^ 800 := by
    have hR : ((N ^ 73 : ℕ) : ℝ) ≤ (((zCut N) ^ 800 : ℕ) : ℝ) := by
      push_cast
      calc
        (N : ℝ) ^ (73 : ℕ) = (N : ℝ) ^ (73 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (N : ℝ) ^ (848 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = ((N : ℝ) ^ (106 / 1000 : ℝ)) ^ (800 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
        _ = ((N : ℝ) ^ (106 / 1000 : ℝ)) ^ (800 : ℕ) := Real.rpow_natCast _ _
        _ ≤ (zCut N : ℝ) ^ (800 : ℕ) := pow_le_pow_left₀ (by positivity) hz_lo.le 800
    exact_mod_cast hR
  have h10z : N < (zCut N) ^ 10 := by
    have hR : (N : ℝ) < (((zCut N) ^ 10 : ℕ) : ℝ) := by
      push_cast
      calc
        (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ (106 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = ((N : ℝ) ^ (106 / 1000 : ℝ)) ^ (10 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
        _ = ((N : ℝ) ^ (106 / 1000 : ℝ)) ^ (10 : ℕ) := Real.rpow_natCast _ _
        _ < (zCut N : ℝ) ^ (10 : ℕ) := pow_lt_pow_left₀ hz_lo (by positivity) (by norm_num)
    exact_mod_cast hR
  exact ⟨hN100, hd_ge2, hz_ge2, hzy, hyN, hd_lo, hd_hi, hz_lo, hz_hi, hy_lo, hy_hi, h73, h10z⟩

theorem eventually_dSub_large (D₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ qPrimes N,
      D₀ ≤ dSub N q ∧ 2 ≤ dSub N q ∧ 2 ≤ ySub N q ∧ ySub N q < dSub N q ∧
      (1 / 100 : ℝ) * Real.log (N : ℝ) ≤ Real.log (ySub N q : ℝ) := by
  filter_upwards [
    eventually_params,
    eventually_rpow_ratio_ge (48 / 1000 : ℝ) ((max D₀ 10 : ℕ) + 2 : ℝ) (by norm_num),
    eventually_rpow_ratio_ge (18 / 1000 : ℝ) 4 (by norm_num)
  ] with N hP hbig hgap
  obtain ⟨hN100, _, _, _, _, hd_lo, _, _, _, _, hy_hi, _, _⟩ := hP
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  intro q hq
  obtain ⟨hI, hpr, _⟩ := mem_filter.mp hq
  have hqy : (q : ℝ) < (N : ℝ) ^ (356 / 1000 : ℝ) :=
    lt_trans (by exact_mod_cast (mem_Ico.mp hI).2) hy_hi
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.pos
  have hdiv : (N : ℝ) ^ (48 / 1000 : ℝ) ≤ (dLvl N : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    calc
      (N : ℝ) ^ (48 / 1000 : ℝ) * (q : ℝ)
          ≤ (N : ℝ) ^ (48 / 1000 : ℝ) * (N : ℝ) ^ (356 / 1000 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (404 / 1000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (dLvl N : ℝ) := hd_lo
  have hsubR : (N : ℝ) ^ (48 / 1000 : ℝ) - 1 < (dSub N q : ℝ) := by
    have hfl : (dLvl N : ℝ) / (q : ℝ) < (dSub N q : ℝ) + 1 := by
      have h1 : dLvl N < (dLvl N / q + 1) * q := by
        have := Nat.div_add_mod (dLvl N) q
        have := Nat.mod_lt (dLvl N) hpr.pos
        nlinarith
      have h1R : (dLvl N : ℝ) < ((dSub N q : ℝ) + 1) * (q : ℝ) := by
        unfold dSub
        exact_mod_cast h1
      exact (div_lt_iff₀ hqpos).mpr h1R
    linarith
  have hd_ge_max : max D₀ 10 ≤ dSub N q := by
    have : ((max D₀ 10 : ℕ) : ℝ) ≤ (dSub N q : ℝ) := by linarith
    exact_mod_cast this
  have hd_D0 : D₀ ≤ dSub N q := le_trans (le_max_left _ _) hd_ge_max
  have hd_10 : 10 ≤ dSub N q := le_trans (le_max_right _ _) hd_ge_max
  have hd_2 : 2 ≤ dSub N q := by omega
  have hy_ge2 : 2 ≤ ySub N q := by
    have h1 : (1 : ℝ) < (dSub N q : ℝ) ^ (1 / 3 : ℝ) := by
      have : (1 : ℝ) < (dSub N q : ℝ) := by exact_mod_cast (show 1 < dSub N q by omega)
      exact Real.one_lt_rpow this (by norm_num)
    have h2 : (1 : ℝ) < (ySub N q : ℝ) := h1.trans_le (Nat.le_ceil _)
    have h3 : 1 < ySub N q := by exact_mod_cast h2
    omega
  have hy_lt : ySub N q < dSub N q := by
    have hdR : (10 : ℝ) ≤ (dSub N q : ℝ) := by exact_mod_cast hd_10
    have hcube : (dSub N q : ℝ) ^ (1 / 3 : ℝ) + 1 < (dSub N q : ℝ) := by
      have hle : (dSub N q : ℝ) ^ (1 / 3 : ℝ) ≤ (dSub N q : ℝ) / 2 := by
        have hpos : (0 : ℝ) < (dSub N q : ℝ) := by linarith
        have h3 : ((dSub N q : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((dSub N q : ℝ) / 2) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          norm_num
          have hsq : (8 : ℝ) ≤ (dSub N q : ℝ) ^ 2 := by nlinarith
          have hcube' : 8 * (dSub N q : ℝ) ≤ (dSub N q : ℝ) ^ 3 := by
            calc
              8 * (dSub N q : ℝ) ≤ (dSub N q : ℝ) ^ 2 * (dSub N q : ℝ) :=
                mul_le_mul_of_nonneg_right hsq hpos.le
              _ = (dSub N q : ℝ) ^ 3 := by ring
          linarith [show ((dSub N q : ℝ) / 2) ^ 3 = (dSub N q : ℝ) ^ 3 / 8 by ring]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h3
      linarith
    have hc : (ySub N q : ℝ) < (dSub N q : ℝ) :=
      (Nat.ceil_lt_add_one (by positivity)).trans hcube
    exact_mod_cast hc
  have hlog : (1 / 100 : ℝ) * Real.log (N : ℝ) ≤ Real.log (ySub N q : ℝ) := by
    have h30 : (N : ℝ) ^ (30 / 1000 : ℝ) ≤ (dSub N q : ℝ) := by
      have hsp : (N : ℝ) ^ (48 / 1000 : ℝ) = (N : ℝ) ^ (30 / 1000 : ℝ) * (N : ℝ) ^ (18 / 1000 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (30 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      nlinarith [hgap, hsp, hsubR, hge1]
    have hyN : (N : ℝ) ^ (1 / 100 : ℝ) ≤ (ySub N q : ℝ) := by
      calc
        (N : ℝ) ^ (1 / 100 : ℝ) = ((N : ℝ) ^ (30 / 1000 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (dSub N q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h30 (by norm_num)
        _ ≤ (ySub N q : ℝ) := Nat.le_ceil _
    calc
      (1 / 100 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (1 / 100 : ℝ)) := by
        rw [Real.log_rpow hNpos]
      _ ≤ Real.log (ySub N q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hyN
  exact ⟨hd_D0, hd_2, hy_ge2, hy_lt, hlog⟩

theorem eventually_uEnd_bounds (x₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, H ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
      x₀ ≤ (uEnd N H : ℝ) ∧
      (H : ℝ) / 2 ≤ (uEnd N H : ℝ) ∧
      (uEnd N H : ℝ) ≤ (H : ℝ) ∧
      uEnd N H ≤ N - 2 ∧
      (N : ℝ) ^ (1 / 2 : ℝ) ≤ (uEnd N H : ℝ) ∧
      dLvl N ≤ ⌊(uEnd N H : ℝ) ^ (497 / 1000 : ℝ)⌋₊ ∧
      (dLvl N : ℝ) * (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)) ≤
        (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hlog : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 1000))
  filter_upwards [
    eventually_ge_atTop (100 : ℕ),
    eventually_rpow_ratio_ge (817 / 1000 : ℝ) (max 10 (2 * x₀ + 4)) (by norm_num),
    eventually_rpow_ratio_ge (317 / 1000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (1049 / 1000000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (25 / 10000 : ℝ) 10 (by norm_num),
    hlog
  ] with N hN100 hbig h317 h497 h25 hlogN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  intro H hHN hHlen
  have hH_big : max 10 (2 * x₀ + 4) ≤ (H : ℝ) := hbig.trans hHlen
  have hH10 : 10 ≤ H := by
    have : (10 : ℝ) ≤ (H : ℝ) := (le_max_left _ _).trans hH_big
    exact_mod_cast this
  have hu_le_H : uEnd N H ≤ H := Nat.min_le_left _ _
  have hu_le_N2 : uEnd N H ≤ N - 2 := Nat.min_le_right _ _
  have hu_ge_Hsub2 : H - 2 ≤ uEnd N H := by
    unfold uEnd
    omega
  have hu_ge_half : (H : ℝ) / 2 ≤ (uEnd N H : ℝ) := by
    have : (H : ℝ) - 2 ≤ (uEnd N H : ℝ) := by
      have : H ≤ uEnd N H + 2 := by omega
      have hR : (H : ℝ) ≤ (uEnd N H : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hH10R : (10 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH10
    linarith
  have hu_ge_x0 : x₀ ≤ (uEnd N H : ℝ) := by
    have : 2 * x₀ + 4 ≤ (H : ℝ) := (le_max_right _ _).trans hH_big
    linarith
  have hu_ge_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (uEnd N H : ℝ) := by
    have hsp : (N : ℝ) ^ (817 / 1000 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (317 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    nlinarith [h317, hsp, hHlen, hu_ge_half, hge1]
  have hu_pos : (0 : ℝ) < (uEnd N H : ℝ) := (Real.rpow_pos_of_pos hNpos _).trans_le hu_ge_sqrt
  have hu_ge1 : (1 : ℝ) ≤ (uEnd N H : ℝ) := (Real.one_le_rpow hN1 (by norm_num)).trans hu_ge_sqrt
  have hd_le_u : dLvl N ≤ ⌊(uEnd N H : ℝ) ^ (497 / 1000 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have hd_hi : (dLvl N : ℝ) ≤ (N : ℝ) ^ (81 / 200 : ℝ) := Nat.floor_le (by positivity)
    refine hd_hi.trans ?_
    have hbase : (N : ℝ) ^ (817 / 1000 : ℝ) / 2 ≤ (uEnd N H : ℝ) := by linarith
    have hpow : ((N : ℝ) ^ (817 / 1000 : ℝ) / 2) ^ (497 / 1000 : ℝ) ≤ (uEnd N H : ℝ) ^ (497 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    refine le_trans ?_ hpow
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hNpos.le]
    have h2le : (2 : ℝ) ^ (497 / 1000 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (497 / 1000 : ℝ) ≤ 1)
    rw [le_div_iff₀ (by positivity)]
    have hsp : (N : ℝ) ^ ((817 / 1000 : ℝ) * (497 / 1000 : ℝ)) =
        (N : ℝ) ^ (81 / 200 : ℝ) * (N : ℝ) ^ (1049 / 1000000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [hsp]
    have : (N : ℝ) ^ (81 / 200 : ℝ) * (2 : ℝ) ^ (497 / 1000 : ℝ) ≤ (N : ℝ) ^ (81 / 200 : ℝ) * 4 := by
      gcongr; linarith
    exact this.trans (mul_le_mul_of_nonneg_left h497 (by positivity))
  have hpp : (dLvl N : ℝ) * (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)) ≤
      (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hd_hi : (dLvl N : ℝ) ≤ (N : ℝ) ^ (81 / 200 : ℝ) := Nat.floor_le (by positivity)
    have hpsi : Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H) ≤
        2 * Real.sqrt (uEnd N H : ℝ) * Real.log (uEnd N H : ℝ) :=
      Chebyshev.psi_sub_theta_le hu_ge1
    have hlogu : Real.log (uEnd N H : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hu_pos (by exact_mod_cast (hu_le_H.trans hHN))
    have hsqrt_le : Real.sqrt (uEnd N H : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hu_pos.le (by exact_mod_cast hu_le_H) (by norm_num)
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hHhalf : (N : ℝ) ^ (817 / 2000 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (N : ℝ) ^ (817 / 2000 : ℝ) = ((N : ℝ) ^ (817 / 1000 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (H : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hHlen (by norm_num)
    have hlog3 : (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
      simpa [Real.rpow_natCast] using hlogN
    rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
    calc
      (dLvl N : ℝ) * (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)) * (Real.log (N : ℝ)) ^ 2
          ≤ (N : ℝ) ^ (81 / 200 : ℝ) * (2 * (H : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
            gcongr
            · exact sub_nonneg.mpr (Chebyshev.theta_le_psi _)
            · exact hpsi.trans (by gcongr)
      _ = 2 * (H : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (81 / 200 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
      _ ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (81 / 200 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) := by gcongr
      _ = (H : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (406 / 1000 : ℝ)) := by
            rw [← Real.rpow_add hNpos]; norm_num; ring
      _ ≤ (H : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (817 / 2000 : ℝ) := by
            gcongr
            have hsp : (N : ℝ) ^ (817 / 2000 : ℝ) = (N : ℝ) ^ (406 / 1000 : ℝ) * (N : ℝ) ^ (25 / 10000 : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            rw [hsp]
            nlinarith [h25, Real.rpow_nonneg hNpos.le (406 / 1000 : ℝ)]
      _ ≤ (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (H : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
  exact ⟨hu_ge_x0, hu_ge_half, by exact_mod_cast hu_le_H, hu_le_N2, hu_ge_sqrt, hd_le_u, hpp⟩

/-! ### Section 2: Combinatorial Richert Weighted Sieve Inequality -/

theorem cardFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ s, p) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hs a (mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hprod0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hs' p hp).ne_zero
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hap.ne_zero hprod0,
      ArithmeticFunction.cardFactors_apply_prime hap, ih hs', Finset.card_insert_of_notMem ha]
    ring

theorem cardFactors_eq_card_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hm
  conv_lhs => rw [← hprod]
  exact cardFactors_prod_primes m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)

theorem factor_ge_zCut_of_rough {N H p r : ℕ}
    (hp : p ∈ roughHits N H) (hnd : ¬ (p ∣ N)) (hr : r.Prime) (hrd : r ∣ N - p) :
    zCut N ≤ r := by
  obtain ⟨hpw, hcop⟩ := mem_filter.mp hp
  obtain ⟨hI, hpp⟩ := mem_filter.mp hpw
  have hpN : p ≤ N := by
    have h1 : p ≤ uEnd N H := (mem_Ioc.mp hI).2
    have h2 : uEnd N H ≤ N - 2 := Nat.min_le_right H (N - 2)
    omega
  by_contra hlt
  push Not at hlt
  by_cases hrN : r ∣ N
  · have hrp : r ∣ p := by
      have : r ∣ (N - p) + p := by rwa [Nat.sub_add_cancel hpN]
      exact (Nat.dvd_add_right hrd).mp this
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hrp
    exact hnd (heq ▸ hrN)
  · have hmem : r ∈ sievingPrimes N (zCut N) := mem_filter.mpr ⟨mem_range.mpr hlt, hr, hrN⟩
    have hrP : r ∣ primorialCut N (zCut N) := Finset.dvd_prod_of_mem _ hmem
    have hr1 : r ∣ 1 := by
      have h := Nat.dvd_gcd hrd hrP
      rwa [hcop] at h
    exact hr.not_dvd_one hr1

theorem omega_le_three_mem_target {N H p : ℕ}
    (hN2 : 2 ≤ N) (h73 : N ^ 73 ≤ (zCut N) ^ 800)
    (hp : p ∈ roughHits N H) (hnd : ¬ (p ∣ N))
    (hω : ArithmeticFunction.cardFactors (N - p) ≤ 3) :
    p ∈ targetG N H ∪ targetT N H := by
  obtain ⟨hpw, _⟩ := mem_filter.mp hp
  obtain ⟨hI, hpp⟩ := mem_filter.mp hpw
  have hp_le_u : p ≤ uEnd N H := (mem_Ioc.mp hI).2
  have hp_le_H : p ≤ H := hp_le_u.trans (Nat.min_le_left _ _)
  have hp_le_N2 : p ≤ N - 2 := hp_le_u.trans (Nat.min_le_right _ _)
  have hm_ge2 : 2 ≤ N - p := by omega
  have hm_ne0 : N - p ≠ 0 := by omega
  have hpIcc : p ∈ Finset.Icc 0 (0 + H) := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hlen_pos : 1 ≤ (N - p).primeFactorsList.length := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  have hlen_le : (N - p).primeFactorsList.length ≤ 3 := by
    rwa [← ArithmeticFunction.cardFactors_apply]
  interval_cases hlen : (N - p).primeFactorsList.length
  · apply mem_union_left
    refine mem_filter.mpr ⟨hpIcc, hpp, Or.inl ?_⟩
    exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
      (by rwa [ArithmeticFunction.cardFactors_apply])
  · apply mem_union_left
    refine mem_filter.mpr ⟨hpIcc, hpp, Or.inr ?_⟩
    match hl : (N - p).primeFactorsList with
    | [q, r] =>
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hprod : N - p = q * r := by
        have := Nat.prod_primeFactorsList hm_ne0
        rw [hl] at this
        simpa [mul_assoc] using this.symm
      have hmin_p : (N - p).minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_dvd : (N - p).minFac ∣ q * r := hprod ▸ Nat.minFac_dvd (N - p)
      refine ⟨hmin_p, ?_⟩
      rcases hmin_p.dvd_mul.mp hmin_dvd with hq | hr
      · have heq : (N - p).minFac = q := (Nat.prime_dvd_prime_iff_eq hmin_p hqp).mp hq
        rw [heq, hprod, Nat.mul_div_cancel_left r hqp.pos]
        exact hrp
      · have heq : (N - p).minFac = r := (Nat.prime_dvd_prime_iff_eq hmin_p hrp).mp hr
        rw [heq, hprod, Nat.mul_div_cancel q hrp.pos]
        exact hqp
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | _ :: _ :: _ :: _ => simp [hl] at hlen
  · apply mem_union_right
    refine mem_filter.mpr ⟨hpIcc, hpp, ?_⟩
    match hl : (N - p).primeFactorsList with
    | [q, r, s] =>
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hsp : s.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
      have hprod : N - p = q * r * s := by
        have := Nat.prod_primeFactorsList hm_ne0
        rw [hl] at this
        simpa [mul_assoc] using this.symm
      have hqd : q ∣ N - p := ⟨r * s, by rw [hprod]; ring⟩
      have hrd : r ∣ N - p := ⟨q * s, by rw [hprod]; ring⟩
      have hsd : s ∣ N - p := ⟨q * r, by rw [hprod]; ring⟩
      have hqz : zCut N ≤ q := factor_ge_zCut_of_rough hp hnd hqp hqd
      have hrz : zCut N ≤ r := factor_ge_zCut_of_rough hp hnd hrp hrd
      have hsz : zCut N ≤ s := factor_ge_zCut_of_rough hp hnd hsp hsd
      refine ⟨q, mem_range.mpr (by have := Nat.le_of_dvd (by omega) hqd; omega),
        r, mem_range.mpr (by have := Nat.le_of_dvd (by omega) hrd; omega),
        s, mem_range.mpr (by have := Nat.le_of_dvd (by omega) hsd; omega),
        hqp, hrp, hsp, hprod,
        h73.trans (Nat.pow_le_pow_left hqz 800),
        h73.trans (Nat.pow_le_pow_left hrz 800),
        h73.trans (Nat.pow_le_pow_left hsz 800)⟩
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | [_, _] => simp [hl] at hlen
    | _ :: _ :: _ :: _ :: _ => simp [hl] at hlen

theorem richert_weight_le_zero_of_ge_four {N H p : ℕ}
    (hN2 : 2 ≤ N) (hy2 : 2 ≤ yCut N) (hy_lo : (N : ℝ) ^ (7 / 20 : ℝ) ≤ (yCut N : ℝ))
    (hp : p ∈ roughHits N H) (hnd : ¬ (p ∣ N))
    (hsq : Squarefree (N - p)) (hω : 4 ≤ ArithmeticFunction.cardFactors (N - p)) :
    1 - ∑ q ∈ qPrimes N, (if q ∣ N - p then rWeight N q else 0) ≤ 0 := by
  obtain ⟨hpw, _⟩ := mem_filter.mp hp
  obtain ⟨hI, hpp⟩ := mem_filter.mp hpw
  have hp_le_N2 : p ≤ N - 2 := (mem_Ioc.mp hI).2.trans (Nat.min_le_right _ _)
  have hm_ge2 : 2 ≤ N - p := by omega
  have hm_le_N : N - p ≤ N := Nat.sub_le N p
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hlogy : 0 < Real.log (yCut N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < yCut N by omega))
  have hlogy_ge : (7 / 20 : ℝ) * Real.log (N : ℝ) ≤ Real.log (yCut N : ℝ) := by
    calc
      (7 / 20 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (7 / 20 : ℝ)) := by
        rw [Real.log_rpow hNpos]
      _ ≤ Real.log (yCut N : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hy_lo
  have hsub_eq : (qPrimes N).filter (fun q => q ∣ N - p) =
      (N - p).primeFactors.filter (fun q => q < yCut N) := by
    ext q
    simp only [qPrimes, mem_filter, mem_Ico, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨_, hqy⟩, hqp, _⟩, hqd⟩
      exact ⟨⟨hqp, hqd, by omega⟩, hqy⟩
    · rintro ⟨⟨hqp, hqd, _⟩, hqy⟩
      have hqz : zCut N ≤ q := factor_ge_zCut_of_rough hp hnd hqp hqd
      have hqnd : ¬ (q ∣ N) := by
        intro hqN
        have hqp_dvd : q ∣ p := by
          have : q ∣ (N - p) + p := by rwa [Nat.sub_add_cancel (by omega : p ≤ N)]
          exact (Nat.dvd_add_right hqd).mp this
        exact hnd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd ▸ hqN)
      exact ⟨⟨⟨hqz, hqy⟩, hqp, hqnd⟩, hqd⟩
  have hsum_eq :
      (∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) =
        lamW * ∑ q ∈ (N - p).primeFactors.filter (fun q => q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [← Finset.sum_filter, hsub_eq, Finset.mul_sum]
    rfl
  have htail :
      (∑ q ∈ (N - p).primeFactors, (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ))) ≤
        ∑ q ∈ (N - p).primeFactors.filter (fun q => q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (N - p).primeFactors (fun q => q < yCut N)]
    have hnonpos :
        (∑ q ∈ (N - p).primeFactors.filter (fun q => ¬ q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro q hq
      have hge : yCut N ≤ q := by
        have := (mem_filter.mp hq).2
        omega
      have hlogge : Real.log (yCut N : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < yCut N by omega)) (by exact_mod_cast hge)
      have hdivge : 1 ≤ Real.log (q : ℝ) / Real.log (yCut N : ℝ) := (one_le_div hlogy).mpr hlogge
      linarith
    linarith
  have hprod_log :
      (∑ q ∈ (N - p).primeFactors, Real.log (q : ℝ)) = Real.log ((N - p : ℕ) : ℝ) := by
    rw [← Real.log_prod]
    · congr 1
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    · intro q hq
      exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero
  have hcard4 : (4 : ℝ) ≤ ((N - p).primeFactors.card : ℝ) := by
    rw [← cardFactors_eq_card_primeFactors_of_squarefree hsq]
    exact_mod_cast hω
  have hlogm_le : Real.log ((N - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N - p by omega)) (by exact_mod_cast hm_le_N)
  have hratio_le : Real.log ((N - p : ℕ) : ℝ) / Real.log (yCut N : ℝ) ≤ 20 / 7 := by
    calc
      Real.log ((N - p : ℕ) : ℝ) / Real.log (yCut N : ℝ)
          ≤ Real.log (N : ℝ) / ((7 / 20 : ℝ) * Real.log (N : ℝ)) := by
            exact div_le_div₀ hlogN.le hlogm_le (by positivity) hlogy_ge
      _ = 20 / 7 := by field_simp
  have hfull : (8 / 7 : ℝ) ≤
      ∑ q ∈ (N - p).primeFactors, (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, hprod_log]
    linarith
  have hge1 : (1 : ℝ) ≤ ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0 := by
    rw [hsum_eq]
    have hlam : (0 : ℝ) ≤ lamW := by unfold lamW; norm_num
    calc
      (1 : ℝ) = lamW * (8 / 7 : ℝ) := by unfold lamW; norm_num
      _ ≤ lamW * ∑ q ∈ (N - p).primeFactors.filter (fun q => q < yCut N),
            (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hfull.trans htail) hlam
  linarith

theorem sum_log_primes_dvd_N_le {N H : ℕ} (hN1 : 1 ≤ N) :
    (∑ p ∈ (roughHits N H).filter (fun p => p ∣ N), Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
  have hsub : (roughHits N H).filter (fun p => p ∣ N) ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpr, hdvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hpr).1).2, hdvd, by omega⟩
  have hle1 : (∑ p ∈ (roughHits N H).filter (fun p => p ∣ N), Real.log (p : ℝ)) ≤
      ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
  have hlogprod : (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) =
      Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hprod_pos : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  have hprod_le : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  refine hle1.trans ?_
  rw [hlogprod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)

theorem weighted_sieve_combinatorial_le {N H : ℕ}
    (hN2 : 2 ≤ N) (hy2 : 2 ≤ yCut N)
    (hy_lo : (N : ℝ) ^ (7 / 20 : ℝ) ≤ (yCut N : ℝ))
    (h73 : N ^ 73 ≤ (zCut N) ^ 800) :
    (∑ p ∈ roughHits N H, Real.log (p : ℝ)) -
      (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ))) ≤
      ((targetG N H ∪ targetT N H).card : ℝ) * Real.log (N : ℝ) +
        Real.log (N : ℝ) +
        ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ) := by
  classical
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hexch :
      (∑ p ∈ roughHits N H, Real.log (p : ℝ)) -
        (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ))) =
      ∑ p ∈ roughHits N H,
        Real.log (p : ℝ) * (1 - ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) := by
    have hqsum :
        (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ))) =
          ∑ p ∈ roughHits N H,
            Real.log (p : ℝ) * (∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) := by
      calc
        (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ)))
            = ∑ q ∈ qPrimes N, ∑ p ∈ roughHits N H,
                if q ∣ N - p then Real.log (p : ℝ) * rWeight N q else 0 := by
              apply Finset.sum_congr rfl
              intro q _
              unfold qHits
              rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p _
              split_ifs <;> ring
        _ = ∑ p ∈ roughHits N H, ∑ q ∈ qPrimes N,
              if q ∣ N - p then Real.log (p : ℝ) * rWeight N q else 0 := Finset.sum_comm
        _ = ∑ p ∈ roughHits N H,
              Real.log (p : ℝ) * (∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro q _
              split_ifs <;> ring
    rw [hqsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hexch]
  have hpt : ∀ p ∈ roughHits N H,
      Real.log (p : ℝ) * (1 - ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) ≤
        (if p ∈ targetG N H ∪ targetT N H then Real.log (p : ℝ) else 0) +
        (if p ∣ N then Real.log (p : ℝ) else 0) +
        (if p ∈ nonSqfreeHits N H then Real.log (p : ℝ) else 0) := by
    intro p hp
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hw_nonneg : 0 ≤ ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0 := by
      apply Finset.sum_nonneg
      intro q hq
      split_ifs
      · exact (rWeight_bounds hy2 hq).1
      · exact le_rfl
    have hle1 : Real.log (p : ℝ) * (1 - ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) ≤
        Real.log (p : ℝ) := by
      nlinarith
    by_cases hGT : p ∈ targetG N H ∪ targetT N H
    · simp only [hGT, ↓reduceIte]
      have h1 : 0 ≤ (if p ∣ N then Real.log (p : ℝ) else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if p ∈ nonSqfreeHits N H then Real.log (p : ℝ) else 0) := by split_ifs <;> linarith
      linarith
    · by_cases hdiv : p ∣ N
      · simp only [hGT, hdiv, ↓reduceIte, zero_add]
        have h2 : 0 ≤ (if p ∈ nonSqfreeHits N H then Real.log (p : ℝ) else 0) := by split_ifs <;> linarith
        linarith
      · by_cases hsq : Squarefree (N - p)
        · have hω : 4 ≤ ArithmeticFunction.cardFactors (N - p) := by
            by_contra hlt
            push Not at hlt
            exact hGT (omega_le_three_mem_target hN2 h73 hp hdiv (by omega))
          have hW0 := richert_weight_le_zero_of_ge_four hN2 hy2 hy_lo hp hdiv hsq hω
          have hmul0 : Real.log (p : ℝ) * (1 - ∑ q ∈ qPrimes N, if q ∣ N - p then rWeight N q else 0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlogp hW0
          simp only [hGT, hdiv, ↓reduceIte, zero_add]
          have h3 : 0 ≤ (if p ∈ nonSqfreeHits N H then Real.log (p : ℝ) else 0) := by
            split_ifs
            · exact hlogp
            · exact le_rfl
          linarith
        · have hns : p ∈ nonSqfreeHits N H := mem_filter.mpr ⟨hp, hdiv, hsq⟩
          simp only [hGT, hdiv, hns, ↓reduceIte, zero_add]
          exact hle1
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at hsum
  have h1 : (∑ p ∈ roughHits N H, if p ∈ targetG N H ∪ targetT N H then Real.log (p : ℝ) else 0) ≤
      ((targetG N H ∪ targetT N H).card : ℝ) * Real.log (N : ℝ) := by
    rw [← Finset.sum_filter]
    calc
      (∑ p ∈ (roughHits N H).filter (fun p => p ∈ targetG N H ∪ targetT N H), Real.log (p : ℝ))
          ≤ ∑ _p ∈ (roughHits N H).filter (fun p => p ∈ targetG N H ∪ targetT N H), Real.log (N : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpw := (mem_filter.mp (mem_filter.mp hp).1).1
            have hpN : p ≤ N :=
              ((mem_Ioc.mp (mem_filter.mp hpw).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
            exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hpw).2.pos) (by exact_mod_cast hpN)
      _ = (((roughHits N H).filter (fun p => p ∈ targetG N H ∪ targetT N H)).card : ℝ) * Real.log (N : ℝ) := by
            simp
      _ ≤ ((targetG N H ∪ targetT N H).card : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (fun p hp => (mem_filter.mp hp).2)) hlogN
  have h2 : (∑ p ∈ roughHits N H, if p ∣ N then Real.log (p : ℝ) else 0) ≤ Real.log (N : ℝ) := by
    rw [← Finset.sum_filter]
    exact sum_log_primes_dvd_N_le (by omega)
  have h3 : (∑ p ∈ roughHits N H, if p ∈ nonSqfreeHits N H then Real.log (p : ℝ) else 0) ≤
      ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ) := by
    rw [← Finset.sum_filter]
    calc
      (∑ p ∈ (roughHits N H).filter (fun p => p ∈ nonSqfreeHits N H), Real.log (p : ℝ))
          ≤ ∑ _p ∈ (roughHits N H).filter (fun p => p ∈ nonSqfreeHits N H), Real.log (N : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpw := (mem_filter.mp (mem_filter.mp hp).1).1
            have hpN : p ≤ N :=
              ((mem_Ioc.mp (mem_filter.mp hpw).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
            exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hpw).2.pos) (by exact_mod_cast hpN)
      _ = (((roughHits N H).filter (fun p => p ∈ nonSqfreeHits N H)).card : ℝ) * Real.log (N : ℝ) := by
            simp
      _ ≤ ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (fun p hp => (mem_filter.mp hp).2)) hlogN
  linarith

theorem card_multiples_Icc_le (a b d : ℕ) (hd : 0 < d) :
    ((Finset.Icc a b).filter (fun m => d ∣ m)).card ≤ (b - a) / d + 2 := by
  have hcard : ((Finset.Icc a b).filter (fun m => d ∣ m)).card ≤ (Finset.Icc (a / d) (b / d)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / d)
    · intro m hm
      obtain ⟨hI, hdvd⟩ := mem_filter.mp hm
      obtain ⟨h1, h2⟩ := mem_Icc.mp hI
      exact mem_Icc.mpr ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (mem_filter.mp hm₁).2
      have h2 := (mem_filter.mp hm₂).2
      have e1 := Nat.mul_div_cancel' h1
      have e2 := Nat.mul_div_cancel' h2
      dsimp only at heq
      rw [← e1, ← e2, heq]
  have hIcc : (Finset.Icc (a / d) (b / d)).card ≤ (b - a) / d + 2 := by
    rw [Nat.card_Icc]
    have hdiv : b / d - a / d ≤ (b - a) / d + 1 := by
      by_cases hab : b < a
      · have hle : b / d ≤ a / d := Nat.div_le_div_right hab.le
        rw [Nat.sub_eq_zero_of_le hle]
        exact Nat.zero_le _
      · push Not at hab
        have h2 : b < ((b - a) / d + a / d + 2) * d := by
          have ha := Nat.lt_div_mul_add (a := a) hd
          have hba := Nat.lt_div_mul_add (a := b - a) hd
          have : (b - a) + a = b := Nat.sub_add_cancel hab
          nlinarith
        have h3 : b / d < (b - a) / d + a / d + 2 := (Nat.div_lt_iff_lt_mul hd).mpr h2
        generalize b / d = x at h3 ⊢
        generalize a / d = y at h3 ⊢
        generalize (b - a) / d = z at h3 ⊢
        omega
    generalize b / d = x at hdiv ⊢
    generalize a / d = y at hdiv ⊢
    generalize (b - a) / d = z at hdiv ⊢
    omega
  exact hcard.trans hIcc

theorem tail_inv_sq_le (z k : ℕ) (hz : 2 ≤ z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z + i : ℕ) : ℝ) ^ 2) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by
  have hsub : (∑ i ∈ Finset.range k, (1 : ℝ) / ((z + i : ℕ) : ℝ) ^ 2) ≤
      1 / ((z - 1 : ℕ) : ℝ) - 1 / ((z - 1 + k : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((z + k : ℕ) : ℝ) ^ 2 ≤
          1 / ((z - 1 + k : ℕ) : ℝ) - 1 / ((z - 1 + (k + 1) : ℕ) : ℝ) := by
        let x : ℝ := ((z - 1 + k : ℕ) : ℝ)
        have hx : (0 : ℝ) < x := by dsimp [x]; exact_mod_cast (show 0 < z - 1 + k by omega)
        have h1 : ((z + k : ℕ) : ℝ) = x + 1 := by dsimp [x]; exact_mod_cast (show z + k = (z - 1 + k) + 1 by omega)
        have h2 : ((z - 1 + (k + 1) : ℕ) : ℝ) = x + 1 := by dsimp [x]; exact_mod_cast (show z - 1 + (k + 1) = (z - 1 + k) + 1 by omega)
        rw [h1, h2]
        change 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1)
        field_simp
        nlinarith
      linarith
  exact hsub.trans (sub_le_self _ (by positivity))

theorem nonSqfreeHits_card_le {N H : ℕ} (hz : 2 ≤ zCut N) :
    ((nonSqfreeHits N H).card : ℝ) ≤
      (H : ℝ) / ((zCut N - 1 : ℕ) : ℝ) + 2 * (Nat.sqrt N : ℝ) + 2 := by
  classical
  let Z := zCut N
  let R := Nat.sqrt N
  let M (q : ℕ) := (Finset.Icc (N - uEnd N H) N).filter (fun m => q ^ 2 ∣ m)
  have hcover : (nonSqfreeHits N H).card ≤ ((Finset.Icc Z R).biUnion M).card := by
    apply Finset.card_le_card_of_injOn (fun p => N - p)
    · intro p hp
      obtain ⟨hpr, hnd, hnsq⟩ := mem_filter.mp hp
      obtain ⟨hpw, _⟩ := mem_filter.mp hpr
      have hp_le_u : p ≤ uEnd N H := (mem_Ioc.mp (mem_filter.mp hpw).1).2
      have hp_le_N : p ≤ N := hp_le_u.trans ((Nat.min_le_right _ _).trans (Nat.sub_le _ _))
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨q, hqp, hq2⟩ := hnsq
      have hqd : q ∣ N - p := dvd_trans (dvd_mul_right q q) hq2
      have hqZ : Z ≤ q := factor_ge_zCut_of_rough hpr hnd hqp hqd
      have hm_pos : 0 < N - p := by
        by_contra h0
        have he0 : N - p = 0 := by omega
        have hp_le_N2 : p ≤ N - 2 := hp_le_u.trans (Nat.min_le_right _ _)
        have hpp := (mem_filter.mp hpw).2
        have : p ≥ 2 := hpp.two_le
        omega
      have hq2_le : q * q ≤ N := (Nat.le_of_dvd hm_pos hq2).trans (Nat.sub_le N p)
      have hqR : q ≤ R := Nat.le_sqrt.mpr hq2_le
      refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hqZ, hqR⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_le_sub_left hp_le_u N, Nat.sub_le N p⟩, by simpa [sq] using hq2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ ≤ N := ((mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).1).2.trans
        (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
      have h2 : p₂ ≤ N := ((mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).1).2.trans
        (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
      dsimp only at heq
      omega
  have hsum : ((nonSqfreeHits N H).card : ℝ) ≤
      ∑ q ∈ Finset.Icc Z R, ((H : ℝ) / (q : ℝ) ^ 2 + 2) := by
    have h1 : (nonSqfreeHits N H).card ≤ ∑ q ∈ Finset.Icc Z R, (M q).card :=
      hcover.trans card_biUnion_le
    have h2 : ((nonSqfreeHits N H).card : ℝ) ≤ ∑ q ∈ Finset.Icc Z R, ((M q).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans (Finset.sum_le_sum fun q hq => ?_)
    have hqpos : 0 < q ^ 2 := by
      have hqZ : 2 ≤ q := le_trans hz (mem_Icc.mp hq).1
      positivity
    have hmc : (M q).card ≤ (N - (N - uEnd N H)) / q ^ 2 + 2 :=
      card_multiples_Icc_le (N - uEnd N H) N (q ^ 2) hqpos
    have hsubH : N - (N - uEnd N H) ≤ H := by
      have : uEnd N H ≤ H := Nat.min_le_left _ _
      omega
    have hmcH : (M q).card ≤ H / q ^ 2 + 2 := hmc.trans (Nat.add_le_add_right (Nat.div_le_div_right hsubH) 2)
    have hR : ((M q).card : ℝ) ≤ ((H / q ^ 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hmcH
    have hdiv : ((H / q ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) ^ 2 := by
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    linarith
  rw [Finset.sum_add_distrib] at hsum
  have hterm1 : (∑ q ∈ Finset.Icc Z R, (H : ℝ) / (q : ℝ) ^ 2) ≤ (H : ℝ) / ((Z - 1 : ℕ) : ℝ) := by
    have hfac : (∑ q ∈ Finset.Icc Z R, (H : ℝ) / (q : ℝ) ^ 2) =
        (H : ℝ) * ∑ q ∈ Finset.Icc Z R, (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hfac]
    by_cases hZR : R < Z
    · have hempty : Finset.Icc Z R = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, mul_zero]
      positivity
    · push Not at hZR
      have hre : (∑ q ∈ Finset.Icc Z R, (1 : ℝ) / (q : ℝ) ^ 2) =
          ∑ i ∈ Finset.range (R + 1 - Z), (1 : ℝ) / ((Z + i : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun q _ => q - Z) ?_ ?_ ?_ ?_
        · intro q hq
          have := mem_Icc.mp hq
          exact mem_range.mpr (by omega)
        · intro q₁ hq₁ q₂ hq₂ heq
          have := mem_Icc.mp hq₁
          have := mem_Icc.mp hq₂
          omega
        · intro i hi
          refine ⟨Z + i, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, by omega⟩
        · intro q hq
          have := mem_Icc.mp hq
          congr 2
          exact_mod_cast (show q = Z + (q - Z) by omega)
      rw [hre]
      have ht := tail_inv_sq_le Z (R + 1 - Z) hz
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H)
  have hterm2 : (∑ _q ∈ Finset.Icc Z R, (2 : ℝ)) ≤ 2 * (R : ℝ) + 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have : (R + 1 - Z : ℕ) ≤ R + 1 := by omega
    have hR : ((R + 1 - Z : ℕ) : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast this
    linarith
  linarith

/-! ### Section 3: Lower Linear Sieve for `roughHits` -/

noncomputable def mainSieve (N H : ℕ) (he : Even N) : BoundingSieve where
  support := (windowPrimes N H).image (fun p => N - p)
  prodPrimes := primorialCut N (zCut N)
  prodPrimes_squarefree := primorialCut_squarefree N (zCut N)
  weights m := Real.log ((N - m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := (uEnd N H : ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ sievingPrimes N (zCut N) := by
      rw [← primorialCut_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (primorialCut_squarefree N _).ne_zero⟩
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (mem_sievingPrimes_gt_two he hm).2.1
      exact_mod_cast (show 3 ≤ p by omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

theorem reflect_inj_window (N H : ℕ) : Set.InjOn (fun p => N - p) (windowPrimes N H) := by
  intro p hp q hq heq
  have hpN : p ≤ N := ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
  have hqN : q ≤ N := ((mem_Ioc.mp (mem_filter.mp hq).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
  dsimp only at heq
  omega

theorem mainSieve_siftedSum (N H : ℕ) (he : Even N) :
    (mainSieve N H he).siftedSum = ∑ p ∈ roughHits N H, Real.log (p : ℝ) := by
  change (∑ m ∈ (windowPrimes N H).image (fun p => N - p),
    if (primorialCut N (zCut N)).Coprime m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (reflect_inj_window N H)]
  unfold roughHits
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN : p ≤ N := ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hpN]
  exact ite_congr (propext Nat.coprime_comm) (fun _ => rfl) (fun _ => rfl)

theorem mainSieve_multSum (N H d : ℕ) (he : Even N) :
    (mainSieve N H he).multSum d = bvAPMass bvPrimeWeight 0 (uEnd N H) d N := by
  change (∑ m ∈ (windowPrimes N H).image (fun p => N - p),
    if d ∣ m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (reflect_inj_window N H)]
  unfold windowPrimes bvAPMass bvPrimeWeight
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN : p ≤ N := ((mem_Ioc.mp hp).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
  have hmod : d ∣ N - p ↔ p % d = N % d := (Nat.modEq_iff_dvd' hpN).symm
  by_cases hpr : p.Prime
  · by_cases hdiv : d ∣ N - p
    · simp [hpr, hdiv, hmod.mp hdiv, Nat.sub_sub_self hpN]
    · have hnd : ¬ (p % d = N % d) := fun h => hdiv (hmod.mpr h)
      simp [hpr, hdiv, hnd]
  · simp [hpr]

theorem bvAPMass_vonMangoldt_eq_residuePrefix (u d a : ℕ) :
    bvAPMass ArithmeticFunction.vonMangoldt 0 u d a =
      residuePrefix ArithmeticFunction.vonMangoldt u d (a % d) := rfl

theorem bv_prefix_prime_error_le {u d N : ℕ} (hd : 0 < d) (hcop : d.Coprime N) :
    |bvAPMass bvPrimeWeight 0 u d N - (u : ℝ) / (d.totient : ℝ)| ≤
      (endpointError (u : ℝ) d : ℝ) + (Chebyshev.psi u - Chebyshev.theta u) := by
  have hgap := bvAPMass_primePower_gap (x := 0) (y := u) (N := u) le_rfl d N
  have hcop_mod : Nat.Coprime (N % d) d := (ZMod.coprime_mod_iff_coprime N d).mpr hcop.symm
  have hE : |bvAPMass ArithmeticFunction.vonMangoldt 0 u d N - (u : ℝ) / (d.totient : ℝ)| ≤
      (endpointError (u : ℝ) d : ℝ) := by
    rw [bvAPMass_vonMangoldt_eq_residuePrefix]
    exact endpointClassError_le u (Nat.mod_lt N hd) hcop_mod
  calc
    |bvAPMass bvPrimeWeight 0 u d N - (u : ℝ) / (d.totient : ℝ)|
        = |(bvAPMass ArithmeticFunction.vonMangoldt 0 u d N - (u : ℝ) / (d.totient : ℝ)) -
            (bvAPMass ArithmeticFunction.vonMangoldt 0 u d N - bvAPMass bvPrimeWeight 0 u d N)| := by
          congr 1; ring
    _ ≤ |bvAPMass ArithmeticFunction.vonMangoldt 0 u d N - (u : ℝ) / (d.totient : ℝ)| +
        |bvAPMass ArithmeticFunction.vonMangoldt 0 u d N - bvAPMass bvPrimeWeight 0 u d N| := abs_sub _ _
    _ ≤ (endpointError (u : ℝ) d : ℝ) + (Chebyshev.psi u - Chebyshev.theta u) := by
          rw [abs_of_nonneg hgap.1]
          exact add_le_add hE hgap.2

theorem mainSieve_rem_abs_le {N H d : ℕ} (he : Even N) (hd : d ∣ primorialCut N (zCut N)) :
    |(mainSieve N H he).rem d| ≤
      (endpointError (uEnd N H : ℝ) d : ℝ) + (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)) := by
  rw [BoundingSieve.rem, mainSieve_multSum]
  have hnu : (mainSieve N H he).nu d * (mainSieve N H he).totalMass =
      (uEnd N H : ℝ) / (d.totient : ℝ) := by
    change ((d.totient : ℝ))⁻¹ * (uEnd N H : ℝ) = _
    rw [div_eq_mul_inv, mul_comm]
  rw [hnu]
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (primorialCut_pos N (zCut N))
  have hcop : d.Coprime N := (primorialCut_coprime_N N (zCut N)).coprime_dvd_left hd
  exact bv_prefix_prime_error_le hdpos hcop

theorem local_product_bound_of_sievingPrimes :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (N m : ℕ) (he : Even N) (S : BoundingSieve),
      S.prodPrimes = primorialCut N m → S.nu = progressionDensity →
      HasDimensionOneLocalProductBound S K := by
  obtain ⟨J, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro N m he S hP hnu a b ha hab
  let B := S.prodPrimes.primeFactors.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  have hprime : ∀ q ∈ B, q.Prime ∧ 2 < q := by
    intro q hq
    have hm := (mem_filter.mp hq).1
    rw [hP, primorialCut_factors] at hm
    have h := mem_sievingPrimes_gt_two he hm
    exact ⟨h.1, h.2.1⟩
  change (∏ p ∈ B, (1 - S.nu p)⁻¹) ≤ _
  calc
    (∏ p ∈ B, (1 - S.nu p)⁻¹) = ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu, progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hbound B hprime a b ha hab (fun _ hq => (mem_filter.mp hq).2)
    _ ≤ Real.log b / Real.log a * (1 + max 2 J / Real.log a) := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith)
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

theorem suzukiLowerFactor_s0_gt :
    (4 / 15 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) < suzukiContinuousLowerFactor s0 := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail s0
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num),
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]
  have hexp : Real.exp 1 < (11 / 4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog : (1 : ℝ) < Real.log (15 / 4 - 1 : ℝ) := by
    rw [show (15 / 4 - 1 : ℝ) = 11 / 4 by norm_num]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hA : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
  calc
    (4 / 15 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)
        = (2 * Real.exp Real.eulerMascheroniConstant) * 1 / (15 / 4) := by ring
    _ < (2 * Real.exp Real.eulerMascheroniConstant) * Real.log (15 / 4 - 1) / (15 / 4) := by
        gcongr

theorem lower_density_s0 {K : ℝ} (hK : 2 ≤ K) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (4 / 15 : ℝ)⌉₊ →
      let z := ⌈(D : ℝ) ^ (4 / 15 : ℝ)⌉₊
      ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  let ρ : ℝ := (1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hs0_pos : 0 < s0 := by unfold s0; norm_num
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s0 (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s0)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) hs0_pos ρ hρ)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have h1s : (1 / s0 : ℝ) = 4 / 15 := by unfold s0; norm_num
  let z := ⌈(D : ℝ) ^ (4 / 15 : ℝ)⌉₊
  have hz' : 2 ≤ ⌈(D : ℝ) ^ (1 / s0)⌉₊ := by rwa [h1s]
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ s0 (by unfold s0; norm_num) (hσ (D : ℝ) hDσ) hz'
  rw [h1s] at hmain
  have hprod := (suzukiVProduct_pos S (z : ℝ)).le
  have hfac := suzukiLowerFactor_s0_gt
  have hcoef : (4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) ≤
      suzukiContinuousLowerFactor s0 -
        C * Real.exp (Real.sqrt K) * errorEnvelope jr1965Section13HatLayers depth (D : ℝ) 16 s0 *
          (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [ρ] at herror
    linarith
  calc
    ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * suzukiVProduct S (z : ℝ)
        = suzukiVProduct S (z : ℝ) *
            ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) := mul_comm _ _
    _ ≤ suzukiVProduct S (z : ℝ) *
          (suzukiContinuousLowerFactor s0 -
            C * Real.exp (Real.sqrt K) * errorEnvelope jr1965Section13HatLayers depth (D : ℝ) 16 s0 *
              (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hcoef hprod
    _ ≤ LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := hmain

theorem mainSieve_suzukiVProduct (N H : ℕ) (he : Even N) :
    suzukiVProduct (mainSieve N H he) (zCut N : ℝ) = sieveV N (zCut N) := by
  change (∏ p ∈ (primorialCut N (zCut N)).primeFactors.filter (fun p : ℕ => (p : ℝ) < (zCut N : ℝ)),
    (1 - progressionDensity p)) = _
  rw [primorialCut_factors]
  have hf : (sievingPrimes N (zCut N)).filter (fun p : ℕ => (p : ℝ) < (zCut N : ℝ)) =
      sievingPrimes N (zCut N) :=
    Finset.filter_eq_self.mpr (fun p hp => by exact_mod_cast mem_range.mp (mem_filter.mp hp).1)
  rw [hf]
  exact Finset.prod_congr rfl (fun p hp => by rw [progressionDensity_prime (mem_filter.mp hp).2.1])

theorem mainSieve_lower_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, Even N →
      ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
          (uEnd N H : ℝ) * sieveV N (zCut N) -
        (∑ m ∈ Finset.Icc 1 (dLvl N),
          ((endpointError (uEnd N H : ℝ) m : ℝ) +
            (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)))) ≤
      ∑ p ∈ roughHits N H, Real.log (p : ℝ) := by
  obtain ⟨K, hK, hloc⟩ := local_product_bound_of_sievingPrimes
  obtain ⟨D₀, hD₀⟩ := lower_density_s0 hK
  filter_upwards [
    eventually_params,
    eventually_rpow_ratio_ge (404 / 1000 : ℝ) (D₀ : ℝ) (by norm_num)
  ] with N hP hDbig
  obtain ⟨hN100, hd2, hz2, hzy, _, hd_lo, _, _, hz_hi, _, _, _, _⟩ := hP
  intro H he
  have hDge : D₀ ≤ dLvl N := by
    have : (D₀ : ℝ) ≤ (dLvl N : ℝ) := hDbig.trans hd_lo
    exact_mod_cast this
  have hSloc : HasDimensionOneLocalProductBound (mainSieve N H he) K :=
    hloc N (zCut N) he (mainSieve N H he) rfl rfl
  have hcut : ∀ p ∈ (primorialCut N (zCut N)).primeFactors, p < zCut N := by
    intro p hp
    rw [primorialCut_factors] at hp
    exact mem_range.mp (mem_filter.mp hp).1
  have hcutD : ∀ p ∈ (primorialCut N (zCut N)).primeFactors, p < dLvl N := by
    intro p hp
    have hpz := hcut p hp
    have hzD : zCut N ≤ dLvl N := by
      have : (zCut N : ℝ) ≤ (dLvl N : ℝ) :=
        hz_hi.trans ((Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : (109 / 1000 : ℝ) ≤ 404 / 1000)).trans hd_lo)
      exact_mod_cast this
    omega
  have hmain_tab : (mainSieve N H he).mainSum (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) =
      lowerRosserSetDensitySum (mainSieve N H he).nu (dLvl N)
        (suzukiSupportedBelow (mainSieve N H he) (zCut N)) := by
    have hcar : suzukiSupportedBelow (mainSieve N H he) (zCut N) = (primorialCut N (zCut N)).primeFactors :=
      Finset.filter_eq_self.mpr hcut
    rw [hcar]
    exact mainSum_lowerRosserWeight_eq_setDensitySum (mainSieve N H he) (dLvl N)
  have hlow := hD₀ (dLvl N) hDge (mainSieve N H he) hSloc hz2
  dsimp only at hlow
  change ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
      suzukiVProduct (mainSieve N H he) (zCut N : ℝ) ≤
      lowerRosserSetDensitySum (mainSieve N H he).nu (dLvl N)
        (suzukiSupportedBelow (mainSieve N H he) (zCut N)) at hlow
  rw [mainSieve_suzukiVProduct, ← hmain_tab] at hlow
  have hcert := lowerRosserWeight_certificate (primorialCut_squarefree N (zCut N))
    (primorialCut_squarefree N (zCut N)).ne_zero hcutD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := mainSieve N H he) (dLvl N)
    (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) hcert
    (lowerRosserWeight_hasLowerLevelSupport _ _)
  rw [mainSieve_siftedSum] at hfinite
  have herr : lowerErrSum (mainSieve N H he) (dLvl N)
      (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) ≤
      ∑ m ∈ Finset.Icc 1 (dLvl N),
        ((endpointError (uEnd N H : ℝ) m : ℝ) +
          (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))) := by
    unfold lowerErrSum
    have hsub : (primorialCut N (zCut N)).divisors.filter (fun d => d < dLvl N) ⊆
        Finset.Icc 1 (dLvl N) := by
      intro d hd
      obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hlt.le⟩
    calc
      (∑ d ∈ (primorialCut N (zCut N)).divisors.filter (fun d => d < dLvl N),
          |lowerRosserWeight (primorialCut N (zCut N)) (dLvl N) d| * |(mainSieve N H he).rem d|)
          ≤ ∑ d ∈ (primorialCut N (zCut N)).divisors.filter (fun d => d < dLvl N),
              |(mainSieve N H he).rem d| :=
            Finset.sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _)
              (abs_lowerRosserWeight_le_one _ _ _)
      _ ≤ ∑ d ∈ (primorialCut N (zCut N)).divisors.filter (fun d => d < dLvl N),
            ((endpointError (uEnd N H : ℝ) d : ℝ) +
              (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))) :=
            Finset.sum_le_sum fun d hd =>
              mainSieve_rem_abs_le he (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      _ ≤ ∑ m ∈ Finset.Icc 1 (dLvl N),
            ((endpointError (uEnd N H : ℝ) m : ℝ) +
              (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
              (add_nonneg (endpointError _ m).coe_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))))
  have hmass : 0 ≤ (mainSieve N H he).totalMass := Nat.cast_nonneg _
  have hprod_le := mul_le_mul_of_nonneg_left hlow hmass
  have hprod_eq : (mainSieve N H he).totalMass *
      (((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N)) =
      ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
        (uEnd N H : ℝ) * sieveV N (zCut N) := by
    change (uEnd N H : ℝ) * _ = _; ring
  rw [hprod_eq] at hprod_le
  linarith

/-! ### Section 4: Per-`q` Upper Linear Sieve (`s = 3`) and `V` Ratio -/

noncomputable def perQSieve (N H q : ℕ) (he : Even N) : BoundingSieve where
  support := ((windowPrimes N H).filter (fun p => q ∣ N - p)).image (fun p => N - p)
  prodPrimes := primorialCut N (ySub N q)
  prodPrimes_squarefree := primorialCut_squarefree N (ySub N q)
  weights m := Real.log ((N - m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := (uEnd N H : ℝ) / ((q : ℝ) - 1)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ sievingPrimes N (ySub N q) := by
      rw [← primorialCut_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (primorialCut_squarefree N _).ne_zero⟩
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (mem_sievingPrimes_gt_two he hm).2.1
      exact_mod_cast (show 3 ≤ p by omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

theorem reflect_inj_qwindow (N H q : ℕ) :
    Set.InjOn (fun p => N - p) ((windowPrimes N H).filter (fun p => q ∣ N - p)) :=
  (reflect_inj_window N H).mono (filter_subset _ _)

theorem qHits_sum_le_perQSieve_siftedSum {N H q : ℕ} (he : Even N)
    (hd : 1 ≤ dLvl N) (hq : q ∈ qPrimes N) :
    (∑ p ∈ qHits N H q, Real.log (p : ℝ)) ≤ (perQSieve N H q he).siftedSum := by
  have hyz : ySub N q ≤ zCut N := ySub_le_zCut hd (mem_Ico.mp (mem_filter.mp hq).1).1
  have hdvd : primorialCut N (ySub N q) ∣ primorialCut N (zCut N) := primorialCut_dvd_mono hyz
  change _ ≤ ∑ m ∈ ((windowPrimes N H).filter (fun p => q ∣ N - p)).image (fun p => N - p),
    if (primorialCut N (ySub N q)).Coprime m then Real.log ((N - m : ℕ) : ℝ) else 0
  rw [Finset.sum_image (reflect_inj_qwindow N H q)]
  have hsub : qHits N H q ⊆
      ((windowPrimes N H).filter (fun p => q ∣ N - p)).filter
        (fun p => (primorialCut N (ySub N q)).Coprime (N - p)) := by
    intro p hp
    obtain ⟨hpr, hqdiv⟩ := mem_filter.mp hp
    obtain ⟨hpw, hcop⟩ := mem_filter.mp hpr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpw, hqdiv⟩, (hcop.coprime_dvd_right hdvd).symm⟩
  rw [← Finset.sum_filter]
  have hcongr :
      (∑ p ∈ ((windowPrimes N H).filter (fun p => q ∣ N - p)).filter
          (fun p => (primorialCut N (ySub N q)).Coprime (N - p)),
        Real.log ((N - (N - p) : ℕ) : ℝ)) =
      ∑ p ∈ ((windowPrimes N H).filter (fun p => q ∣ N - p)).filter
          (fun p => (primorialCut N (ySub N q)).Coprime (N - p)),
        Real.log (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpw := (mem_filter.mp (mem_filter.mp hp).1).1
    have hpN : p ≤ N := ((mem_Ioc.mp (mem_filter.mp hpw).1).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hpN]
  rw [hcongr]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)

theorem perQSieve_multSum {N H q d : ℕ} (he : Even N)
    (hd1 : 1 ≤ dLvl N) (hq : q ∈ qPrimes N) (hd : d ∣ primorialCut N (ySub N q)) :
    (perQSieve N H q he).multSum d = bvAPMass bvPrimeWeight 0 (uEnd N H) (q * d) N := by
  have hcop : q.Coprime d := (coprime_q_primorial_ySub hd1 hq).coprime_dvd_right hd
  change (∑ m ∈ ((windowPrimes N H).filter (fun p => q ∣ N - p)).image (fun p => N - p),
    if d ∣ m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (reflect_inj_qwindow N H q)]
  unfold windowPrimes bvAPMass bvPrimeWeight
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN : p ≤ N := ((mem_Ioc.mp hp).2.trans (Nat.min_le_right _ _)).trans (Nat.sub_le _ _)
  have hmod : q * d ∣ N - p ↔ p % (q * d) = N % (q * d) := (Nat.modEq_iff_dvd' hpN).symm
  have hmul : q * d ∣ N - p ↔ q ∣ N - p ∧ d ∣ N - p :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right q d) h, dvd_trans (dvd_mul_left d q) h⟩,
      fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
  by_cases hpr : p.Prime
  · by_cases hqdiv : q ∣ N - p
    · by_cases hddiv : d ∣ N - p
      · have hqd : p % (q * d) = N % (q * d) := hmod.mp (hmul.mpr ⟨hqdiv, hddiv⟩)
        simp [hpr, hqdiv, hddiv, hqd, Nat.sub_sub_self hpN]
      · have hnqd : ¬ (p % (q * d) = N % (q * d)) := fun h => hddiv (hmul.mp (hmod.mpr h)).2
        simp [hpr, hqdiv, hddiv, hnqd]
    · have hnqd : ¬ (p % (q * d) = N % (q * d)) := fun h => hqdiv (hmul.mp (hmod.mpr h)).1
      simp [hpr, hqdiv, hnqd]
  · simp [hpr]

theorem perQSieve_rem_abs_le {N H q d : ℕ} (he : Even N)
    (hd1 : 1 ≤ dLvl N) (hq : q ∈ qPrimes N) (hd : d ∣ primorialCut N (ySub N q)) :
    |(perQSieve N H q he).rem d| ≤
      (endpointError (uEnd N H : ℝ) (q * d) : ℝ) +
        (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)) := by
  obtain ⟨_, hqpr, hqnd⟩ := mem_filter.mp hq
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (primorialCut_pos N (ySub N q))
  have hqdpos : 0 < q * d := Nat.mul_pos hqpr.pos hdpos
  have hcop_qd : q.Coprime d := (coprime_q_primorial_ySub hd1 hq).coprime_dvd_right hd
  have hcop_qN : q.Coprime N := hqpr.coprime_iff_not_dvd.mpr hqnd
  have hcop_dN : d.Coprime N := (primorialCut_coprime_N N (ySub N q)).coprime_dvd_left hd
  have hcop_qdN : (q * d).Coprime N := hcop_qN.mul_left hcop_dN
  have hphi : ((q * d).totient : ℝ) = ((q : ℝ) - 1) * (d.totient : ℝ) := by
    rw [Nat.totient_mul hcop_qd, Nat.totient_prime hqpr, Nat.cast_mul, Nat.cast_sub hqpr.one_le]
    push_cast; ring
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpr.two_le
    linarith
  have hphid : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
  have hnu : (perQSieve N H q he).nu d * (perQSieve N H q he).totalMass =
      (uEnd N H : ℝ) / ((q * d).totient : ℝ) := by
    change ((d.totient : ℝ))⁻¹ * ((uEnd N H : ℝ) / ((q : ℝ) - 1)) = _
    rw [hphi]
    field_simp
  rw [BoundingSieve.rem, perQSieve_multSum he hd1 hq hd, hnu]
  exact bv_prefix_prime_error_le hqdpos hcop_qdN

theorem perQSieve_suzukiVProduct (N H q : ℕ) (he : Even N) :
    suzukiVProduct (perQSieve N H q he) (ySub N q : ℝ) = sieveV N (ySub N q) := by
  change (∏ p ∈ (primorialCut N (ySub N q)).primeFactors.filter (fun p : ℕ => (p : ℝ) < (ySub N q : ℝ)),
    (1 - progressionDensity p)) = _
  rw [primorialCut_factors]
  have hf : (sievingPrimes N (ySub N q)).filter (fun p : ℕ => (p : ℝ) < (ySub N q : ℝ)) =
      sievingPrimes N (ySub N q) :=
    Finset.filter_eq_self.mpr (fun p hp => by exact_mod_cast mem_range.mp (mem_filter.mp hp).1)
  rw [hf]
  exact Finset.prod_congr rfl (fun p hp => by rw [progressionDensity_prime (mem_filter.mp hp).2.1])

theorem sieveV_ratio_le :
    ∃ K : ℝ, 0 < K ∧ ∀ N q : ℕ, Even N → 1 ≤ dLvl N → q ∈ qPrimes N → 2 ≤ ySub N q →
      sieveV N (ySub N q) ≤
        sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) *
          (1 + K / Real.log (ySub N q : ℝ)) := by
  obtain ⟨K, hK1, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨K, by linarith, ?_⟩
  intro N q he hd1 hq hy2
  have hyz : ySub N q ≤ zCut N := ySub_le_zCut hd1 (mem_Ico.mp (mem_filter.mp hq).1).1
  have hsub : sievingPrimes N (ySub N q) ⊆ sievingPrimes N (zCut N) := sievingPrimes_mono hyz
  let B := sievingPrimes N (zCut N) \ sievingPrimes N (ySub N q)
  have hsplit : sieveV N (zCut N) =
      sieveV N (ySub N q) * ∏ r ∈ B, (1 - 1 / ((r : ℝ) - 1)) := by
    unfold sieveV
    rw [← Finset.prod_sdiff hsub, mul_comm]
  have hBpos : 0 < ∏ r ∈ B, (1 - 1 / ((r : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro r hr
    have h3 : (3 : ℝ) ≤ (r : ℝ) := by
      have := (mem_sievingPrimes_gt_two he (Finset.sdiff_subset hr)).2.1
      exact_mod_cast (show 3 ≤ r by omega)
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hinv : sieveV N (ySub N q) =
      sieveV N (zCut N) * ∏ r ∈ B, (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
    rw [hsplit, Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hBpos.ne', mul_one]
  rw [hinv, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sieveV_pos he).le
  apply hbound B
  · intro r hr
    have h := mem_sievingPrimes_gt_two he (Finset.sdiff_subset hr)
    exact ⟨h.1, h.2.1⟩
  · exact_mod_cast hy2
  · exact_mod_cast hyz
  · intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hr
    have hlt : r < zCut N := mem_range.mp (mem_filter.mp h1).1
    have hge : ySub N q ≤ r := by
      by_contra hlt'
      push Not at hlt'
      exact h2 (mem_filter.mpr ⟨mem_range.mpr hlt', (mem_filter.mp h1).2⟩)
    exact ⟨by exact_mod_cast hge, by exact_mod_cast hlt⟩

def perQErr (N H q : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (dSub N q)).filter (fun d => d ∣ primorialCut N (ySub N q)),
    ((endpointError (uEnd N H : ℝ) (q * d) : ℝ) +
      (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)))

theorem perQ_upper_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, Even N → ∀ q ∈ qPrimes N,
      (∑ p ∈ qHits N H q, Real.log (p : ℝ)) ≤
        ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
          (uEnd N H : ℝ) * sieveV N (zCut N) *
          (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) +
        perQErr N H q := by
  obtain ⟨Kloc, hKloc, hloc⟩ := local_product_bound_of_sievingPrimes
  obtain ⟨Kv, hKv, hVrat⟩ := sieveV_ratio_le
  let εu : ℝ := (1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3)
  have hεu : 0 < εu := by dsimp [εu]; positivity
  obtain ⟨D₀, hgen⟩ := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hKloc hεu
  have hlogK : ∀ᶠ N : ℕ in atTop, 50000 * Kv ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_params, eventually_dSub_large D₀, hlogK] with N hP hDsub hlogbig
  obtain ⟨hN100, hd2, hz2, _, _, _, _, _, _, _, _, _, _⟩ := hP
  intro H he q hq
  obtain ⟨hdD0, hdSub2, hy2, hylt, hlogy_ge⟩ := hDsub q hq
  have hSloc : HasDimensionOneLocalProductBound (perQSieve N H q he) Kloc :=
    hloc N (ySub N q) he (perQSieve N H q he) rfl rfl
  have hcut : ∀ r ∈ (primorialCut N (ySub N q)).primeFactors, r < ySub N q := by
    intro r hr
    rw [primorialCut_factors] at hr
    exact mem_range.mp (mem_filter.mp hr).1
  have hcutD : ∀ r ∈ (primorialCut N (ySub N q)).primeFactors, r < dSub N q :=
    fun r hr => (hcut r hr).trans hylt
  have hmain := hgen (dSub N q) hdD0 (perQSieve N H q he) hSloc 3 (by norm_num) (by norm_num) hy2 hcut
  change (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / 3 + εu) * suzukiVProduct (perQSieve N H q he) (ySub N q : ℝ) at hmain
  rw [perQSieve_suzukiVProduct] at hmain
  have hcert := upperRosserWeight_certificate (primorialCut_squarefree N (ySub N q))
    (primorialCut_squarefree N (ySub N q)).ne_zero (by omega) hcutD
  have hsift := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := perQSieve N H q he) (dSub N q) hcert
  have herr : upperErrSum (perQSieve N H q he) (dSub N q)
      (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤ perQErr N H q := by
    unfold upperErrSum perQErr
    have hsub : (primorialCut N (ySub N q)).divisors.filter (fun d => d < dSub N q) ⊆
        (Finset.Icc 1 (dSub N q)).filter (fun d => d ∣ primorialCut N (ySub N q)) := by
      intro d hd
      obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hlt.le⟩,
        Nat.dvd_of_mem_divisors hdv⟩
    calc
      (∑ d ∈ (primorialCut N (ySub N q)).divisors.filter (fun d => d < dSub N q),
          |upperRosserWeight (primorialCut N (ySub N q)) (dSub N q) d| * |(perQSieve N H q he).rem d|)
          ≤ ∑ d ∈ (primorialCut N (ySub N q)).divisors.filter (fun d => d < dSub N q),
              |(perQSieve N H q he).rem d| :=
            Finset.sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _)
              (abs_upperRosserWeight_le_one _ _ _)
      _ ≤ ∑ d ∈ (primorialCut N (ySub N q)).divisors.filter (fun d => d < dSub N q),
            ((endpointError (uEnd N H : ℝ) (q * d) : ℝ) +
              (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))) :=
            Finset.sum_le_sum fun d hd =>
              perQSieve_rem_abs_le he (by omega) hq (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
            (add_nonneg (endpointError _ (q * d)).coe_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))))
  have hV := hVrat N q he (by omega) hq hy2
  have hlogy_pos : 0 < Real.log (ySub N q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ySub N q by omega))
  have hlogd_pos : 0 < Real.log (dSub N q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < dSub N q by omega))
  have hlogz_pos : 0 < Real.log (zCut N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < zCut N by omega))
  have hlog_cube : (1 / 3 : ℝ) * Real.log (dSub N q : ℝ) ≤ Real.log (ySub N q : ℝ) := by
    have hdpos : (0 : ℝ) < (dSub N q : ℝ) := by exact_mod_cast (show 0 < dSub N q by omega)
    calc
      (1 / 3 : ℝ) * Real.log (dSub N q : ℝ) = Real.log ((dSub N q : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Real.log_rpow hdpos]
      _ ≤ Real.log (ySub N q : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hdpos _) (Nat.le_ceil _)
  have hrat1 : Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ) ≤
      3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by
    calc
      Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)
          ≤ Real.log (zCut N : ℝ) / ((1 / 3 : ℝ) * Real.log (dSub N q : ℝ)) :=
            div_le_div_of_nonneg_left hlogz_pos.le (by positivity) hlog_cube
      _ = 3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by ring
  have hKv_err : Kv / Real.log (ySub N q : ℝ) ≤ 1 / 500 := by
    rw [div_le_iff₀ hlogy_pos]
    linarith
  have hV_final : sieveV N (ySub N q) ≤
      sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ) := by
    have h1 : 1 + Kv / Real.log (ySub N q : ℝ) ≤ 501 / 500 := by linarith
    calc
      sieveV N (ySub N q)
          ≤ sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) *
              (1 + Kv / Real.log (ySub N q : ℝ)) := hV
      _ ≤ sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ) := by
            have hVp : 0 ≤ sieveV N (zCut N) := (sieveV_pos (m := zCut N) he).le
            have h1_nn : 0 ≤ 1 + Kv / Real.log (ySub N q : ℝ) := by positivity
            have h2_nn : 0 ≤ sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) :=
              mul_nonneg hVp (div_nonneg hlogz_pos.le hlogy_pos.le)
            have h3_le : sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) ≤
                sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) :=
              mul_le_mul_of_nonneg_left hrat1 hVp
            exact mul_le_mul h3_le h1 h1_nn (mul_nonneg hVp (by positivity))
  have hmass_nonneg : 0 ≤ (perQSieve N H q he).totalMass := by
    change 0 ≤ (uEnd N H : ℝ) / ((q : ℝ) - 1)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1.two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmain_final : (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤
      ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
        (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by
    have hcoef_eq : 2 * Real.exp Real.eulerMascheroniConstant / 3 + εu =
        (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) := by
      dsimp [εu]; ring
    rw [hcoef_eq] at hmain
    have hprod_pos : 0 ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) := by positivity
    calc
      (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q))
          ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) * sieveV N (ySub N q) := hmain
      _ ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) *
            (sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_final hprod_pos
      _ = ((501 / 500 : ℝ) * (501 / 500 : ℝ)) *
            ((2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) := by ring
      _ ≤ (201 / 200 : ℝ) *
            ((2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) := by
            have hnn : 0 ≤ (2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
                (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) :=
              mul_nonneg (mul_nonneg (by positivity) (sieveV_pos he).le) (div_nonneg hlogz_pos.le hlogd_pos.le)
            exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
            (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by ring
  have h1 := qHits_sum_le_perQSieve_siftedSum (H := H) he (by omega) hq
  have h2 := mul_le_mul_of_nonneg_left hmain_final hmass_nonneg
  have h3 : (perQSieve N H q he).totalMass *
      (((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
        (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) =
      ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
        (uEnd N H : ℝ) * sieveV N (zCut N) *
        (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) := by
    change ((uEnd N H : ℝ) / ((q : ℝ) - 1)) * _ = _; ring
  rw [h3] at h2
  exact h1.trans (hsift.trans (add_le_add h2 herr))

/-! ### Section 5: Injective Error Reindexing and Bombieri-Vinogradov -/

theorem sum_perQErr_le {N H : ℕ} (hd1 : 1 ≤ dLvl N) (hy2 : 2 ≤ yCut N) :
    (∑ q ∈ qPrimes N, rWeight N q * perQErr N H q) ≤
      ∑ m ∈ Finset.Icc 1 (dLvl N),
        ((endpointError (uEnd N H : ℝ) m : ℝ) +
          (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))) := by
  classical
  let f : ℕ → ℝ := fun m =>
    (endpointError (uEnd N H : ℝ) m : ℝ) +
      (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H))
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m =>
    (add_nonneg (endpointError _ m).coe_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)))
  have hdrop : (∑ q ∈ qPrimes N, rWeight N q * perQErr N H q) ≤
      ∑ q ∈ qPrimes N, perQErr N H q := by
    apply Finset.sum_le_sum
    intro q hq
    have hw1 : rWeight N q ≤ 1 := (rWeight_bounds hy2 hq).2.trans (by unfold lamW; norm_num)
    have herr0 : 0 ≤ perQErr N H q := Finset.sum_nonneg (fun d _ => hf_nonneg (q * d))
    exact mul_le_of_le_one_left herr0 hw1
  refine hdrop.trans ?_
  let S := (qPrimes N).sigma (fun q =>
    (Finset.Icc 1 (dSub N q)).filter (fun d => d ∣ primorialCut N (ySub N q)))
  have hsig : (∑ q ∈ qPrimes N, perQErr N H q) = ∑ x ∈ S, f (x.1 * x.2) := by
    unfold perQErr S
    rw [Finset.sum_sigma]
  rw [hsig]
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => x.1 * x.2) S := by
    intro x hx y hy heq
    obtain ⟨hxq, hxd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyq, hyd⟩ := Finset.mem_sigma.mp hy
    have hxq_p : x.1.Prime := (mem_filter.mp hxq).2.1
    have hyq_p : y.1.Prime := (mem_filter.mp hyq).2.1
    have hxq_z : zCut N ≤ x.1 := (mem_Ico.mp (mem_filter.mp hxq).1).1
    have hyq_z : zCut N ≤ y.1 := (mem_Ico.mp (mem_filter.mp hyq).1).1
    have hxd_dvd : x.2 ∣ primorialCut N (ySub N x.1) := (mem_filter.mp hxd).2
    have hyd_dvd : y.2 ∣ primorialCut N (ySub N y.1) := (mem_filter.mp hyd).2
    have h1 : x.1 ∣ y.1 * y.2 := ⟨x.2, by dsimp only at heq; linarith⟩
    have hq_eq : x.1 = y.1 := by
      rcases hxq_p.dvd_mul.mp h1 with hq1 | hd1'
      · exact (Nat.prime_dvd_prime_iff_eq hxq_p hyq_p).mp hq1
      · exfalso
        have hmem : x.1 ∈ sievingPrimes N (ySub N y.1) := by
          rw [← primorialCut_factors]
          exact Nat.mem_primeFactors.mpr ⟨hxq_p, dvd_trans hd1' hyd_dvd,
            (primorialCut_squarefree N _).ne_zero⟩
        have hlt : x.1 < ySub N y.1 := mem_range.mp (mem_filter.mp hmem).1
        have hyz : ySub N y.1 ≤ zCut N := ySub_le_zCut hd1 hyq_z
        omega
    cases x with
    | mk q1 d1 =>
      cases y with
      | mk q2 d2 =>
        dsimp only at hq_eq heq
        subst hq_eq
        have hd_eq : d1 = d2 := Nat.mul_left_cancel hxq_p.pos heq
        subst hd_eq
        rfl
  have hmaps : S.image (fun x : Σ _ : ℕ, ℕ => x.1 * x.2) ⊆ Finset.Icc 1 (dLvl N) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hxq, hxd⟩ := Finset.mem_sigma.mp hx
    have hq_pos : 1 ≤ x.1 := (mem_filter.mp hxq).2.1.one_le
    obtain ⟨hd1', hdle⟩ := mem_Icc.mp (mem_filter.mp hxd).1
    refine mem_Icc.mpr ⟨Nat.mul_pos hq_pos hd1', ?_⟩
    exact (Nat.mul_le_mul_left x.1 hdle).trans (Nat.mul_div_le (dLvl N) x.1)
  calc
    (∑ x ∈ S, f (x.1 * x.2)) = ∑ m ∈ S.image (fun x : Σ _ : ℕ, ℕ => x.1 * x.2), f m :=
      (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 (dLvl N), f m :=
      Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun m _ _ => hf_nonneg m)

theorem bv_total_error_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, H ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
      (∑ m ∈ Finset.Icc 1 (dLvl N),
        ((endpointError (uEnd N H : ℝ) m : ℝ) +
          (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)))) ≤
      2 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (497 / 1000 : ℝ) 5 (by norm_num) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hBV
  have hlogM : ∀ᶠ N : ℕ in atTop, 32 * M ≤ (Real.log (N : ℝ)) ^ 3 := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_ge_atTop (32 * M)
    filter_upwards [h1, eventually_ge_atTop (2 : ℕ)] with N hN h2
    simpa [Real.rpow_natCast] using hN
  filter_upwards [
    eventually_ge_atTop (100 : ℕ),
    eventually_uEnd_bounds (max x₀ 4),
    hlogM
  ] with N hN100 huB hlogM'
  intro H hHN hHlen
  obtain ⟨hu_x0, _, hu_le_H, _, hu_sqrt, hd_le_u, hpp⟩ := huB H hHN hHlen
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogu_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (uEnd N H : ℝ) := by
    calc
      (1 / 2 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow hNpos]
      _ ≤ Real.log (uEnd N H : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hu_sqrt
  have hlogu_pos : 0 < Real.log (uEnd N H : ℝ) := by linarith
  have hBVu := hx₀ (uEnd N H : ℝ) ((le_max_left _ _).trans hu_x0)
  have hE1 : (∑ m ∈ Finset.Icc 1 (dLvl N), (endpointError (uEnd N H : ℝ) m : ℝ)) ≤
      (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hsub : (∑ m ∈ Finset.Icc 1 (dLvl N), (endpointError (uEnd N H : ℝ) m : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 ⌊(uEnd N H : ℝ) ^ (497 / 1000 : ℝ)⌋₊,
          (endpointError (uEnd N H : ℝ) m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hd_le_u)
        (fun m _ _ => (endpointError _ m).coe_nonneg)
    refine hsub.trans (hBVu.trans ?_)
    have hrpow : (Real.log (uEnd N H : ℝ)) ^ (-(5 : ℝ)) ≤ 32 / (Real.log (N : ℝ)) ^ 5 := by
      rw [Real.rpow_neg hlogu_pos.le, ← one_div,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h5 : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ (5 : ℕ) ≤ (Real.log (uEnd N H : ℝ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlogu_ge 5
      have h5eq : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ (5 : ℕ) = (Real.log (N : ℝ)) ^ 5 / 32 := by ring
      rw [div_le_div_iff₀ (pow_pos hlogu_pos 5) (pow_pos hlogN 5)]
      linarith only [h5, h5eq]
    calc
      M * (uEnd N H : ℝ) * (Real.log (uEnd N H : ℝ)) ^ (-(5 : ℝ))
          ≤ M * (H : ℝ) * (32 / (Real.log (N : ℝ)) ^ 5) := by
            gcongr
      _ = (H : ℝ) * (32 * M) / (Real.log (N : ℝ)) ^ 5 := by ring
      _ ≤ (H : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 5 := by
            gcongr
      _ = (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
            have hne : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
            field_simp
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  have h2eq : (H : ℝ) / (Real.log (N : ℝ)) ^ 2 + (H : ℝ) / (Real.log (N : ℝ)) ^ 2 =
      2 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith only [hE1, hpp, h2eq]

/-! ### Section 6: 25-Bin Step-Function Bound on the Richert Prime Sum -/

def tGrid (i : ℕ) : ℝ := 106 / 1000 + (i : ℝ) / 100

def cBin (i : ℕ) : ℝ :=
  (7 / 8 : ℝ) * (1 - tGrid i / (356 / 1000)) * ((109 / 1000) / (404 / 1000 - tGrid (i + 1)))

theorem cBin_nonneg {i : ℕ} (hi : i < 25) : 0 ≤ cBin i := by
  unfold cBin tGrid
  have hiR : (i : ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
  have h1 : 0 ≤ 1 - (106 / 1000 + (i : ℝ) / 100) / (356 / 1000) := by
    have : (106 / 1000 + (i : ℝ) / 100) / (356 / 1000) ≤ 1 := by linarith
    linarith
  have h2 : 0 < 404 / 1000 - (106 / 1000 + ((i + 1 : ℕ) : ℝ) / 100) := by
    push_cast; linarith
  positivity

theorem numeric_step_sum_le :
    (∑ i ∈ Finset.range 25, cBin i * ((tGrid (i + 1) - tGrid i) / tGrid i + 1 / 100000)) ≤
      253 / 1000 := by
  norm_num [Finset.sum_range_succ, cBin, tGrid]

theorem mertens_bin_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ (qPrimes N).filter (fun q : ℕ => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b),
        1 / ((q : ℝ) - 1)) ≤ (b - a) / a + 1 / 100000 := by
  open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens in
  obtain ⟨Cm, hCm, hMert⟩ := mertensSecond
  let δ : ℝ := 1 / 400000
  have hδ : 0 < δ := by norm_num
  have hNa : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ a ∧ 2 / δ ≤ (N : ℝ) ^ a := by
    filter_upwards [eventually_rpow_ratio_ge a (max 2 (2 / δ)) ha] with N h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hlog : ∀ᶠ N : ℕ in atTop, (2 * Cm / a) / δ ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have hz_big : ∀ᶠ N : ℕ in atTop, ((b - a) / a + 1) / δ + 1 ≤ (zCut N : ℝ) := by
    filter_upwards [eventually_params,
      eventually_rpow_ratio_ge (106 / 1000 : ℝ) (((b - a) / a + 1) / δ + 1) (by norm_num)] with N hP h
    exact h.trans hP.2.2.2.2.2.2.2.1.le
  filter_upwards [eventually_params, hNa, hlog, hz_big] with N hP hNa' hlog' hz'
  obtain ⟨hN100, _, hz2, _, _, _, _, _, _, _, _, _, _⟩ := hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hNa2 : (2 : ℝ) ≤ (N : ℝ) ^ a := hNa'.1
  have hNb2 : (2 : ℝ) ≤ (N : ℝ) ^ b :=
    hNa2.trans (Real.rpow_le_rpow_of_exponent_le hNgt1.le hab.le)
  let B := (qPrimes N).filter (fun q : ℕ => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
  have h1q : (∑ q ∈ B, 1 / ((q : ℝ) - 1)) ≤
      ((zCut N : ℝ) / ((zCut N : ℝ) - 1)) * ∑ q ∈ B, 1 / (q : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqz : (zCut N : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hz1 : (0 : ℝ) < (zCut N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (zCut N : ℝ) := by exact_mod_cast hz2
      linarith
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hq1 (mul_pos hz1 hqpos)]
    nlinarith
  have hsum_rec : (∑ q ∈ B, 1 / (q : ℝ)) ≤
      GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊(N : ℝ) ^ b⌋₊ -
      GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊(N : ℝ) ^ a⌋₊ +
      2 / (N : ℝ) ^ a := by
    open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens in
    let P_a := primesUpTo ⌊(N : ℝ) ^ a⌋₊
    let P_b := primesUpTo ⌊(N : ℝ) ^ b⌋₊
    have hPsub : P_a ⊆ P_b := by
      intro p hp
      rw [mem_primesUpTo] at hp ⊢
      exact ⟨hp.1, hp.2.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hNgt1.le hab.le))⟩
    have hBsub : B ⊆ (P_b \ P_a) ∪ {⌊(N : ℝ) ^ a⌋₊} := by
      intro q hq
      obtain ⟨hqQ, hqa, hqb⟩ := mem_filter.mp hq
      have hqp : q.Prime := (mem_filter.mp hqQ).2.1
      have hq_le_b : q ≤ ⌊(N : ℝ) ^ b⌋₊ := Nat.le_floor hqb.le
      by_cases hq_le_a : q ≤ ⌊(N : ℝ) ^ a⌋₊
      · have hq_eq : q = ⌊(N : ℝ) ^ a⌋₊ := by
          have h1 : (q : ℝ) ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by exact_mod_cast hq_le_a
          have h2 : (⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ (N : ℝ) ^ a := Nat.floor_le (by positivity)
          have h3 : (q : ℝ) = (⌊(N : ℝ) ^ a⌋₊ : ℝ) := le_antisymm h1 (h2.trans hqa)
          exact_mod_cast h3
        exact mem_union_right _ (mem_singleton.mpr hq_eq)
      · exact mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨mem_primesUpTo.mpr ⟨hqp, hq_le_b⟩, fun hm => hq_le_a (mem_primesUpTo.mp hm).2⟩)
    have h1 : (∑ q ∈ B, 1 / (q : ℝ)) ≤
        ∑ q ∈ (P_b \ P_a) ∪ {⌊(N : ℝ) ^ a⌋₊}, 1 / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => by positivity)
    have hfl_ge : (N : ℝ) ^ a / 2 ≤ (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ a)
      linarith
    have hfl_pos : (0 : ℝ) < (⌊(N : ℝ) ^ a⌋₊ : ℝ) := by linarith
    have hsing : 1 / (⌊(N : ℝ) ^ a⌋₊ : ℝ) ≤ 2 / (N : ℝ) ^ a := by
      rw [div_le_div_iff₀ hfl_pos (by linarith)]
      linarith
    have h2 : (∑ q ∈ (P_b \ P_a) ∪ {⌊(N : ℝ) ^ a⌋₊}, 1 / (q : ℝ)) ≤
        (∑ q ∈ P_b \ P_a, 1 / (q : ℝ)) + 2 / (N : ℝ) ^ a := by
      by_cases hmem : ⌊(N : ℝ) ^ a⌋₊ ∈ P_b \ P_a
      · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)]
        have : 0 ≤ 2 / (N : ℝ) ^ a := by positivity
        linarith
      · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hmem), Finset.sum_singleton]
        linarith
    have hdiff : (∑ q ∈ P_b \ P_a, 1 / (q : ℝ)) =
        primeReciprocalSum ⌊(N : ℝ) ^ b⌋₊ - primeReciprocalSum ⌊(N : ℝ) ^ a⌋₊ := by
      unfold primeReciprocalSum
      have := Finset.sum_sdiff hPsub (f := fun p : ℕ => 1 / (p : ℝ))
      linarith
    linarith
  have hMa := abs_le.mp (hMert ((N : ℝ) ^ a) hNa2)
  have hMb := abs_le.mp (hMert ((N : ℝ) ^ b) hNb2)
  have hloga : Real.log ((N : ℝ) ^ a) = a * Real.log (N : ℝ) := Real.log_rpow hNpos a
  have hlogb : Real.log ((N : ℝ) ^ b) = b * Real.log (N : ℝ) := Real.log_rpow hNpos b
  have hbpos : 0 < b := ha.trans hab
  have hlogdiff : Real.log (Real.log ((N : ℝ) ^ b)) - Real.log (Real.log ((N : ℝ) ^ a)) ≤
      (b - a) / a := by
    rw [hloga, hlogb, Real.log_mul hbpos.ne' hlogN.ne', Real.log_mul ha.ne' hlogN.ne']
    have hsub : Real.log b + Real.log (Real.log (N : ℝ)) - (Real.log a + Real.log (Real.log (N : ℝ))) =
        Real.log (b / a) := by
      rw [Real.log_div hbpos.ne' ha.ne']
      ring
    rw [hsub]
    have hle := Real.log_le_sub_one_of_pos (div_pos hbpos ha)
    have heq : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have herr_mert : Cm / Real.log ((N : ℝ) ^ b) + Cm / Real.log ((N : ℝ) ^ a) ≤ δ := by
    rw [hloga, hlogb]
    have h1 : Cm / (b * Real.log (N : ℝ)) ≤ Cm / (a * Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_left hCm.le (mul_pos ha hlogN) (mul_le_mul_of_nonneg_right hab.le hlogN.le)
    have h2 : 2 * Cm / (a * Real.log (N : ℝ)) ≤ δ := by
      rw [div_le_iff₀ (mul_pos ha hlogN)]
      have h3 := (div_le_iff₀ hδ).mp hlog'
      have h4 : 2 * Cm / a = (2 * Cm) / a := rfl
      have h5 : 2 * Cm ≤ Real.log (N : ℝ) * δ * a := by
        have := mul_le_mul_of_nonneg_right h3 ha.le
        rw [div_mul_cancel₀ _ ha.ne'] at this
        linarith
      linarith
    have heq : Cm / (a * Real.log (N : ℝ)) + Cm / (a * Real.log (N : ℝ)) =
        2 * Cm / (a * Real.log (N : ℝ)) := by ring
    linarith
  have herr_Na : 2 / (N : ℝ) ^ a ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hδ).mp hNa'.2
    linarith
  have hbase_le : (∑ q ∈ B, 1 / (q : ℝ)) ≤ (b - a) / a + 2 * δ := by
    linarith [hsum_rec, hMa.1, hMb.2, hlogdiff, herr_mert, herr_Na]
  have hbase_nonneg : 0 ≤ ∑ q ∈ B, 1 / (q : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hz1 : (0 : ℝ) < (zCut N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (zCut N : ℝ) := by exact_mod_cast hz2
    linarith
  have hfrac : (zCut N : ℝ) / ((zCut N : ℝ) - 1) = 1 + 1 / ((zCut N : ℝ) - 1) := by
    field_simp; ring
  have hrem_z : (1 / ((zCut N : ℝ) - 1)) * ((b - a) / a + 2 * δ) ≤ δ := by
    have hba0 : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
    have hsum1 : (b - a) / a + 2 * δ ≤ (b - a) / a + 1 := by dsimp [δ]; linarith
    have hz_ge : ((b - a) / a + 1) / δ ≤ (zCut N : ℝ) - 1 := by linarith
    have hz_mul : (b - a) / a + 1 ≤ ((zCut N : ℝ) - 1) * δ := (div_le_iff₀ hδ).mp hz_ge
    rw [one_div_mul_eq_div, div_le_iff₀ hz1]
    linarith
  calc
    (∑ q ∈ B, 1 / ((q : ℝ) - 1))
        ≤ ((zCut N : ℝ) / ((zCut N : ℝ) - 1)) * ∑ q ∈ B, 1 / (q : ℝ) := h1q
    _ ≤ ((zCut N : ℝ) / ((zCut N : ℝ) - 1)) * ((b - a) / a + 2 * δ) :=
        mul_le_mul_of_nonneg_left hbase_le (div_nonneg (Nat.cast_nonneg _) hz1.le)
    _ = ((b - a) / a + 2 * δ) + (1 / ((zCut N : ℝ) - 1)) * ((b - a) / a + 2 * δ) := by
        rw [hfrac]; ring
    _ ≤ (b - a) / a + 3 * δ := by linarith
    _ ≤ (b - a) / a + 1 / 100000 := by dsimp [δ]; norm_num

theorem richert_prime_sum_upper :
    ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ qPrimes N,
        rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1)) ≤
      253 / 1000 := by
  have hbins : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.range 25,
      (∑ q ∈ (qPrimes N).filter (fun q : ℕ => (N : ℝ) ^ (tGrid i) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ (tGrid (i + 1))),
        1 / ((q : ℝ) - 1)) ≤ (tGrid (i + 1) - tGrid i) / tGrid i + 1 / 100000 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    apply mertens_bin_bound
    · unfold tGrid; positivity
    · unfold tGrid; push_cast; linarith
  filter_upwards [
    eventually_params,
    eventually_dSub_large 2,
    hbins,
    eventually_rpow_ratio_ge (1 / 1000 : ℝ) 4 (by norm_num)
  ] with N hP hDsub hbins' hgap
  obtain ⟨hN100, hd2, hz2, hzy, hyN, hd_lo, hd_hi, hz_lo, hz_hi, hy_lo, hy_hi, _, _⟩ := hP
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hlogz_le : Real.log (zCut N : ℝ) ≤ (109 / 1000 : ℝ) * Real.log (N : ℝ) := by
    calc
      Real.log (zCut N : ℝ) ≤ Real.log ((N : ℝ) ^ (109 / 1000 : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < zCut N by omega)) hz_hi
      _ = (109 / 1000 : ℝ) * Real.log (N : ℝ) := Real.log_rpow hNpos _
  have hlogy_le : Real.log (yCut N : ℝ) ≤ (356 / 1000 : ℝ) * Real.log (N : ℝ) := by
    calc
      Real.log (yCut N : ℝ) ≤ Real.log ((N : ℝ) ^ (356 / 1000 : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < yCut N by omega)) hy_hi.le
      _ = (356 / 1000 : ℝ) * Real.log (N : ℝ) := Real.log_rpow hNpos _
  have hlogy_pos : 0 < Real.log (yCut N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < yCut N by omega))
  let bin (i : ℕ) : Finset ℕ := (qPrimes N).filter (fun q : ℕ =>
    (N : ℝ) ^ (tGrid i) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ (tGrid (i + 1)))
  have hcover : qPrimes N ⊆ (Finset.range 25).biUnion bin := by
    intro q hq
    obtain ⟨hI, _, _⟩ := mem_filter.mp hq
    obtain ⟨hzq, hqy⟩ := mem_Ico.mp hI
    have hq_lo : (N : ℝ) ^ (tGrid 0) < (q : ℝ) := by
      have : tGrid 0 = 106 / 1000 := by unfold tGrid; norm_num
      rw [this]
      exact hz_lo.trans_le (by exact_mod_cast hzq)
    have hq_hi : (q : ℝ) < (N : ℝ) ^ (tGrid 25) := by
      have : tGrid 25 = 356 / 1000 := by unfold tGrid; norm_num
      rw [this]
      exact (by exact_mod_cast hqy : (q : ℝ) < (yCut N : ℝ)).trans hy_hi
    -- Find largest i < 25 with N^(tGrid i) <= q
    let S := (Finset.range 25).filter (fun i => (N : ℝ) ^ (tGrid i) ≤ (q : ℝ))
    have hS_ne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by norm_num), hq_lo.le⟩⟩
    let i := S.max' hS_ne
    have hi_mem : i ∈ S := Finset.max'_mem S hS_ne
    have hi_lt : i < 25 := mem_range.mp (mem_filter.mp hi_mem).1
    have hi_lo : (N : ℝ) ^ (tGrid i) ≤ (q : ℝ) := (mem_filter.mp hi_mem).2
    have hi_hi : (q : ℝ) < (N : ℝ) ^ (tGrid (i + 1)) := by
      by_cases h24 : i + 1 = 25
      · rwa [h24]
      · have hlt25 : i + 1 < 25 := by omega
        by_contra hge
        push Not at hge
        have hmem1 : i + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hlt25, hge⟩
        have hle := Finset.le_max' S (i + 1) hmem1
        omega
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi_lt, mem_filter.mpr ⟨hq, hi_lo, hi_hi⟩⟩
  have hterm_nonneg : ∀ q ∈ qPrimes N,
      0 ≤ rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) := by
    intro q hq
    have hw0 := (rWeight_bounds (by omega) hq).1
    have hlogz0 : 0 ≤ Real.log (zCut N : ℝ) := Real.log_natCast_nonneg _
    have hlogd0 : 0 ≤ Real.log (dSub N q : ℝ) := Real.log_natCast_nonneg _
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1.two_le
      linarith
    exact div_nonneg (mul_nonneg hw0 (div_nonneg hlogz0 hlogd0)) hq1.le
  have hle_biUnion :
      (∑ q ∈ qPrimes N,
        rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1)) ≤
      ∑ i ∈ Finset.range 25, ∑ q ∈ bin i,
        rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q hq _ => by
      obtain ⟨i, _, hqi⟩ := mem_biUnion.mp hq
      exact hterm_nonneg q (mem_filter.mp hqi).1)
    have hdisj : Set.PairwiseDisjoint (Finset.range 25 : Set ℕ) bin := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqi hqj
      have h1 := (mem_filter.mp hqi).2
      have h2 := (mem_filter.mp hqj).2
      have hmono : ∀ {u v : ℕ}, u < v → (N : ℝ) ^ (tGrid u) < (N : ℝ) ^ (tGrid v) := by
        intro u v huv
        apply Real.rpow_lt_rpow_of_exponent_lt hNgt1
        unfold tGrid
        have : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
        linarith
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (N : ℝ) ^ (tGrid (i + 1)) ≤ (N : ℝ) ^ (tGrid j) := by
          rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt'
          · exact le_rfl
          · exact (hmono hlt').le
        linarith
      · have hle : (N : ℝ) ^ (tGrid (j + 1)) ≤ (N : ℝ) ^ (tGrid i) := by
          rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt'
          · exact le_rfl
          · exact (hmono hlt').le
        linarith
    rw [Finset.sum_biUnion hdisj] at h1
    exact h1
  refine hle_biUnion.trans ?_
  calc
    (∑ i ∈ Finset.range 25, ∑ q ∈ bin i,
        rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1))
        ≤ ∑ i ∈ Finset.range 25, cBin i * ∑ q ∈ bin i, 1 / ((q : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi25 : i < 25 := mem_range.mp hi
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨hqQ, hqa, hqb⟩ := mem_filter.mp hq
          obtain ⟨_, hdSub2, _, _, _⟩ := hDsub q hqQ
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hqQ).2.1.pos
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hqQ).2.1.two_le
            linarith
          have hlogq_ge : tGrid i * Real.log (N : ℝ) ≤ Real.log (q : ℝ) := by
            calc
              tGrid i * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (tGrid i)) := (Real.log_rpow hNpos _).symm
              _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hqa
          have hw_le : rWeight N q ≤ (7 / 8 : ℝ) * (1 - tGrid i / (356 / 1000)) := by
            unfold rWeight lamW
            have hdiv : tGrid i / (356 / 1000) ≤ Real.log (q : ℝ) / Real.log (yCut N : ℝ) := by
              calc
                tGrid i / (356 / 1000) = (tGrid i * Real.log (N : ℝ)) / ((356 / 1000 : ℝ) * Real.log (N : ℝ)) := by
                  field_simp
                _ ≤ Real.log (q : ℝ) / Real.log (yCut N : ℝ) := by
                  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
                  exact div_le_div₀ hlogq0 hlogq_ge hlogy_pos hlogy_le
            linarith
          have hgap_pos : (0 : ℝ) < 404 / 1000 - tGrid (i + 1) := by
            unfold tGrid
            have : (i : ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
            push_cast; linarith
          have hdSub_ge : (N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) ≤ (dSub N q : ℝ) := by
            have hfl : (N : ℝ) ^ (81 / 200 : ℝ) < (dLvl N : ℝ) + 1 := Nat.lt_floor_add_one _
            have hd_3 : 3 * (N : ℝ) ^ (404 / 1000 : ℝ) ≤ (dLvl N : ℝ) := by
              have hsp : (N : ℝ) ^ (81 / 200 : ℝ) = (N : ℝ) ^ (404 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
              have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (404 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
              nlinarith [hgap, hsp, hfl, hge1]
            have hdiv3 : 3 * (N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) ≤ (dLvl N : ℝ) / (q : ℝ) := by
              rw [le_div_iff₀ hqpos]
              calc
                3 * (N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) * (q : ℝ)
                    ≤ 3 * (N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) * (N : ℝ) ^ (tGrid (i + 1)) := by gcongr
                _ = 3 * ((N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) * (N : ℝ) ^ (tGrid (i + 1))) := by ring
                _ = 3 * (N : ℝ) ^ (404 / 1000 : ℝ) := by rw [← Real.rpow_add hNpos]; ring_nf
                _ ≤ (dLvl N : ℝ) := hd_3
            have hsub_fl : (dLvl N : ℝ) / (q : ℝ) < (dSub N q : ℝ) + 1 := by
              have h1 : dLvl N < (dLvl N / q + 1) * q := by
                have := Nat.div_add_mod (dLvl N) q
                have := Nat.mod_lt (dLvl N) (mem_filter.mp hqQ).2.1.pos
                nlinarith
              have h1R : (dLvl N : ℝ) < ((dSub N q : ℝ) + 1) * (q : ℝ) := by
                unfold dSub; exact_mod_cast h1
              exact (div_lt_iff₀ hqpos).mpr h1R
            have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (404 / 1000 - tGrid (i + 1)) :=
              Real.one_le_rpow hN1 hgap_pos.le
            linarith
          have hlogd_ge : (404 / 1000 - tGrid (i + 1)) * Real.log (N : ℝ) ≤ Real.log (dSub N q : ℝ) := by
            calc
              (404 / 1000 - tGrid (i + 1)) * Real.log (N : ℝ) =
                  Real.log ((N : ℝ) ^ (404 / 1000 - tGrid (i + 1))) := (Real.log_rpow hNpos _).symm
              _ ≤ Real.log (dSub N q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hdSub_ge
          have hlograt : Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ) ≤
              (109 / 1000 : ℝ) / (404 / 1000 - tGrid (i + 1)) := by
            calc
              Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)
                  ≤ ((109 / 1000 : ℝ) * Real.log (N : ℝ)) / ((404 / 1000 - tGrid (i + 1)) * Real.log (N : ℝ)) :=
                    div_le_div₀ (by positivity) hlogz_le (mul_pos hgap_pos hlogN) hlogd_ge
              _ = (109 / 1000 : ℝ) / (404 / 1000 - tGrid (i + 1)) := by field_simp
          have hw0 : 0 ≤ rWeight N q := (rWeight_bounds (by omega) hqQ).1
          have hlogz0 : 0 ≤ Real.log (zCut N : ℝ) := Real.log_natCast_nonneg _
          have hlogd_pos : 0 < Real.log (dSub N q : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < dSub N q by omega))
          have hmul_le : rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) ≤ cBin i := by
            unfold cBin
            exact mul_le_mul hw_le hlograt (div_nonneg hlogz0 hlogd_pos.le)
              (by
                have hiR : (i : ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
                have : (106 / 1000 + (i : ℝ) / 100) / (356 / 1000) ≤ 1 := by linarith
                unfold tGrid; linarith)
          calc
            rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1)
                ≤ cBin i / ((q : ℝ) - 1) := div_le_div_of_nonneg_right hmul_le hq1.le
            _ = cBin i * (1 / ((q : ℝ) - 1)) := by ring
    _ ≤ ∑ i ∈ Finset.range 25, cBin i * ((tGrid (i + 1) - tGrid i) / tGrid i + 1 / 100000) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hbins' i hi) (cBin_nonneg (mem_range.mp hi))
    _ ≤ 253 / 1000 := numeric_step_sum_le

/-! ### Section 7: Singular Series Comparison and Final Assembly -/

theorem one_le_singD (N : ℕ) : 1 ≤ singD N := by
  unfold singD
  have h : (∏ _t ∈ N.primeFactors.filter (fun t => 2 < t), (1 : ℝ)) ≤
      ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ) - 1) / ((t : ℝ) - 2) := by
    apply Finset.prod_le_prod₀
    · intro _ _; norm_num
    · intro t ht
      have h2 : (2 : ℝ) < (t : ℝ) := by exact_mod_cast (mem_filter.mp ht).2
      exact (one_le_div (by linarith)).mpr (by linarith)
  simpa using h

theorem singD_pos (N : ℕ) : 0 < singD N :=
  lt_of_lt_of_le zero_lt_one (one_le_singD N)

theorem sieveV_ge_singD_div_log :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      c * singD N / Real.log (N : ℝ) ≤ sieveV N (zCut N) := by
  open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens in
  obtain ⟨Cm, hCm, hMert⟩ := mertensSecond
  let Dconst : ℝ := mertensSecondConstant + Cm / Real.log 2 + 10 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)
  refine ⟨Real.exp (-Dconst) / 1024, by positivity, ?_⟩
  filter_upwards [eventually_params] with N hP he
  obtain ⟨hN100, _, hz2, hzy, hyN, _, _, _, _, _, _, _, h10z⟩ := hP
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  let Z := zCut N
  let allOdd := (Finset.range Z).filter (fun r => r.Prime ∧ 2 < r)
  let divSmall := N.primeFactors.filter (fun r => 2 < r ∧ r < Z)
  let divBig := N.primeFactors.filter (fun r => 2 < r ∧ Z ≤ r)
  -- Split allOdd into sievingPrimes N Z and divSmall
  have hdisj : Disjoint (sievingPrimes N Z) divSmall := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (mem_filter.mp hr1).2.2 (Nat.mem_primeFactors.mp (mem_filter.mp hr2).1).2.1
  have hunion : sievingPrimes N Z ∪ divSmall = allOdd := by
    ext r
    simp only [mem_union, sievingPrimes, divSmall, allOdd, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hrZ, hrp, hrnd⟩ | ⟨⟨hrp, _, _⟩, h2, hrZ⟩)
      · have hne : r ≠ 2 := fun e => hrnd (e ▸ even_iff_two_dvd.mp he)
        exact ⟨hrZ, hrp, by have := hrp.two_le; omega⟩
      · exact ⟨hrZ, hrp, h2⟩
    · rintro ⟨hrZ, hrp, h2⟩
      by_cases hdvd : r ∣ N
      · exact Or.inr ⟨⟨hrp, hdvd, by omega⟩, h2, hrZ⟩
      · exact Or.inl ⟨hrZ, hrp, hdvd⟩
  have hprod_all : (∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1))) =
      sieveV N Z * ∏ r ∈ divSmall, ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
    unfold sieveV
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    have h2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1
    have hne : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hdivSmall_pos : 0 < ∏ r ∈ divSmall, ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
    apply Finset.prod_pos
    intro r hr
    have h2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1
    exact div_pos (by linarith) (by linarith)
  have hV_eq : sieveV N Z =
      (∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1))) * ∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
    have hinv : (∏ r ∈ divSmall, ((r : ℝ) - 2) / ((r : ℝ) - 1)) *
        (∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro r hr
      have h2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1
      have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (r : ℝ) - 2 ≠ 0 := by linarith
      field_simp
    calc
      sieveV N Z = sieveV N Z * ((∏ r ∈ divSmall, ((r : ℝ) - 2) / ((r : ℝ) - 1)) *
          (∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2))) := by rw [hinv, mul_one]
      _ = (sieveV N Z * ∏ r ∈ divSmall, ((r : ℝ) - 2) / ((r : ℝ) - 1)) *
            ∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2) := by ring
      _ = (∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1))) *
            ∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2) := by rw [hprod_all]
  -- Bound the tail divBig: card < 10 and each factor <= 2
  have hsing_split : singD N =
      (∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2)) *
      (∏ r ∈ divBig, ((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
    unfold singD
    have hdisj2 : Disjoint divSmall divBig := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (mem_filter.mp hr1).2.2
      have h2 := (mem_filter.mp hr2).2.2
      omega
    have hunion2 : divSmall ∪ divBig = N.primeFactors.filter (fun t => 2 < t) := by
      ext r
      simp only [mem_union, divSmall, divBig, mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hlt : r < Z
        · exact Or.inl ⟨h1, h2, hlt⟩
        · exact Or.inr ⟨h1, h2, by omega⟩
    rw [← hunion2, Finset.prod_union hdisj2]
  have hbig_card : divBig.card ≤ 10 := by
    by_contra hgt
    push Not at hgt
    have hprod_ge : Z ^ divBig.card ≤ ∏ r ∈ divBig, r := by
      calc
        Z ^ divBig.card = ∏ _r ∈ divBig, Z := by simp
        _ ≤ ∏ r ∈ divBig, r := Finset.prod_le_prod (fun r hr => (mem_filter.mp hr).2.2)
    have hprod_le : ∏ r ∈ divBig, r ≤ N := by
      have hdvd : ∏ r ∈ divBig, r ∣ N :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N)
      exact Nat.le_of_dvd (by omega) hdvd
    have hpow : Z ^ 10 ≤ Z ^ divBig.card := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [Z] at hprod_ge hpow
    omega
  have hbig_prod : (∏ r ∈ divBig, ((r : ℝ) - 1) / ((r : ℝ) - 2)) ≤ 1024 := by
    calc
      (∏ r ∈ divBig, ((r : ℝ) - 1) / ((r : ℝ) - 2))
          ≤ ∏ _r ∈ divBig, (2 : ℝ) := by
            apply Finset.prod_le_prod₀
            · intro r hr
              have h2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1
              exact div_nonneg (by linarith) (by linarith)
            · intro r hr
              have h3 : (3 : ℝ) ≤ (r : ℝ) := by
                have := (mem_filter.mp hr).2.1
                exact_mod_cast (show 3 ≤ r by omega)
              rw [div_le_iff₀ (by linarith)]
              linarith
      _ = (2 : ℝ) ^ divBig.card := by simp
      _ ≤ (2 : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ (by norm_num) hbig_card
      _ = 1024 := by norm_num
  have hdivSmall_ge : singD N / 1024 ≤ ∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
    have hsm_nn : 0 ≤ ∏ r ∈ divSmall, ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
      apply Finset.prod_nonneg
      intro r hr
      have h2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1
      exact div_nonneg (by linarith) (by linarith)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1024), hsing_split]
    exact mul_le_mul_of_nonneg_left hbig_prod hsm_nn
  -- Lower bound on ∏ r ∈ allOdd, (1 - 1 / (r - 1)) via mertensSecond
  have hall_ge : Real.exp (-Dconst) / Real.log (N : ℝ) ≤ ∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1)) := by
    have hpos_r : ∀ r ∈ allOdd, 0 < 1 - 1 / ((r : ℝ) - 1) := by
      intro r hr
      have h3 : (3 : ℝ) ≤ (r : ℝ) := by
        have := (mem_filter.mp hr).2.2
        exact_mod_cast (show 3 ≤ r by omega)
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    have hprod_pos : 0 < ∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1)) := Finset.prod_pos hpos_r
    have hlog_eq : Real.log (∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1))) =
        ∑ r ∈ allOdd, Real.log (1 - 1 / ((r : ℝ) - 1)) :=
      Real.log_prod (fun r hr => (hpos_r r hr).ne')
    have hloc : ∀ r ∈ allOdd, -(1 / (r : ℝ)) - 10 * (1 / (r : ℝ) ^ 2) ≤ Real.log (1 - 1 / ((r : ℝ) - 1)) := by
      intro r hr
      have h3 : (3 : ℝ) ≤ (r : ℝ) := by
        have := (mem_filter.mp hr).2.2
        exact_mod_cast (show 3 ≤ r by omega)
      have hpos : 0 < (r : ℝ) - 1 := by linarith
      have h := (abs_le.mp (abs_log_one_sub_add_le
        (one_div_pos.mpr hpos)
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (r : ℝ) - 1)))).1
      have hdiff : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) ≤ 2 / (r : ℝ) ^ 2 := by
        field_simp; nlinarith
      have hs : 1 / ((r : ℝ) - 1) ≤ 2 / (r : ℝ) := by
        rw [div_le_div_iff₀ hpos (by linarith)]; linarith
      have hs2 := pow_le_pow_left₀ (one_div_nonneg.mpr hpos.le) hs 2
      ring_nf at hs2 hdiff h ⊢
      linarith
    have hsum := Finset.sum_le_sum hloc
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← hlog_eq] at hsum
    have hsub : allOdd ⊆ primesUpTo N := by
      intro r hr
      obtain ⟨hrZ, hrp, _⟩ := mem_filter.mp hr
      have hZN : Z ≤ N := by
        dsimp only [Z]
        omega
      exact mem_primesUpTo.mpr ⟨hrp, (mem_range.mp hrZ).le.trans hZN⟩
    have hsmall : (∑ r ∈ allOdd, 1 / (r : ℝ)) ≤ primeReciprocalSum N :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2sum : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hsq := h2sum.sum_le_tsum allOdd (fun _ _ => by positivity)
    have hM' := (abs_le.mp (hMert (N : ℝ) hNR)).2
    simp only [Nat.floor_natCast] at hM'
    have hdiv : Cm / Real.log (N : ℝ) ≤ Cm / Real.log 2 :=
      div_le_div_of_nonneg_left hCm.le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hNR)
    have hb : -Dconst - Real.log (Real.log (N : ℝ)) ≤
        Real.log (∏ r ∈ allOdd, (1 - 1 / ((r : ℝ) - 1))) := by
      dsimp [Dconst]
      linarith
    have hexp := Real.exp_le_exp.mpr hb
    rwa [Real.exp_sub, Real.exp_log hL, Real.exp_log hprod_pos] at hexp
  rw [hV_eq]
  have h1 : (Real.exp (-Dconst) / 1024) * singD N / Real.log (N : ℝ) =
      (Real.exp (-Dconst) / Real.log (N : ℝ)) * (singD N / 1024) := by ring
  rw [h1]
  exact mul_le_mul hall_ge hdivSmall_ge (div_nonneg (singD_pos N).le (by norm_num))
    (Finset.prod_nonneg (fun r hr => by
      have h3 : (3 : ℝ) ≤ (r : ℝ) := by
        have := (mem_filter.mp hr).2.2
        exact_mod_cast (show 3 ≤ r by omega)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))))

theorem nonSqfree_and_log_err_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
      Real.log (N : ℝ) + ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ) ≤
        3 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hlog3_z : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ (100 / 1000 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 100 / 1000))
  filter_upwards [
    eventually_params,
    hlog3_z,
    eventually_rpow_ratio_ge (6 / 1000 : ℝ) 4 (by norm_num),
    eventually_rpow_ratio_ge (217 / 1000 : ℝ) 10 (by norm_num)
  ] with N hP hlog3 h6 h217
  obtain ⟨hN100, _, hz2, _, _, _, _, hz_lo, _, _, _, _, _⟩ := hP
  intro H hHlen
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog3' : (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ (100 / 1000 : ℝ) := by
    have := hlog3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    exact this
  have hH_ge_100 : (N : ℝ) ^ (100 / 1000 : ℝ) ≤ (H : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (100 / 1000 : ℝ) ≤ 817 / 1000)).trans hHlen
  have hlog_err : Real.log (N : ℝ) ≤ (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogN)]
    calc
      Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 3 := by ring
      _ ≤ (N : ℝ) ^ (100 / 1000 : ℝ) := hlog3'
      _ ≤ (H : ℝ) := hH_ge_100
  have hcard := nonSqfreeHits_card_le (N := N) (H := H) hz2
  have hzm1_ge : (Real.log (N : ℝ)) ^ 3 ≤ ((zCut N - 1 : ℕ) : ℝ) := by
    have hz4 : 4 * (N : ℝ) ^ (100 / 1000 : ℝ) ≤ (zCut N : ℝ) := by
      have hsp : (N : ℝ) ^ (106 / 1000 : ℝ) = (N : ℝ) ^ (100 / 1000 : ℝ) * (N : ℝ) ^ (6 / 1000 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hnn := Real.rpow_nonneg hNpos.le (100 / 1000 : ℝ)
      nlinarith only [h6, hsp, hz_lo, hnn]
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (100 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hcast : ((zCut N - 1 : ℕ) : ℝ) = (zCut N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ zCut N), Nat.cast_one]
    rw [hcast]
    linarith only [hlog3', hz4, hge1]
  have hterm1 : (H : ℝ) / ((zCut N - 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
      (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hzm1_pos : (0 : ℝ) < ((zCut N - 1 : ℕ) : ℝ) := lt_of_lt_of_le (pow_pos hlogN 3) hzm1_ge
    calc
      (H : ℝ) / ((zCut N - 1 : ℕ) : ℝ) * Real.log (N : ℝ)
          ≤ (H : ℝ) / (Real.log (N : ℝ)) ^ 3 * Real.log (N : ℝ) := by gcongr
      _ = (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
            have hne : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
            field_simp
  have hterm2 : (2 * (Nat.sqrt N : ℝ) + 2) * Real.log (N : ℝ) ≤
      (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hsqN : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le N
      exact (Real.le_sqrt (Nat.cast_nonneg _) hNpos.le).mpr h1
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h4 : 2 * (Nat.sqrt N : ℝ) + 2 ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hsqN, hge1]
    rw [le_div_iff₀ (sq_pos_of_pos hlogN)]
    have hnn12 : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hnn100 : 0 ≤ (N : ℝ) ^ (100 / 1000 : ℝ) := Real.rpow_nonneg hNpos.le _
    calc
      (2 * (Nat.sqrt N : ℝ) + 2) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2
          = (2 * (Nat.sqrt N : ℝ) + 2) * (Real.log (N : ℝ)) ^ 3 := by ring
      _ ≤ (4 * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right h4 (pow_nonneg hlogN.le 3)
      _ ≤ (4 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (100 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog3' (by linarith)
      _ = 4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (100 / 1000 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (217 / 1000 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (100 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [h217]) (mul_nonneg hnn12 hnn100)
      _ = (N : ℝ) ^ (817 / 1000 : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      _ ≤ (H : ℝ) := hHlen
  have hmul := mul_le_mul_of_nonneg_right hcard hlogN.le
  have hexp : ((H : ℝ) / ((zCut N - 1 : ℕ) : ℝ) + 2 * (Nat.sqrt N : ℝ) + 2) * Real.log (N : ℝ) =
      (H : ℝ) / ((zCut N - 1 : ℕ) : ℝ) * Real.log (N : ℝ) +
        (2 * (Nat.sqrt N : ℝ) + 2) * Real.log (N : ℝ) := by ring
  have h3eq : (H : ℝ) / (Real.log (N : ℝ)) ^ 2 + (H : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      (H : ℝ) / (Real.log (N : ℝ)) ^ 2 = 3 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith only [hlog_err, hterm1, hterm2, hmul, hexp, h3eq]

theorem main_theorem :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ H →
      a * singD N * H ≤ ((targetG N H ∪ targetT N H).card : ℝ) * (Real.log N) ^ 2 := by
  obtain ⟨cV, hcV, hV⟩ := sieveV_ge_singD_div_log
  let cMain : ℝ := (1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) * (1 / 2 : ℝ) * cV
  have hcMain : 0 < cMain := by dsimp [cMain]; positivity
  have hlog_big : ∀ᶠ N : ℕ in atTop, 16 / cMain ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have hev : ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, Even N → H ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ H →
      (cMain / 2) * singD N * H ≤ ((targetG N H ∪ targetT N H).card : ℝ) * (Real.log N) ^ 2 := by
    filter_upwards [
      eventually_params,
      eventually_uEnd_bounds 4,
      mainSieve_lower_bound,
      perQ_upper_bound,
      bv_total_error_bound,
      richert_prime_sum_upper,
      hV,
      hlog_big,
      nonSqfree_and_log_err_bound
    ] with N hP huB hLower hUpper hBVerr hRsum hVN hlogbig hNonSq
    obtain ⟨hN100, hd2, hz2, hzy, _, _, _, _, _, hy_lo, _, h73, _⟩ := hP
    intro H he hHN hHlen
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hy2 : 2 ≤ yCut N := by omega
    obtain ⟨_, hu_half, _, _, _, _, _⟩ := huB H hHN hHlen
    have hLow := hLower H he
    have hBV := hBVerr H hHN hHlen
    have hVge := hVN he
    have hNS := hNonSq H hHlen
    let E_bv : ℝ := ∑ m ∈ Finset.Icc 1 (dLvl N),
      ((endpointError (uEnd N H : ℝ) m : ℝ) +
        (Chebyshev.psi (uEnd N H) - Chebyshev.theta (uEnd N H)))
    have hUpSum : (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ))) ≤
        ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
          (uEnd N H : ℝ) * sieveV N (zCut N) * (253 / 1000 : ℝ) + E_bv := by
      have h1 : (∑ q ∈ qPrimes N, rWeight N q * (∑ p ∈ qHits N H q, Real.log (p : ℝ))) ≤
          ∑ q ∈ qPrimes N, rWeight N q *
            (((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
              (uEnd N H : ℝ) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) +
            perQErr N H q) := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (hUpper H he q hq) (rWeight_bounds hy2 hq).1
      have h2 : (∑ q ∈ qPrimes N, rWeight N q *
            (((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
              (uEnd N H : ℝ) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1) +
            perQErr N H q)) =
          ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
            (uEnd N H : ℝ) * sieveV N (zCut N) *
            (∑ q ∈ qPrimes N,
              rWeight N q * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) / ((q : ℝ) - 1)) +
          (∑ q ∈ qPrimes N, rWeight N q * perQErr N H q) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro q _
        ring
      have hfactor_nn : 0 ≤ ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
          (uEnd N H : ℝ) * sieveV N (zCut N) :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (sieveV_pos he).le
      have h3 := mul_le_mul_of_nonneg_left hRsum hfactor_nn
      have h4 := sum_perQErr_le (N := N) (H := H) (by omega) hy2
      linarith only [h1, h2, h3, h4]
    have hComb := weighted_sieve_combinatorial_le (H := H) (by omega) hy2 hy_lo h73
    have hNet : ((1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
        (uEnd N H : ℝ) * sieveV N (zCut N) - 2 * E_bv ≤
        ((targetG N H ∪ targetT N H).card : ℝ) * Real.log (N : ℝ) +
          Real.log (N : ℝ) + ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ) := by
      have hdiff_coef : (1 / 100 : ℝ) ≤ (4 / 15 - 1 / 500 : ℝ) - (201 / 200 : ℝ) * (253 / 1000 : ℝ) := by
        norm_num
      have hbase_nn : 0 ≤ (2 * Real.exp Real.eulerMascheroniConstant) * (uEnd N H : ℝ) * sieveV N (zCut N) :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (sieveV_pos he).le
      have hcoef_mul := mul_le_mul_of_nonneg_right hdiff_coef hbase_nn
      linarith only [hLow, hUpSum, hComb, hcoef_mul]
    have hMain_ge : cMain * singD N * (H : ℝ) / Real.log (N : ℝ) ≤
        ((1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
          (uEnd N H : ℝ) * sieveV N (zCut N) := by
      have hc0 : 0 ≤ (1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) := by positivity
      calc
        cMain * singD N * (H : ℝ) / Real.log (N : ℝ)
            = ((1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
                ((H : ℝ) / 2) * (cV * singD N / Real.log (N : ℝ)) := by dsimp [cMain]; ring
        _ ≤ ((1 / 100 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
              (uEnd N H : ℝ) * sieveV N (zCut N) := by
              have h1 := mul_le_mul_of_nonneg_left hu_half hc0
              have h2 : 0 ≤ cV * singD N / Real.log (N : ℝ) :=
                div_nonneg (mul_nonneg hcV.le (singD_pos N).le) hlogN.le
              exact mul_le_mul h1 hVge h2 (mul_nonneg hc0 (Nat.cast_nonneg _))
    have hTotErr : 2 * E_bv + (Real.log (N : ℝ) + ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ)) ≤
        (cMain / 2) * singD N * (H : ℝ) / Real.log (N : ℝ) := by
      have h7 : 2 * E_bv + (Real.log (N : ℝ) + ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ)) ≤
          7 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        dsimp only [E_bv] at *
        have h7eq : 2 * (2 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2) + 3 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 =
            7 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
        linarith only [hBV, hNS, h7eq]
      have h7_le : 7 / Real.log (N : ℝ) ≤ cMain / 2 := by
        rw [div_le_iff₀ hlogN]
        have := (div_le_iff₀ hcMain).mp hlogbig
        linarith only [this]
      have hD1 : 1 ≤ singD N := one_le_singD N
      calc
        2 * E_bv + (Real.log (N : ℝ) + ((nonSqfreeHits N H).card : ℝ) * Real.log (N : ℝ))
            ≤ 7 * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 := h7
        _ = (7 / Real.log (N : ℝ)) * ((H : ℝ) / Real.log (N : ℝ)) := by ring
        _ ≤ (cMain / 2) * ((H : ℝ) / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h7_le (div_nonneg (Nat.cast_nonneg _) hlogN.le)
        _ ≤ (cMain / 2) * (singD N * ((H : ℝ) / Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (div_nonneg (Nat.cast_nonneg _) hlogN.le) hD1) (by positivity)
        _ = (cMain / 2) * singD N * (H : ℝ) / Real.log (N : ℝ) := by ring
    have hFinal_div : (cMain / 2) * singD N * (H : ℝ) / Real.log (N : ℝ) ≤
        ((targetG N H ∪ targetT N H).card : ℝ) * Real.log (N : ℝ) := by
      have hhalf : cMain * singD N * (H : ℝ) / Real.log (N : ℝ) -
          (cMain / 2) * singD N * (H : ℝ) / Real.log (N : ℝ) =
          (cMain / 2) * singD N * (H : ℝ) / Real.log (N : ℝ) := by ring
      linarith only [hMain_ge, hNet, hTotErr, hhalf]
    have hmul := mul_le_mul_of_nonneg_right hFinal_div hlogN.le
    rw [div_mul_cancel₀ _ hlogN.ne'] at hmul
    simpa only [mul_assoc, sq] using hmul
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨cMain / 2, half_pos hcMain, N₀, fun N H hN he hHN hHlen => hN₀ N hN H he hHN hHlen⟩

end

end Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4_aux

theorem Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4 :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N → (N:ℝ)^(817/1000:ℝ) ≤ H →
        let G := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ((N-p).Prime ∨ ((N-p).minFac.Prime ∧ ((N-p)/(N-p).minFac).Prime)))
        let T := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ N-p=q*r*s ∧
          N^73 ≤ q^800 ∧ N^73 ≤ r^800 ∧ N^73 ≤ s^800)
        let D : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t:ℝ)-1)/((t:ℝ)-2)
        a*D*H ≤ ((G ∪ T).card:ℝ)*(Real.log N)^2 :=
  Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4_aux.main_theorem

