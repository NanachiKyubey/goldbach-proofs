import Mathlib.Analysis.Real.Sqrt
import Conjectures.Goldbach.MertensSmallRangeCert

namespace Taskf2e0f9580cc713320cfa2bdbAux

open Finset

def D : ℕ := 1000000000

def atanhSum7 (u v : ℕ) : ℕ :=
  let a := u - v
  let b := u + v
  let a2 := a * a
  let b2 := b * b
  let a3 := a * a2
  let b3 := b * b2
  let a5 := a3 * a2
  let b5 := b3 * b2
  let a7 := a5 * a2
  let b7 := b5 * b2
  let a9 := a7 * a2
  let b9 := b7 * b2
  let a11 := a9 * a2
  let b11 := b9 * b2
  let a13 := a11 * a2
  let b13 := b11 * b2
  (2 * D * a) / b + (2 * D * a3) / (3 * b3) + (2 * D * a5) / (5 * b5) +
  (2 * D * a7) / (7 * b7) + (2 * D * a9) / (9 * b9) + (2 * D * a11) / (11 * b11) +
  (2 * D * a13) / (13 * b13)

def coreLo (u v : ℕ) : ℕ := atanhSum7 u v

def coreUp (u v : ℕ) : ℕ := atanhSum7 u v + 164

def logLo (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * 693147180 + coreLo u (v * 2 ^ k)

def logUp (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * 693147181 + coreUp u (v * 2 ^ k)

def logLogLo (n : ℕ) : ℕ := logLo (logLo n 1) D

def logLogUp (n : ℕ) : ℕ := logUp (logUp n 1) D

def bonusLo (b : ℕ) : ℕ :=
  (20 * D * D) / ((Nat.sqrt (100 * b) + 1) * logUp b 1)

private theorem atanh_pows (x : ℕ) :
    x * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) = x ^ 13 ∧
    x * (x * x) * (x * x) * (x * x) * (x * x) * (x * x) = x ^ 11 ∧
    x * (x * x) * (x * x) * (x * x) * (x * x) = x ^ 9 ∧
    x * (x * x) * (x * x) * (x * x) = x ^ 7 ∧
    x * (x * x) * (x * x) = x ^ 5 ∧
    x * (x * x) = x ^ 3 := by
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem atanhSum7_eq_sum (u v : ℕ) :
    atanhSum7 u v = ∑ i ∈ range 7,
      (2 * D * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1)) := by
  have ha := atanh_pows (u - v)
  have hb := atanh_pows (u + v)
  simp only [atanhSum7, sum_range_succ, sum_range_zero, zero_add]
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
  simp only [Nat.mul_zero, Nat.zero_add, pow_one, one_mul]

private theorem core_bounds (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    (coreLo u v : ℝ) / (D : ℝ) ≤ Real.log ((u : ℝ) / (v : ℝ)) ∧
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (coreUp u v : ℝ) / (D : ℝ) := by
  have hD : 0 < (D : ℝ) := by norm_num [D]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + (v : ℝ) := by positivity
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvuR) hpos.le
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hpos).2
    linarith only [huvR]
  have ht1 : t < 1 := ht3.trans_lt (by norm_num)
  have htRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    dsimp [t]
    field_simp
    ring
  let term : ℕ → ℕ := fun i =>
    (2 * D * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))
  have htermEq (i : ℕ) :
      2 * (D : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
        ((2 * D * (u - v) ^ (2 * i + 1) : ℕ) : ℝ) /
          (((2 * i + 1) * (u + v) ^ (2 * i + 1) : ℕ) : ℝ) := by
    dsimp [t]
    push_cast [Nat.cast_sub hvu]
    rw [div_pow]
    field_simp [hpos.ne']
  have htermLo (i : ℕ) :
      (term i : ℝ) ≤ 2 * (D : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    rw [htermEq i]
    exact Nat.cast_div_le
  have htermHi (i : ℕ) :
      2 * (D : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ (term i : ℝ) + 1 := by
    rw [htermEq i]
    let A : ℕ := 2 * D * (u - v) ^ (2 * i + 1)
    let B : ℕ := (2 * i + 1) * (u + v) ^ (2 * i + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
    apply (div_le_iff₀ hBR).2
    have h := (Nat.lt_mul_div_succ A hB).le
    simpa [term, A, B, Nat.cast_mul, Nat.cast_add, mul_comm] using
      (show (A : ℝ) ≤ ((B * (A / B + 1) : ℕ) : ℝ) by exact_mod_cast h)
  have hsumLo : ((atanhSum7 u v : ℕ) : ℝ) ≤
      2 * (D : ℝ) * ∑ i ∈ range 7, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    rw [atanhSum7_eq_sum, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => htermLo i
  have hsumHi : 2 * (D : ℝ) * (∑ i ∈ range 7, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
      ((atanhSum7 u v : ℕ) : ℝ) + 7 := by
    rw [atanhSum7_eq_sum, Nat.cast_sum, mul_sum]
    calc
      _ ≤ ∑ i ∈ range 7, ((term i : ℝ) + 1) := sum_le_sum fun i _ => htermHi i
      _ = _ := by simp [sum_add_distrib, term]
  constructor
  · apply (div_le_iff₀ hD).2
    have hser := Real.sum_range_le_log_div ht0 ht1 7
    rw [htRatio] at hser
    have hscaled : 2 * (D : ℝ) * (∑ i ∈ range 7, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
        Real.log ((u : ℝ) / (v : ℝ)) * (D : ℝ) := by
      calc
        _ ≤ 2 * (D : ℝ) * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hser
        _ = _ := by ring
    exact hsumLo.trans hscaled
  · have htail : 2 * (D : ℝ) * (t ^ (15 : ℕ) / (1 - t ^ 2)) ≤ 157 := by
      have htSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht0 ht3 2
      have hden : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
      have hden_le : 1 - (1 / 3 : ℝ) ^ (2 : ℕ) ≤ 1 - t ^ (2 : ℕ) := by linarith
      calc
        _ ≤ 2 * (D : ℝ) * ((1 / 3 : ℝ) ^ (15 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) := by
          gcongr
        _ ≤ _ := by norm_num [D]
    have hser := Real.log_div_le_sum_range_add ht0 ht1 7
    rw [htRatio] at hser
    have hscaled : Real.log ((u : ℝ) / (v : ℝ)) * (D : ℝ) ≤
        2 * (D : ℝ) * (∑ i ∈ range 7, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
          2 * (D : ℝ) * (t ^ (15 : ℕ) / (1 - t ^ 2)) := by
      calc
        _ = (2 * (D : ℝ)) * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by ring
        _ ≤ _ := by
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hser
    apply (le_div_iff₀ hD).2
    change _ ≤ ((atanhSum7 u v + 164 : ℕ) : ℝ)
    push_cast
    linarith only [hscaled, hsumHi, htail]

private theorem log_bounds (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    (logLo u v : ℝ) / (D : ℝ) ≤ Real.log ((u : ℝ) / (v : ℝ)) ∧
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (logUp u v : ℝ) / (D : ℝ) := by
  let k := Nat.log 2 (u / v)
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlow : v * 2 ^ k ≤ u := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have hhigh : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h.le
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := hvR.trans_le (by exact_mod_cast hvu)
  have hfactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast
    field_simp [hvR.ne']
  have hcore := core_bounds u (v * 2 ^ k) (by positivity) hlow hhigh
  push_cast at hcore
  have hlog2Lo : (693147180 : ℝ) / (D : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num [D] at h ⊢
    linarith
  have hlog2Hi : Real.log 2 ≤ (693147181 : ℝ) / (D : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num [D] at h ⊢
    linarith
  rw [hfactor, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  constructor
  · change ((k * 693147180 + coreLo u (v * 2 ^ k) : ℕ) : ℝ) / (D : ℝ) ≤ _
    push_cast
    rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hlog2Lo (Nat.cast_nonneg k)) hcore.1
  · change _ ≤ ((k * 693147181 + coreUp u (v * 2 ^ k) : ℕ) : ℝ) / (D : ℝ)
    push_cast
    rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hlog2Hi (Nat.cast_nonneg k)) hcore.2

private theorem log_log_ge_logLogLo (n : ℕ) (hn : 1 ≤ n) (hD : D ≤ logLo n 1) :
    (logLogLo n : ℝ) / (D : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have h1 := (log_bounds n 1 (by decide) hn).1
  simp only [Nat.cast_one, div_one] at h1
  have h2 := (log_bounds (logLo n 1) D (by decide) hD).1
  have hpos : (0 : ℝ) < (logLo n 1 : ℝ) / (D : ℝ) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    have hle : (D : ℝ) ≤ (logLo n 1 : ℝ) := by exact_mod_cast hD
    exact div_pos (hDpos.trans_le hle) hDpos
  exact h2.trans (Real.log_le_log hpos h1)

private theorem log_log_le_logLogUp (n : ℕ) (hn : 3 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤ (logLogUp n : ℝ) / (D : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3 : (1 : ℝ) < Real.log 3 := (by norm_num : (1 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9
  have hlog : 1 < Real.log (n : ℝ) := hlog3.trans_le (Real.log_le_log (by norm_num) hnR)
  have h1 := (log_bounds n 1 (by decide) (by omega)).2
  simp only [Nat.cast_one, div_one] at h1
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hbound : (D : ℝ) ≤ (logUp n 1 : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hDpos).1 (hlog.le.trans h1)
  have hnat : D ≤ logUp n 1 := by exact_mod_cast hbound
  exact (Real.log_le_log (by linarith) h1).trans (log_bounds (logUp n 1) D (by decide) hnat).2

private theorem bonusLo_le (b : ℕ) (hb : 2 ≤ b) :
    (bonusLo b : ℝ) / (D : ℝ) ≤ (2 : ℝ) / (√(b : ℝ) * Real.log (b : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsqrtPos : 0 < √(b : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlogPos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hlogUp := (log_bounds b 1 (by decide) (by omega)).2
  simp only [Nat.cast_one, div_one] at hlogUp
  have hLpos : (0 : ℝ) < (logUp b 1 : ℝ) := by
    have h0 : (0 : ℝ) < (logUp b 1 : ℝ) / (D : ℝ) := hlogPos.trans_le hlogUp
    exact (div_pos_iff_of_pos_right hDpos).mp h0
  have hsqNat : 100 * b ≤ (Nat.sqrt (100 * b) + 1) ^ 2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt (100 * b)).le
  have hsqR : (b : ℝ) ≤ (((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) / 10) ^ 2 := by
    have hcast : (100 : ℝ) * (b : ℝ) ≤ ((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsqNat
    nlinarith
  have hsqrtLe : √(b : ℝ) ≤ ((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) / 10 := by
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hsqR⟩
  have hprodLe : √(b : ℝ) * Real.log (b : ℝ) ≤
      (((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) * (logUp b 1 : ℝ)) / (10 * (D : ℝ)) := by
    calc
      √(b : ℝ) * Real.log (b : ℝ) ≤
          (((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) / 10) * ((logUp b 1 : ℝ) / (D : ℝ)) :=
        mul_le_mul hsqrtLe hlogUp hlogPos.le (by positivity)
      _ = _ := by ring
  have hdiv : ((bonusLo b : ℕ) : ℝ) ≤
      ((20 * D * D : ℕ) : ℝ) / (((Nat.sqrt (100 * b) + 1) * logUp b 1 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hsPos : (0 : ℝ) < ((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) := by positivity
  calc
    (bonusLo b : ℝ) / (D : ℝ) ≤
        (((20 * D * D : ℕ) : ℝ) / (((Nat.sqrt (100 * b) + 1) * logUp b 1 : ℕ) : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_right hdiv hDpos.le
    _ = (2 : ℝ) / ((((Nat.sqrt (100 * b) + 1 : ℕ) : ℝ) * (logUp b 1 : ℝ)) / (10 * (D : ℝ))) := by
      push_cast
      field_simp [hDpos.ne', hsPos.ne', hLpos.ne']
      ring
    _ ≤ (2 : ℝ) / (√(b : ℝ) * Real.log (b : ℝ)) := by
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrtPos hlogPos) hprodLe

def Pmid : ℕ := 810162134158954261

def Phi : ℕ := 7772261426174025435610141419708241835759938240303092586410286091109232624178224503567005536649306769769

def fastPrime6 (n : ℕ) : Bool :=
  Nat.mod n 5 != 0 && Nat.mod n 7 != 0 && Nat.mod n 11 != 0 &&
  Nat.mod n 13 != 0 && Nat.mod n 17 != 0 && Nat.mod n 19 != 0 &&
  Nat.gcd n Pmid == 1 && Nat.gcd n Phi == 1

set_option maxHeartbeats 2000000 in
private theorem primorial314_eq :
    2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * Pmid * Phi =
      ∏ p ∈ (range 314).filter Nat.Prime, p := by
  decide +kernel

private theorem not_dvd_of_mod_ne_zero {n p : ℕ} (h : Nat.mod n p ≠ 0) : ¬ p ∣ n := by
  intro hdvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

private theorem prime_contra_mod {n q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqn : q ∣ n) (hqp : q ∣ p) (hmod : Nat.mod n p ≠ 0) : False := by
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst heq
  exact not_dvd_of_mod_ne_zero hmod hqn

private theorem fastPrime6_spec {n : ℕ} (hlo : 313 < n) (hhi : n ≤ 100488)
    (h2 : Nat.mod n 2 ≠ 0) (h3 : Nat.mod n 3 ≠ 0) :
    fastPrime6 n = true ↔ Nat.Prime n := by
  constructor
  · intro hfp
    simp only [fastPrime6, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hfp
    obtain ⟨⟨⟨⟨⟨⟨⟨h5, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, hmid⟩, hphi⟩ := hfp
    by_contra hNot
    have hqPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqSq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hNot
    have hqDvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hqLt : n.minFac < 314 := by
      by_contra hGe
      have hGe' : 314 ≤ n.minFac := Nat.le_of_not_lt hGe
      have h314 : n.minFac ≠ 314 := fun he => (by norm_num : ¬ Nat.Prime 314) (he ▸ hqPrime)
      have h315 : n.minFac ≠ 315 := fun he => (by norm_num : ¬ Nat.Prime 315) (he ▸ hqPrime)
      have h316 : n.minFac ≠ 316 := fun he => (by norm_num : ¬ Nat.Prime 316) (he ▸ hqPrime)
      have h317 : 317 ≤ n.minFac := by omega
      have hsq := Nat.pow_le_pow_left h317 2
      norm_num at hsq
      omega
    have hFac : n.minFac ∣ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * Pmid * Phi := by
      rw [primorial314_eq]
      exact dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨mem_range.mpr hqLt, hqPrime⟩)
    rcases hqPrime.dvd_mul.mp hFac with h1 | hPhiDvd
    · rcases hqPrime.dvd_mul.mp h1 with h2' | hMidDvd
      · rcases hqPrime.dvd_mul.mp h2' with h3' | h19Dvd
        · rcases hqPrime.dvd_mul.mp h3' with h4' | h17Dvd
          · rcases hqPrime.dvd_mul.mp h4' with h5' | h13Dvd
            · rcases hqPrime.dvd_mul.mp h5' with h6' | h11Dvd
              · rcases hqPrime.dvd_mul.mp h6' with h7' | h7Dvd
                · rcases hqPrime.dvd_mul.mp h7' with h8' | h5Dvd
                  · rcases hqPrime.dvd_mul.mp h8' with h2Dvd | h3Dvd
                    · exact prime_contra_mod hqPrime (by decide) hqDvd h2Dvd h2
                    · exact prime_contra_mod hqPrime (by decide) hqDvd h3Dvd h3
                  · exact prime_contra_mod hqPrime (by decide) hqDvd h5Dvd h5
                · exact prime_contra_mod hqPrime (by decide) hqDvd h7Dvd h7
              · exact prime_contra_mod hqPrime (by decide) hqDvd h11Dvd h11
            · exact prime_contra_mod hqPrime (by decide) hqDvd h13Dvd h13
          · exact prime_contra_mod hqPrime (by decide) hqDvd h17Dvd h17
        · exact prime_contra_mod hqPrime (by decide) hqDvd h19Dvd h19
      · have hg := Nat.dvd_gcd hqDvd hMidDvd
        rw [hmid] at hg
        exact hqPrime.not_dvd_one hg
    · have hg := Nat.dvd_gcd hqDvd hPhiDvd
      rw [hphi] at hg
      exact hqPrime.not_dvd_one hg
  · intro hp
    have hCopAll : n.Coprime (∏ p ∈ (range 314).filter Nat.Prime, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hMem
      obtain ⟨hR, hP⟩ := mem_filter.mp hMem
      have hpLt : p < 314 := mem_range.mp hR
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hP.pos (by omega))
    rw [← primorial314_eq] at hCopAll
    have hCopPhi : n.Coprime Phi := (Nat.coprime_mul_iff_right.mp hCopAll).2
    have hCopMid : n.Coprime Pmid :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hCopAll).1).2
    have hSmall (p : ℕ) (hpPrime : p.Prime) (hpLt : p < 314) : Nat.mod n p ≠ 0 := by
      intro h0
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hpPrime hp).mp hdvd
      omega
    simp only [fastPrime6, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hSmall 5 (by decide) (by decide)
    · exact hSmall 7 (by decide) (by decide)
    · exact hSmall 11 (by decide) (by decide)
    · exact hSmall 13 (by decide) (by decide)
    · exact hSmall 17 (by decide) (by decide)
    · exact hSmall 19 (by decide) (by decide)
    · exact Nat.coprime_iff_gcd_eq_one.mp hCopMid
    · exact Nat.coprime_iff_gcd_eq_one.mp hCopPhi

noncomputable def S (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private theorem S_succ (i : ℕ) :
    S (i + 1) = S i + if Nat.Prime i then (1 : ℝ) / (i : ℝ) else 0 := by
  simp [S, sum_filter, sum_range_succ]

private theorem S_mono : Monotone S := by
  apply monotone_nat_of_le_succ
  intro i
  rw [S_succ]
  apply le_add_of_nonneg_right
  split <;> positivity

private theorem not_prime_mul_two {k : ℕ} (hk : 2 ≤ k) : ¬ Nat.Prime (2 * k) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 k) with h | h <;> omega

private theorem not_prime_mul_three {k : ℕ} (hk : 2 ≤ k) : ¬ Nat.Prime (3 * k) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 3 (dvd_mul_right 3 k) with h | h <;> omega

private theorem S_step6 {m : ℕ} (hm : 1 ≤ m) :
    S (6 * (m + 1)) = S (6 * m) +
      (if Nat.Prime (6 * m + 1) then (1 : ℝ) / ((6 * m + 1 : ℕ) : ℝ) else 0) +
      (if Nat.Prime (6 * m + 5) then (1 : ℝ) / ((6 * m + 5 : ℕ) : ℝ) else 0) := by
  have h0 : ¬ Nat.Prime (6 * m) := by
    have : 6 * m = 2 * (3 * m) := by omega
    rw [this]
    exact not_prime_mul_two (by omega)
  have h2 : ¬ Nat.Prime (6 * m + 2) := by
    have : 6 * m + 2 = 2 * (3 * m + 1) := by omega
    rw [this]
    exact not_prime_mul_two (by omega)
  have h3 : ¬ Nat.Prime (6 * m + 3) := by
    have : 6 * m + 3 = 3 * (2 * m + 1) := by omega
    rw [this]
    exact not_prime_mul_three (by omega)
  have h4 : ¬ Nat.Prime (6 * m + 4) := by
    have : 6 * m + 4 = 2 * (3 * m + 2) := by omega
    rw [this]
    exact not_prime_mul_two (by omega)
  have h6 : 6 * (m + 1) = 6 * m + 6 := by omega
  rw [h6, S_succ, S_succ, S_succ, S_succ, S_succ, S_succ]
  simp only [h0, h2, h3, h4, ite_false, add_zero]

def wheel6 (m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi =>
    let n1 := 6 * m + 1
    let (lo1, hi1) := if fastPrime6 n1 then let q := D / n1; (lo + q, hi + q + 1) else (lo, hi)
    let n5 := 6 * m + 5
    let (lo2, hi2) := if fastPrime6 n5 then let q := D / n5; (lo1 + q, hi1 + q + 1) else (lo1, hi1)
    wheel6 (m + 1) k lo2 hi2

private theorem mod_6m1_2 (m : ℕ) : Nat.mod (6 * m + 1) 2 ≠ 0 := by
  change HMod.hMod (6 * m + 1) 2 ≠ 0
  omega

private theorem mod_6m1_3 (m : ℕ) : Nat.mod (6 * m + 1) 3 ≠ 0 := by
  change HMod.hMod (6 * m + 1) 3 ≠ 0
  omega

private theorem mod_6m5_2 (m : ℕ) : Nat.mod (6 * m + 5) 2 ≠ 0 := by
  change HMod.hMod (6 * m + 5) 2 ≠ 0
  omega

private theorem mod_6m5_3 (m : ℕ) : Nat.mod (6 * m + 5) 3 ≠ 0 := by
  change HMod.hMod (6 * m + 5) 3 ≠ 0
  omega

private theorem term_charge_bounds {n : ℕ} (hlo : 313 < n) (hhi : n ≤ 100488)
    (h2 : Nat.mod n 2 ≠ 0) (h3 : Nat.mod n 3 ≠ 0) :
    ((if fastPrime6 n then D / n else 0 : ℕ) : ℝ) / (D : ℝ) ≤
      (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) ∧
    (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) ≤
      ((if fastPrime6 n then D / n + 1 else 0 : ℕ) : ℝ) / (D : ℝ) := by
  have hspec := fastPrime6_spec hlo hhi h2 h3
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hnPos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  by_cases hp : Nat.Prime n
  · have hfp : fastPrime6 n = true := hspec.mpr hp
    simp only [hp, hfp, ite_true]
    constructor
    · apply (div_le_div_iff₀ hDpos hnR).mpr
      simpa only [one_mul] using (show ((D / n : ℕ) : ℝ) * (n : ℝ) ≤ (D : ℝ) by
        exact_mod_cast Nat.div_mul_le_self D n)
    · apply (div_le_div_iff₀ hnR hDpos).mpr
      have h := (Nat.lt_mul_div_succ D hnPos).le
      have hcast : (D : ℝ) ≤ ((n * (D / n + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast ⊢
      linarith
  · have hfp : fastPrime6 n = false := Bool.eq_false_iff.mpr fun h => hp (hspec.mp h)
    simp [hp, hfp]

private theorem wheel6_bounds {m step lo hi lo' hi' : ℕ}
    (hm : 3671 ≤ m) (hcap : m + step ≤ 16667)
    (hlo : (lo : ℝ) / (D : ℝ) ≤ S (6 * m)) (hhi : S (6 * m) ≤ (hi : ℝ) / (D : ℝ))
    (hrun : wheel6 m step lo hi = (lo', hi')) :
    (lo' : ℝ) / (D : ℝ) ≤ S (6 * (m + step)) ∧ S (6 * (m + step)) ≤ (hi' : ℝ) / (D : ℝ) := by
  induction step generalizing m lo hi with
  | zero =>
    simp only [wheel6, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    simpa only [Nat.add_zero] using ⟨hlo, hhi⟩
  | succ k ih =>
    have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    have h1 := term_charge_bounds (n := 6 * m + 1) (by omega) (by omega) (mod_6m1_2 m) (mod_6m1_3 m)
    have h5 := term_charge_bounds (n := 6 * m + 5) (by omega) (by omega) (mod_6m5_2 m) (mod_6m5_3 m)
    have hstep := S_step6 (m := m) (by omega)
    dsimp only [wheel6] at hrun
    let n1 := 6 * m + 1
    let p1 := if fastPrime6 n1 then (lo + D / n1, hi + D / n1 + 1) else (lo, hi)
    let n5 := 6 * m + 5
    let p2 := if fastPrime6 n5 then (p1.1 + D / n5, p1.2 + D / n5 + 1) else (p1.1, p1.2)
    have hp1Lo : (p1.1 : ℝ) = (lo : ℝ) + ((if fastPrime6 n1 then D / n1 else 0 : ℕ) : ℝ) := by
      dsimp only [p1]
      split <;> simp
    have hp1Hi : (p1.2 : ℝ) = (hi : ℝ) + ((if fastPrime6 n1 then D / n1 + 1 else 0 : ℕ) : ℝ) := by
      dsimp only [p1]
      split <;> simp [Nat.add_assoc]
    have hp2Lo : (p2.1 : ℝ) = (p1.1 : ℝ) + ((if fastPrime6 n5 then D / n5 else 0 : ℕ) : ℝ) := by
      dsimp only [p2]
      split <;> simp
    have hp2Hi : (p2.2 : ℝ) = (p1.2 : ℝ) + ((if fastPrime6 n5 then D / n5 + 1 else 0 : ℕ) : ℝ) := by
      dsimp only [p2]
      split <;> simp [Nat.add_assoc]
    have hloNext : (p2.1 : ℝ) / (D : ℝ) ≤ S (6 * (m + 1)) := by
      rw [hstep, hp2Lo, hp1Lo, add_div, add_div]
      linarith only [hlo, h1.1, h5.1]
    have hhiNext : S (6 * (m + 1)) ≤ (p2.2 : ℝ) / (D : ℝ) := by
      rw [hstep, hp2Hi, hp1Hi, add_div, add_div]
      linarith only [hhi, h1.2, h5.2]
    have hres := ih (by omega) (by omega) hloNext hhiNext hrun
    simpa only [show m + 1 + k = m + (k + 1) by omega] using hres

def checkBlock (m step lo hi : ℕ) : ℕ × ℕ × Bool :=
  let (lo', hi') := wheel6 m step lo hi
  let a := 6 * m
  let b := 6 * (m + step)
  let ok :=
    decide (D ≤ logLo a 1) &&
    decide (logLogUp b + 261498000 ≤ lo) &&
    decide (hi' ≤ logLogLo a + 261497000 + bonusLo b)
  (lo', hi', ok)

def checkBatch : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × Bool
  | [], m, lo, hi => (m, lo, hi, true)
  | s :: rest, m, lo, hi =>
    let res := checkBlock m s lo hi
    if res.2.2 then checkBatch rest (m + s) res.1 res.2.1 else (m, lo, hi, false)

def Covered (m0 m1 lo1 hi1 : ℕ) : Prop :=
  (lo1 : ℝ) / (D : ℝ) ≤ S (6 * m1) ∧
  S (6 * m1) ≤ (hi1 : ℝ) / (D : ℝ) ∧
  ∀ x : ℝ, (6 * m0 : ℝ) < x → x ≤ (6 * m1 : ℝ) →
    Real.log (Real.log x) + (0.261498 : ℝ) ≤ S ⌈x⌉₊ ∧
    S ⌈x⌉₊ ≤ Real.log (Real.log x) + (0.261497 : ℝ) + (2 : ℝ) / (√x * Real.log x)

private theorem checkBlock_extend {m0 m step lo hi lo' hi' : ℕ}
    (hm : 3671 ≤ m) (hcap : m + step ≤ 16667)
    (h : Covered m0 m lo hi)
    (hblk : checkBlock m step lo hi = (lo', hi', true)) :
    Covered m0 (m + step) lo' hi' := by
  dsimp only [checkBlock] at hblk
  have hwEq : wheel6 m step lo hi = (lo', hi') := by
    have h1 := congrArg Prod.fst hblk
    have h2 := congrArg (fun p => p.2.1) hblk
    exact Prod.ext h1 h2
  have hok :
      (decide (D ≤ logLo (6 * m) 1) &&
       decide (logLogUp (6 * (m + step)) + 261498000 ≤ lo) &&
       decide (hi' ≤ logLogLo (6 * m) + 261497000 + bonusLo (6 * (m + step)))) = true := by
    have h3 := congrArg (fun p => p.2.2) hblk
    simpa only [hwEq] using h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hDle, hLoCheck⟩, hHiCheck⟩ := hok
  obtain ⟨hlo', hhi'⟩ := wheel6_bounds hm hcap h.1 h.2.1 hwEq
  refine ⟨hlo', hhi', ?_⟩
  intro x hx0 hx1
  by_cases hle : x ≤ (6 * m : ℝ)
  · exact h.2.2 x hx0 hle
  · have hgt : (6 * m : ℝ) < x := lt_of_not_ge hle
    have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    have haR : (22026 : ℝ) ≤ (6 * m : ℝ) := by exact_mod_cast (show 22026 ≤ 6 * m by omega)
    have hxPos : (0 : ℝ) < x := by linarith
    have hxGt1 : (1 : ℝ) < x := by linarith
    have hlogXpos : 0 < Real.log x := Real.log_pos hxGt1
    have hceilLo : 6 * m ≤ ⌈x⌉₊ := by
      exact le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hgt))
    have hceilHi : ⌈x⌉₊ ≤ 6 * (m + step) := by
      exact Nat.ceil_le.mpr (by exact_mod_cast hx1)
    have hSlo : S (6 * m) ≤ S ⌈x⌉₊ := S_mono hceilLo
    have hShi : S ⌈x⌉₊ ≤ S (6 * (m + step)) := S_mono hceilHi
    have haNat : 1 ≤ 6 * m := by omega
    have hbNat : 3 ≤ 6 * (m + step) := by omega
    have hx1' : x ≤ ((6 * (m + step) : ℕ) : ℝ) := by
      push_cast at hx1 ⊢
      linarith
    constructor
    · have hlogLe : Real.log x ≤ Real.log ((6 * (m + step) : ℕ) : ℝ) :=
        Real.log_le_log hxPos hx1'
      have hllLe : Real.log (Real.log x) ≤ Real.log (Real.log ((6 * (m + step) : ℕ) : ℝ)) :=
        Real.log_le_log hlogXpos hlogLe
      have hllUp := log_log_le_logLogUp (6 * (m + step)) hbNat
      have hnum : ((logLogUp (6 * (m + step)) + 261498000 : ℕ) : ℝ) ≤ (lo : ℝ) := by
        exact_mod_cast hLoCheck
      have hdiv : ((logLogUp (6 * (m + step)) + 261498000 : ℕ) : ℝ) / (D : ℝ) ≤ (lo : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right hnum hDpos.le
      have hsplit : (logLogUp (6 * (m + step)) : ℝ) / (D : ℝ) + (0.261498 : ℝ) =
          ((logLogUp (6 * (m + step)) + 261498000 : ℕ) : ℝ) / (D : ℝ) := by
        push_cast
        norm_num [D]
        ring
      linarith only [hllLe, hllUp, hsplit, hdiv, h.1, hSlo]
    · have hllLo := log_log_ge_logLogLo (6 * m) haNat hDle
      have haPos : (0 : ℝ) < ((6 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 6 * m by omega)
      have haGt1 : (1 : ℝ) < ((6 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 < 6 * m by omega)
      have hlogApos : 0 < Real.log ((6 * m : ℕ) : ℝ) := Real.log_pos haGt1
      have hlogAle : Real.log ((6 * m : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log haPos (by push_cast; linarith)
      have hllAle : Real.log (Real.log ((6 * m : ℕ) : ℝ)) ≤ Real.log (Real.log x) :=
        Real.log_le_log hlogApos hlogAle
      have hbon := bonusLo_le (6 * (m + step)) (by omega)
      have hsqrtLe : √x ≤ √((6 * (m + step) : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt hx1'
      have hlogXle : Real.log x ≤ Real.log ((6 * (m + step) : ℕ) : ℝ) :=
        Real.log_le_log hxPos hx1'
      have hprodLe : √x * Real.log x ≤
          √((6 * (m + step) : ℕ) : ℝ) * Real.log ((6 * (m + step) : ℕ) : ℝ) :=
        mul_le_mul hsqrtLe hlogXle hlogXpos.le (Real.sqrt_nonneg _)
      have hbonMono :
          (2 : ℝ) / (√((6 * (m + step) : ℕ) : ℝ) * Real.log ((6 * (m + step) : ℕ) : ℝ)) ≤
            (2 : ℝ) / (√x * Real.log x) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (Real.sqrt_pos.mpr hxPos) hlogXpos) hprodLe
      have hnum : (hi' : ℝ) ≤ ((logLogLo (6 * m) + 261497000 + bonusLo (6 * (m + step)) : ℕ) : ℝ) := by
        exact_mod_cast hHiCheck
      have hdiv : (hi' : ℝ) / (D : ℝ) ≤
          ((logLogLo (6 * m) + 261497000 + bonusLo (6 * (m + step)) : ℕ) : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right hnum hDpos.le
      have hsplit :
          ((logLogLo (6 * m) + 261497000 + bonusLo (6 * (m + step)) : ℕ) : ℝ) / (D : ℝ) =
            (logLogLo (6 * m) : ℝ) / (D : ℝ) + (0.261497 : ℝ) + (bonusLo (6 * (m + step)) : ℝ) / (D : ℝ) := by
        push_cast
        norm_num [D]
        ring
      linarith only [hShi, hhi', hdiv, hsplit, hllLo, hllAle, hbon, hbonMono]

private theorem checkBatch_extend {m0 m lo hi m' lo' hi' : ℕ} {steps : List ℕ}
    (hm : 3671 ≤ m) (hcap : m + steps.sum ≤ 16667)
    (h : Covered m0 m lo hi)
    (hrun : checkBatch steps m lo hi = (m', lo', hi', true)) :
    Covered m0 m' lo' hi' := by
  induction steps generalizing m lo hi with
  | nil =>
    simp only [checkBatch, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, _⟩
    exact h
  | cons s rest ih =>
    dsimp only [checkBatch] at hrun
    rcases hblk : checkBlock m s lo hi with ⟨lo1, hi1, ok1⟩
    rw [hblk] at hrun
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hrun
      exact absurd hrun.2.2.2 (by decide)
    | true =>
      simp only [ite_true] at hrun
      have hcap' : m + (s + rest.sum) ≤ 16667 := by simpa [List.sum_cons] using hcap
      have hnext := checkBlock_extend hm (by omega) h hblk
      exact ih (by omega) (by omega) hnext hrun

private theorem charge22027_eq :
    SmallRangeInputs.GoldbachGridPrimes.charge 22027 = 45398 := by
  decide +kernel

private theorem start_covered : Covered 3671 3671 2564649400 2564671427 := by
  have h22028 : ∑ p ∈ range 22028, SmallRangeInputs.GoldbachGridPrimes.charge p = 2564694798 :=
    SmallRangeInputs.GoldbachGridCertificates.allVerified.2
  have hsum22027 : ∑ p ∈ range 22027, SmallRangeInputs.GoldbachGridPrimes.charge p = 2564649400 := by
    rw [sum_range_succ, charge22027_eq] at h22028
    exact (Nat.eq_sub_of_add_eq h22028).trans (by norm_num)
  have hnotp : ¬ Nat.Prime 22026 := by
    rw [show (22026 : ℕ) = 2 * 11013 by norm_num]
    exact not_prime_mul_two (by norm_num)
  have hS22026 : S (6 * 3671) = S 22027 := by
    have h27 : S 22027 = S 22026 := by
      rw [show (22027 : ℕ) = 22026 + 1 by norm_num, S_succ, ite_eq_right hnotp, add_zero]
    rw [show 6 * 3671 = 22026 by norm_num, h27]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS22026]
    have hlo := SmallRangeInputs.GoldbachGridPrimes.charge_lower_sum (n := 22027) (by norm_num)
    rw [hsum22027, show (10 ^ 9 : ℝ) = (D : ℝ) by norm_num [D]] at hlo
    exact hlo
  · rw [hS22026]
    have hterm (p : ℕ) (hp : p ∈ range 22027) :
        (if Nat.Prime p then (1 : ℝ) / (p : ℝ) else 0) ≤
          ((SmallRangeInputs.GoldbachGridPrimes.charge p : ℝ) + 1) / (D : ℝ) := by
      have hpLe : p ≤ 22144 := (Nat.le_of_lt (mem_range.mp hp)).trans (by norm_num)
      by_cases hPrime : Nat.Prime p
      · have hfp : SmallRangeInputs.GoldbachGridPrimes.fastPrime p = true :=
          (SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec hpLe).mpr hPrime
        rw [SmallRangeInputs.GoldbachGridPrimes.charge, ite_eq_left hfp, ite_eq_left hPrime]
        have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hPrime.pos
        have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
        apply (div_le_div_iff₀ hpPos hDpos).mpr
        have h := (Nat.lt_mul_div_succ (10 ^ 9 : ℕ) hPrime.pos).le
        have hcast : ((10 ^ 9 : ℕ) : ℝ) ≤ ((p * (10 ^ 9 / p + 1) : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at hcast
        norm_num [D] at hcast ⊢
        linarith
      · rw [ite_eq_right hPrime]
        positivity
    have hsum : S 22027 ≤
        ∑ p ∈ range 22027, ((SmallRangeInputs.GoldbachGridPrimes.charge p : ℝ) + 1) / (D : ℝ) := by
      rw [S, sum_filter]
      exact sum_le_sum hterm
    have hrhs :
        ∑ p ∈ range 22027, ((SmallRangeInputs.GoldbachGridPrimes.charge p : ℝ) + 1) / (D : ℝ) =
          (2564671427 : ℝ) / (D : ℝ) := by
      rw [← sum_div, sum_add_distrib, ← Nat.cast_sum, hsum22027, sum_const, card_range, nsmul_eq_mul, mul_one]
      norm_num [D]
    exact hsum.trans_eq hrhs
  · intro x hx0 hx1
    linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch1 : Covered 3671 4111 2575987556 2576009847 :=
  checkBatch_extend (by decide) (by decide) start_covered
    (show checkBatch [20, 21, 22, 24, 24, 19, 25, 17, 19, 20, 23, 25, 23, 18, 15, 17, 13, 9, 8, 8, 15, 14, 17, 24] 3671 2564649400 2564671427 = (4111, 2575987556, 2576009847, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch2 : Covered 3671 4539 2585628949 2585651490 :=
  checkBatch_extend (by decide) (by decide) batch1
    (show checkBatch [25, 25, 22, 23, 22, 25, 21, 25, 24, 24, 22, 26, 25, 27, 21, 23, 21, 27] 4111 2575987556 2576009847 = (4539, 2585628949, 2585651490, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch3 : Covered 3671 4989 2594769862 2594792664 :=
  checkBatch_extend (by decide) (by decide) batch2
    (show checkBatch [25, 22, 21, 17, 19, 27, 26, 24, 24, 21, 22, 24, 25, 26, 25, 21, 25, 30, 26] 4539 2585628949 2585651490 = (4989, 2594769862, 2594792664, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch4 : Covered 3671 5428 2602863550 2602886605 :=
  checkBatch_extend (by decide) (by decide) batch3
    (show checkBatch [24, 17, 21, 21, 20, 18, 15, 16, 17, 19, 16, 19, 27, 23, 21, 19, 19, 14, 12, 14, 14, 14, 17, 22] 4989 2594769862 2594792664 = (5428, 2602863550, 2602886605, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch5 : Covered 3671 5871 2610513314 2610536628 :=
  checkBatch_extend (by decide) (by decide) batch4
    (show checkBatch [23, 23, 28, 26, 28, 26, 22, 23, 21, 24, 30, 24, 24, 24, 19, 23, 28, 27] 5428 2602863550 2602886605 = (5871, 2610513314, 2610536628, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch6 : Covered 3671 6301 2617223451 2617247010 :=
  checkBatch_extend (by decide) (by decide) batch5
    (show checkBatch [27, 24, 35, 24, 27, 30, 26, 28, 27, 28, 23, 28, 28, 26, 21, 28] 5871 2610513314 2610536628 = (6301, 2617223451, 2617247010, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch7 : Covered 3671 6741 2623411625 2623435426 :=
  checkBatch_extend (by decide) (by decide) batch6
    (show checkBatch [30, 31, 27, 35, 21, 23, 28, 29, 28, 32, 32, 27, 33, 30, 34] 6301 2617223451 2617247010 = (6741, 2623411625, 2623435426, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch8 : Covered 3671 7191 2629776202 2629800269 :=
  checkBatch_extend (by decide) (by decide) batch7
    (show checkBatch [23, 25, 18, 21, 23, 20, 26, 25, 25, 32, 27, 30, 27, 18, 25, 17, 16, 17, 16, 19] 6741 2623411625 2623435426 = (7191, 2629776202, 2629800269, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch9 : Covered 3671 7629 2635083852 2635108155 :=
  checkBatch_extend (by decide) (by decide) batch8
    (show checkBatch [22, 28, 27, 29, 34, 28, 23, 34, 31, 28, 27, 30, 30, 35, 32] 7191 2629776202 2629800269 = (7629, 2635083852, 2635108155, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch10 : Covered 3671 8063 2640055468 2640080005 :=
  checkBatch_extend (by decide) (by decide) batch9
    (show checkBatch [33, 30, 27, 29, 25, 25, 29, 27, 22, 19, 22, 22, 25, 27, 27, 23, 22] 7629 2635083852 2635108155 = (8063, 2640055468, 2640080005, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch11 : Covered 3671 8494 2644932261 2644957040 :=
  checkBatch_extend (by decide) (by decide) batch10
    (show checkBatch [20, 25, 24, 25, 23, 26, 30, 29, 29, 31, 32, 36, 35, 35, 31] 8063 2640055468 2640080005 = (8494, 2644932261, 2644957040, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch12 : Covered 3671 8931 2649527183 2649552202 :=
  checkBatch_extend (by decide) (by decide) batch11
    (show checkBatch [27, 21, 26, 23, 33, 35, 37, 33, 35, 35, 31, 32, 35, 34] 8494 2644932261 2644957040 = (8931, 2649527183, 2649552202, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch13 : Covered 3671 9359 2653884215 2653909473 :=
  checkBatch_extend (by decide) (by decide) batch12
    (show checkBatch [26, 33, 36, 31, 26, 31, 38, 31, 31, 29, 28, 24, 27, 37] 8931 2649527183 2649552202 = (9359, 2653884215, 2653909473, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch14 : Covered 3671 9787 2658116766 2658142267 :=
  checkBatch_extend (by decide) (by decide) batch13
    (show checkBatch [34, 28, 36, 31, 29, 26, 23, 31, 27, 25, 27, 23, 23, 19, 22, 24] 9359 2653884215 2653909473 = (9787, 2658116766, 2658142267, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch15 : Covered 3671 10205 2661821164 2661846887 :=
  checkBatch_extend (by decide) (by decide) batch14
    (show checkBatch [31, 25, 23, 24, 17, 19, 17, 14, 15, 23, 21, 21, 21, 28, 27, 30, 28, 34] 9787 2658116766 2658142267 = (10205, 2661821164, 2661846887, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch16 : Covered 3671 10630 2665547610 2665573566 :=
  checkBatch_extend (by decide) (by decide) batch15
    (show checkBatch [39, 31, 35, 32, 30, 40, 38, 41, 39, 35, 35, 30] 10205 2661821164 2661846887 = (10630, 2665547610, 2665573566, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch17 : Covered 3671 11063 2669004088 2669030269 :=
  checkBatch_extend (by decide) (by decide) batch16
    (show checkBatch [32, 36, 43, 37, 37, 30, 29, 34, 35, 40, 39, 41] 10630 2665547610 2665573566 = (11063, 2669004088, 2669030269, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch18 : Covered 3671 11489 2672419229 2672445641 :=
  checkBatch_extend (by decide) (by decide) batch17
    (show checkBatch [34, 33, 32, 33, 36, 33, 37, 36, 39, 43, 37, 33] 11063 2669004088 2669030269 = (11489, 2672419229, 2672445641, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch19 : Covered 3671 11909 2675649991 2675676630 :=
  checkBatch_extend (by decide) (by decide) batch18
    (show checkBatch [38, 31, 30, 34, 18, 21, 18, 19, 24, 28, 26, 26, 21, 26, 30, 30] 11489 2672419229 2672445641 = (11909, 2675649991, 2675676630, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch20 : Covered 3671 12338 2678757591 2678784456 :=
  checkBatch_extend (by decide) (by decide) batch19
    (show checkBatch [41, 35, 40, 38, 44, 36, 35, 49, 36, 35, 40] 11909 2675649991 2675676630 = (12338, 2678757591, 2678784456, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch21 : Covered 3671 12777 2681877753 2681904853 :=
  checkBatch_extend (by decide) (by decide) batch20
    (show checkBatch [35, 39, 40, 36, 45, 37, 43, 42, 39, 45, 38] 12338 2678757591 2678784456 = (12777, 2681877753, 2681904853, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch22 : Covered 3671 13201 2684752856 2684780180 :=
  checkBatch_extend (by decide) (by decide) batch21
    (show checkBatch [37, 38, 34, 34, 37, 42, 44, 44, 40, 36, 38] 12777 2681877753 2681904853 = (13201, 2684752856, 2684780180, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch23 : Covered 3671 13628 2687660012 2687687570 :=
  checkBatch_extend (by decide) (by decide) batch22
    (show checkBatch [35, 38, 38, 39, 34, 42, 36, 41, 42, 45, 37] 13201 2684752856 2684780180 = (13628, 2687660012, 2687687570, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch24 : Covered 3671 14052 2690310385 2690338163 :=
  checkBatch_extend (by decide) (by decide) batch23
    (show checkBatch [39, 35, 40, 30, 30, 41, 38, 41, 40, 47, 43] 13628 2687660012 2687687570 = (14052, 2690310385, 2690338163, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch25 : Covered 3671 14485 2692927780 2692955782 :=
  checkBatch_extend (by decide) (by decide) batch24
    (show checkBatch [39, 44, 47, 44, 42, 44, 45, 36, 45, 47] 14052 2690310385 2690338163 = (14485, 2692927780, 2692955782, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch26 : Covered 3671 14922 2695523661 2695551892 :=
  checkBatch_extend (by decide) (by decide) batch25
    (show checkBatch [36, 38, 38, 40, 49, 44, 32, 23, 21, 27, 26, 35, 28] 14485 2692927780 2692955782 = (14922, 2695523661, 2695551892, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch27 : Covered 3671 15369 2698099938 2698128403 :=
  checkBatch_extend (by decide) (by decide) batch26
    (show checkBatch [35, 34, 38, 46, 47, 46, 40, 42, 46, 36, 37] 14922 2695523661 2695551892 = (15369, 2698099938, 2698128403, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch28 : Covered 3671 15814 2700709411 2700738120 :=
  checkBatch_extend (by decide) (by decide) batch27
    (show checkBatch [34, 46, 41, 39, 38, 34, 47, 43, 45, 39, 39] 15369 2698099938 2698128403 = (15814, 2700709411, 2700738120, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch29 : Covered 3671 16243 2703039546 2703068479 :=
  checkBatch_extend (by decide) (by decide) batch28
    (show checkBatch [37, 34, 32, 35, 29, 27, 30, 35, 37, 31, 29, 36, 37] 15814 2700709411 2700738120 = (16243, 2703039546, 2703068479, true) by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem batch30 : Covered 3671 16667 2705267403 2705296556 :=
  checkBatch_extend (by decide) (by decide) batch29
    (show checkBatch [42, 42, 51, 45, 50, 44, 44, 42, 40, 24] 16243 2703039546 2703068479 = (16667, 2705267403, 2705296556, true) by decide +kernel)

theorem allCovered : Covered 3671 16667 2705267403 2705296556 := batch30

end Taskf2e0f9580cc713320cfa2bdbAux

theorem Conjectures.Cuts.Taskf2e0f9580cc713320cfa2bdb : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (5 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only
  intro x2 hxLo hxHi
  obtain ⟨hM0Lo, hM0Hi⟩ := Conjectures.Goldbach.MertensSmallRangeCert.1
  have hexp10 : (6 * 3671 : ℝ) < Real.exp (10 : ℝ) := by
    have h10 : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
      simp [← Real.exp_nat_mul]
    have hpow : (2.7182818283 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
    rw [h10]
    exact lt_of_lt_of_le (by norm_num) hpow
  have hxGt : (6 * 3671 : ℝ) < x2 := hexp10.trans hxLo
  have hxLe : x2 ≤ (6 * 16667 : ℝ) := by
    norm_num at hxHi ⊢
    linarith
  obtain ⟨hLo, hHi⟩ := Taskf2e0f9580cc713320cfa2bdbAux.allCovered.2.2 x2 hxGt hxLe
  have hlogPos : 0 < Real.log x2 := Real.log_pos (by linarith)
  have hpen : (0 : ℝ) ≤ (2964e-9 : ℝ) / Real.log x2 := div_nonneg (by norm_num) hlogPos.le
  constructor
  · change _ ≤ Taskf2e0f9580cc713320cfa2bdbAux.S ⌈x2⌉₊
    linarith only [hLo, hM0Hi, hpen]
  · change Taskf2e0f9580cc713320cfa2bdbAux.S ⌈x2⌉₊ ≤ _
    linarith only [hHi, hM0Lo]
