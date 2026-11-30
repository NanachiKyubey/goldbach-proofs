import Mathlib
import Conjectures.Cuts.Refute29952a4156349f5cd5eb5835

/-!
Refutation of L-goldbach-cut-79260f4d6b970dc7ac610ece.

The statement claims an eventual upper bound of 1 / 20 for the share of three-distinct-prime
complements inside the fifth-root rough window on even integers. Because the auxiliary product
cap from the parent cut was omitted, the true asymptotic share is approximately 0.1447, strictly
exceeding 1 / 20 = 0.05. Averaging over even targets in [30 * t ^ 600, 31 * t ^ 600] and fibering
by the complement m = n - p yields a contradiction for large t from Chebyshev bounds and Mertens
band sums.
-/

namespace Conjectures.Cuts.Refute539ddbf98d6a0d5e7607c192_aux

open Finset Filter Topology FareySharpPairing ErdosStraus.PrimeEstimates.Mertens

lemma minFac_mul_of_le {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hle : p ≤ m.minFac) :
    (p * m).minFac = p := by
  have hne : p * m ≠ 1 := by
    have := hp.two_le
    nlinarith
  have hpr : (p * m).minFac.Prime := Nat.minFac_prime hne
  have hdvd : (p * m).minFac ∣ p * m := Nat.minFac_dvd (p * m)
  have hub : (p * m).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  rcases hpr.dvd_mul.mp hdvd with h1 | h2
  · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp h1
  · have hge : m.minFac ≤ (p * m).minFac := Nat.minFac_le_of_dvd hpr.two_le h2
    omega

lemma minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p :=
  minFac_mul_of_le hp hq.one_lt (by rw [hq.minFac_eq]; exact hle)

lemma minFac_triple {q1 q2 q3 : ℕ} (h1 : q1.Prime) (h2 : q2.Prime) (h3 : q3.Prime)
    (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) :
    (q1 * q2 * q3).minFac = q1 ∧
    ((q1 * q2 * q3) / q1).minFac = q2 ∧
    (q1 * q2 * q3) / q1 / q2 = q3 := by
  have h23_gt1 : 1 < q2 * q3 := by
    have := h2.two_le
    have := h3.two_le
    nlinarith
  have hm23 : (q2 * q3).minFac = q2 := minFac_pair h2 h3 h23
  have hm123 : (q1 * (q2 * q3)).minFac = q1 :=
    minFac_mul_of_le h1 h23_gt1 (by rw [hm23]; exact h12)
  have hdiv1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    rw [mul_assoc]
    exact Nat.mul_div_cancel_left _ h1.pos
  have hdiv2 : (q2 * q3) / q2 = q3 := Nat.mul_div_cancel_left _ h2.pos
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_assoc] using hm123
  · rw [hdiv1, hm23]
  · rw [hdiv1, hdiv2]

lemma peel_step {x : ℕ} (hx : 1 < x) :
    x.minFac.Prime ∧
    x.minFac * (x / x.minFac) = x ∧
    1 ≤ x / x.minFac ∧
    (x / x.minFac = 1 → x.Prime) ∧
    (1 < x / x.minFac → x.minFac ≤ (x / x.minFac).minFac) := by
  have hpr : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : x.minFac * (x / x.minFac) = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hpos : 1 ≤ x / x.minFac := by
    by_contra! h0
    have hz : x / x.minFac = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hmul
    omega
  refine ⟨hpr, hmul, hpos, ?_, ?_⟩
  · intro heq
    have hx_eq : x = x.minFac := by
      calc x = x.minFac * (x / x.minFac) := hmul.symm
        _ = x.minFac := by rw [heq, mul_one]
    rwa [hx_eq]
  · intro hgt
    have hypr : (x / x.minFac).minFac.Prime := Nat.minFac_prime (by omega)
    have hydvd : (x / x.minFac).minFac ∣ x :=
      dvd_trans (Nat.minFac_dvd _) ⟨x.minFac, by rw [mul_comm]; exact hmul.symm⟩
    exact Nat.minFac_le_of_dvd hypr.two_le hydvd

lemma rough_peel {m z : ℕ} (hm : 1 < m) (hz : z < m.minFac) (h5 : m < m.minFac ^ 5) :
    m.Prime ∨
    (∃ q1 q2, q1.Prime ∧ q2.Prime ∧ z < q1 ∧ q1 ≤ q2 ∧ q1 * q2 = m) ∨
    (∃ q1 q2 q3, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ z < q1 ∧ q1 ≤ q2 ∧ q2 ≤ q3 ∧
      q1 * q2 * q3 = m) ∨
    (∃ q1 q2 q3 q4, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ q4.Prime ∧
      z < q1 ∧ q1 ≤ q2 ∧ q2 ≤ q3 ∧ q3 ≤ q4 ∧ q1 * q2 * q3 * q4 = m) := by
  obtain ⟨hp1, hm1_eq, hm1_pos, hm1_one, hm1_le⟩ := peel_step hm
  set q1 := m.minFac
  set m1 := m / q1
  rcases eq_or_lt_of_le hm1_pos with h1_eq | h1_gt
  · exact Or.inl (hm1_one h1_eq.symm)
  obtain ⟨hp2, hm2_eq, hm2_pos, hm2_one, hm2_le⟩ := peel_step h1_gt
  set q2 := m1.minFac
  set m2 := m1 / q2
  have h12 : q1 ≤ q2 := hm1_le h1_gt
  rcases eq_or_lt_of_le hm2_pos with h2_eq | h2_gt
  · have hm1_pr : m1.Prime := hm2_one h2_eq.symm
    have hq2_m1 : q2 = m1 := hm1_pr.minFac_eq
    exact Or.inr (Or.inl ⟨q1, m1, hp1, hm1_pr, hz, hq2_m1 ▸ h12, hm1_eq⟩)
  obtain ⟨hp3, hm3_eq, hm3_pos, hm3_one, hm3_le⟩ := peel_step h2_gt
  set q3 := m2.minFac
  set m3 := m2 / q3
  have h23 : q2 ≤ q3 := hm2_le h2_gt
  rcases eq_or_lt_of_le hm3_pos with h3_eq | h3_gt
  · have hm2_pr : m2.Prime := hm3_one h3_eq.symm
    have hq3_m2 : q3 = m2 := hm2_pr.minFac_eq
    refine Or.inr (Or.inr (Or.inl ⟨q1, q2, m2, hp1, hp2, hm2_pr, hz, h12, hq3_m2 ▸ h23, ?_⟩))
    calc q1 * q2 * m2 = q1 * (q2 * m2) := by ring
      _ = q1 * m1 := by rw [hm2_eq]
      _ = m := hm1_eq
  obtain ⟨hp4, hm4_eq, hm4_pos, hm4_one, hm4_le⟩ := peel_step h3_gt
  set q4 := m3.minFac
  set m4 := m3 / q4
  have h34 : q3 ≤ q4 := hm3_le h3_gt
  rcases eq_or_lt_of_le hm4_pos with h4_eq | h4_gt
  · have hm3_pr : m3.Prime := hm4_one h4_eq.symm
    have hq4_m3 : q4 = m3 := hm3_pr.minFac_eq
    refine Or.inr (Or.inr (Or.inr ⟨q1, q2, q3, m3, hp1, hp2, hp3, hm3_pr,
      hz, h12, h23, hq4_m3 ▸ h34, ?_⟩))
    calc q1 * q2 * q3 * m3 = q1 * (q2 * (q3 * m3)) := by ring
      _ = q1 * (q2 * m2) := by rw [hm3_eq]
      _ = q1 * m1 := by rw [hm2_eq]
      _ = m := hm1_eq
  · exfalso
    have h45 : q4 ≤ m4 := le_trans (hm4_le h4_gt) (Nat.minFac_le (by omega))
    have hle2 : q1 ≤ q2 := h12
    have hle3 : q1 ≤ q3 := le_trans h12 h23
    have hle4 : q1 ≤ q4 := le_trans hle3 h34
    have hle5 : q1 ≤ m4 := le_trans hle4 h45
    have hprod : q1 ^ 5 ≤ m := by
      calc q1 ^ 5 = q1 * (q1 * (q1 * (q1 * q1))) := by ring
        _ ≤ q1 * (q2 * (q3 * (q4 * m4))) :=
          Nat.mul_le_mul_left q1 (Nat.mul_le_mul hle2
            (Nat.mul_le_mul hle3 (Nat.mul_le_mul hle4 hle5)))
        _ = q1 * (q2 * (q3 * m3)) := by rw [hm4_eq]
        _ = q1 * (q2 * m2) := by rw [hm3_eq]
        _ = q1 * m1 := by rw [hm2_eq]
        _ = m := hm1_eq
    omega

lemma log_div_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℝ) - a) / b ≤ Real.log ((b : ℝ) / a) ∧
    Real.log ((b : ℝ) / a) ≤ ((b : ℝ) - a) / a := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast (ha.trans_le hab)
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos har hbr)
    rw [Real.log_div har.ne' hbr.ne'] at h1
    rw [Real.log_div hbr.ne' har.ne']
    have heq : 1 - (a : ℝ) / b = ((b : ℝ) - a) / b := by field_simp
    linarith
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hbr har)
    have heq : (b : ℝ) / a - 1 = ((b : ℝ) - a) / a := by field_simp
    linarith

lemma bandMass_lower_eventual {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t : ℕ in atTop, (99 / 100 : ℝ) * (((b : ℝ) - a) / b) ≤ bandMass t a b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have hsub : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  have hpos : 0 < ((b : ℝ) - a) / b := div_pos hsub hbr
  have hlog := (log_div_bounds ha hab.le).1
  have hstrict : (99 / 100 : ℝ) * (((b : ℝ) - a) / b) < Real.log ((b : ℝ) / a) := by linarith
  exact ((bandMass_limit a b ha hab.le).eventually_const_lt hstrict).mono fun _ h => h.le

lemma bandMass_upper_eventual {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ t : ℕ in atTop, bandMass t u v ≤ (101 / 100 : ℝ) * (((v : ℝ) - u) / u) := by
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have hsub : (0 : ℝ) < (v : ℝ) - u := sub_pos.mpr (by exact_mod_cast huv)
  have hpos : 0 < ((v : ℝ) - u) / u := div_pos hsub hur
  have hlog := (log_div_bounds hu huv.le).2
  have hstrict : Real.log ((v : ℝ) / u) < (101 / 100 : ℝ) * (((v : ℝ) - u) / u) := by linarith
  exact ((bandMass_limit u v hu huv.le).eventually_lt_const hstrict).mono fun _ h => h.le

lemma bandMass_120_184_eventual :
    ∀ᶠ t : ℕ in atTop, bandMass t 120 184 ≤ (48 / 100 : ℝ) := by
  have h1 := (log_div_bounds (a := 120) (b := 150) (by decide) (by decide)).2
  have h2 := (log_div_bounds (a := 150) (b := 184) (by decide) (by decide)).2
  have hmul : ((184 : ℕ) : ℝ) / (120 : ℕ) =
      (((150 : ℕ) : ℝ) / (120 : ℕ)) * (((184 : ℕ) : ℝ) / (150 : ℕ)) := by norm_num
  have hlog : Real.log (((184 : ℕ) : ℝ) / (120 : ℕ)) < (48 / 100 : ℝ) := by
    rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h1 h2 ⊢
    linarith
  exact ((bandMass_limit 120 184 (by decide) (by decide)).eventually_lt_const hlog).mono
    fun _ h => h.le

lemma lt_succ_div_mul {a b : ℕ} (hb : 0 < b) : a < (a / b + 1) * b := by
  have h1 : b * (a / b) + Nat.mod a b = a := Nat.div_add_mod a b
  have h2 : Nat.mod a b < b := Nat.mod_lt a hb
  nlinarith

lemma theta_diff_eq_sum {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ b.primesLE \ a.primesLE, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hab)]

lemma mem_primesLE_sdiff {a b p : ℕ} :
    p ∈ b.primesLE \ a.primesLE ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpb, hp⟩, hna⟩
    exact ⟨lt_of_not_ge fun hpa => hna ⟨hpa, hp⟩, hpb, hp⟩
  · rintro ⟨hap, hpb, hp⟩
    exact ⟨⟨hpb, hp⟩, fun ⟨hpa, _⟩ => by omega⟩

set_option maxRecDepth 8192 in
lemma chebyshev_window_bounds :
    ∀ᶠ t : ℕ in atTop,
      31 ≤ t ∧
      (∀ m : ℕ, 11 * t ^ 600 ≤ m → m ≤ 20 * t ^ 600 →
        (97 / 100 : ℝ) * ((t : ℝ) ^ 600) ≤
          (((31 * t ^ 600 - m).primesLE \ (30 * t ^ 600 - m).primesLE).card : ℝ) *
            (601 * Real.log (t : ℝ))) ∧
      (∀ m : ℕ, 10 * t ^ 600 < m → m < 21 * t ^ 600 →
        (((31 * t ^ 600 - m).primesLE \ (30 * t ^ 600 - m - 1).primesLE).card : ℝ) *
          (600 * Real.log (t : ℝ)) ≤ (103 / 100 : ℝ) * ((t : ℝ) ^ 600)) ∧
      (∀ d s : ℕ, s ≤ 600 → t ^ s < d → d ≤ t ^ 560 →
        (895 / 100 : ℝ) * (((t : ℝ) ^ 600) / (d : ℝ)) ≤
          ((((20 * t ^ 600) / d).primesLE \ ((11 * t ^ 600) / d).primesLE).card : ℝ) *
            (((601 - s : ℕ) : ℝ) * Real.log (t : ℝ))) ∧
      (∀ d s : ℕ, 1 ≤ s → 1 ≤ d → d ≤ t ^ 560 →
        (((((21 * t ^ 600) / d).primesLE \ ((10 * t ^ 600) / d).primesLE).filter
          (fun q => t ^ s < q)).card : ℝ) *
            ((s : ℝ) * Real.log (t : ℝ)) ≤
          (1105 / 100 : ℝ) * (((t : ℝ) ^ 600) / (d : ℝ))) := by
  have hpnt : Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp <|
    (hpnt.eventually_const_lt (by norm_num : (9995 / 10000 : ℝ) < 1)).and
      (hpnt.eventually_lt_const (by norm_num : (1 : ℝ) < 10005 / 10000))
  filter_upwards [eventually_ge_atTop (max (max N0 1000) 31)] with t ht
  have ht31 : 31 ≤ t := le_trans (le_max_right _ _) ht
  have ht1000 : 1000 ≤ t := le_trans (le_max_right N0 1000) (le_trans (le_max_left _ 31) ht)
  have htN0 : N0 ≤ t := le_trans (le_max_left N0 1000) (le_trans (le_max_left _ 31) ht)
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have ht_le_40 : t ≤ t ^ 40 := Nat.le_self_pow (Nat.succ_ne_zero _) t
  have ht_le_600 : t ≤ t ^ 600 := Nat.le_self_pow (Nat.succ_ne_zero _) t
  have htheta : ∀ n : ℕ, N0 ≤ n → 1 ≤ n →
      (9995 / 10000 : ℝ) * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) ∧
      Chebyshev.theta (n : ℝ) ≤ (10005 / 10000 : ℝ) * (n : ℝ) := by
    intro n hnN hn1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨hlo, hhi⟩ := hN0 n hnN
    exact ⟨((lt_div_iff₀ hnr).mp hlo).le, ((div_lt_iff₀ hnr).mp hhi).le⟩
  refine ⟨ht31, ?_, ?_, ?_, ?_⟩
  · intro m hm_lo hm_hi
    set L := 30 * t ^ 600 - m
    set U := 31 * t ^ 600 - m
    have hLU : L ≤ U := by omega
    have hLN0 : N0 ≤ L := by
      have : t ^ 600 ≤ L := by omega
      omega
    have hL1 : 1 ≤ L := by
      have : 1 ≤ t ^ 600 := Nat.one_le_pow _ _ htpos
      omega
    have hU_eq : U = L + t ^ 600 := by omega
    have hL_le : L ≤ 20 * t ^ 600 := by omega
    have hU_pow : U ≤ t ^ 601 := by
      have h20 : U ≤ 20 * t ^ 600 := by omega
      have ht20 : 20 * t ^ 600 ≤ t * t ^ 600 := Nat.mul_le_mul_right _ (by omega)
      have hpow : t * t ^ 600 = t ^ 601 := by rw [← pow_succ']
      omega
    have htL := (htheta L hLN0 hL1).2
    have htU := (htheta U (le_trans hLN0 hLU) (le_trans hL1 hLU)).1
    have hU_cast : (U : ℝ) = (L : ℝ) + (t : ℝ) ^ 600 := by
      have : (U : ℝ) = ((L + t ^ 600 : ℕ) : ℝ) := by rw [hU_eq]
      push_cast at this
      exact this
    have hL_cast : (L : ℝ) ≤ 20 * (t : ℝ) ^ 600 := by exact_mod_cast hL_le
    have hdiff : (97 / 100 : ℝ) * (t : ℝ) ^ 600 ≤
        Chebyshev.theta (U : ℝ) - Chebyshev.theta (L : ℝ) := by
      linarith
    rw [theta_diff_eq_sum hLU] at hdiff
    refine hdiff.trans ?_
    calc (∑ p ∈ U.primesLE \ L.primesLE, Real.log (p : ℝ))
        ≤ ∑ _p ∈ U.primesLE \ L.primesLE, 601 * Real.log (t : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨_, hpU, hpp⟩ := mem_primesLE_sdiff.mp hp
          have hpt : (p : ℝ) ≤ (t : ℝ) ^ 601 := by exact_mod_cast (le_trans hpU hU_pow)
          simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hpp.pos) hpt
      _ = ((U.primesLE \ L.primesLE).card : ℝ) * (601 * Real.log (t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro m hm_lo hm_hi
    set L := 30 * t ^ 600 - m - 1
    set U := 31 * t ^ 600 - m
    have h1_600 : 1 ≤ t ^ 600 := Nat.one_le_pow _ _ htpos
    have hL_ge : 9 * t ^ 600 ≤ L := by omega
    have hL_le : L ≤ 20 * t ^ 600 := by omega
    have hLU : L ≤ U := by omega
    have hU_eq : U = L + t ^ 600 + 1 := by omega
    have hLN0 : N0 ≤ L := by omega
    have htL := (htheta L hLN0 (by omega)).1
    have htU := (htheta U (le_trans hLN0 hLU) (by omega)).2
    have hU_cast : (U : ℝ) = (L : ℝ) + (t : ℝ) ^ 600 + 1 := by
      have : (U : ℝ) = ((L + t ^ 600 + 1 : ℕ) : ℝ) := by rw [hU_eq]
      push_cast at this
      exact this
    have hL_cast : (L : ℝ) ≤ 20 * (t : ℝ) ^ 600 := by exact_mod_cast hL_le
    have h1000_cast : (1000 : ℝ) ≤ (t : ℝ) ^ 600 := by
      exact_mod_cast le_trans ht1000 ht_le_600
    have hdiff : Chebyshev.theta (U : ℝ) - Chebyshev.theta (L : ℝ) ≤
        (103 / 100 : ℝ) * (t : ℝ) ^ 600 := by
      linarith
    rw [theta_diff_eq_sum hLU] at hdiff
    refine le_trans ?_ hdiff
    calc ((U.primesLE \ L.primesLE).card : ℝ) * (600 * Real.log (t : ℝ))
        = ∑ _p ∈ U.primesLE \ L.primesLE, 600 * Real.log (t : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ U.primesLE \ L.primesLE, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpL, _, _⟩ := mem_primesLE_sdiff.mp hp
          have htp : (t : ℝ) ^ 600 ≤ (p : ℝ) := by
            exact_mod_cast (show t ^ 600 ≤ p by omega)
          simpa [Real.log_pow] using Real.log_le_log (pow_pos htr 600) htp
  · intro d s hs hds hd560
    have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hds
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd_pos
    set L := (11 * t ^ 600) / d
    set U := (20 * t ^ 600) / d
    have hLU : L ≤ U := Nat.div_le_div_right (by omega)
    have ht40_L : 11 * t ^ 40 ≤ L := by
      apply (Nat.le_div_iff_mul_le hd_pos).mpr
      calc 11 * t ^ 40 * d ≤ 11 * t ^ 40 * t ^ 560 := Nat.mul_le_mul_left _ hd560
        _ = 11 * (t ^ 40 * t ^ 560) := by ring
        _ = 11 * t ^ 600 := by rw [← pow_add]
    have hLN0 : N0 ≤ L := by omega
    have hL1000 : 1000 ≤ L := by omega
    set x : ℝ := (t : ℝ) ^ 600 / (d : ℝ)
    have hx1000 : (1000 : ℝ) ≤ x := by
      rw [le_div_iff₀ hdr]
      have h1 : 1000 * d ≤ t ^ 40 * t ^ 560 :=
        Nat.mul_le_mul (le_trans ht1000 ht_le_40) hd560
      have h2 : t ^ 40 * t ^ 560 = t ^ 600 := by rw [← pow_add]
      exact_mod_cast (h1.trans_eq h2)
    have hL_up : (L : ℝ) ≤ 11 * x := by
      rw [show 11 * x = (11 * (t : ℝ) ^ 600) / (d : ℝ) by ring, le_div_iff₀ hdr]
      exact_mod_cast Nat.div_mul_le_self (11 * t ^ 600) d
    have hU_lo : 20 * x - 1 ≤ (U : ℝ) := by
      have hdiv : 20 * t ^ 600 < (U + 1) * d := lt_succ_div_mul hd_pos
      have hcast : (20 : ℝ) * (t : ℝ) ^ 600 ≤ ((U : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hdiv.le
      have hdivr := (div_le_iff₀ hdr).mpr hcast
      rw [show (20 * (t : ℝ) ^ 600) / (d : ℝ) = 20 * x by ring] at hdivr
      linarith
    have htL := (htheta L hLN0 (by omega)).2
    have htU := (htheta U (le_trans hLN0 hLU) (by omega)).1
    have hdiff : (895 / 100 : ℝ) * x ≤
        Chebyshev.theta (U : ℝ) - Chebyshev.theta (L : ℝ) := by
      linarith
    rw [theta_diff_eq_sum hLU] at hdiff
    refine hdiff.trans ?_
    calc (∑ q ∈ U.primesLE \ L.primesLE, Real.log (q : ℝ))
        ≤ ∑ _q ∈ U.primesLE \ L.primesLE, ((601 - s : ℕ) : ℝ) * Real.log (t : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨_, hqU, hqp⟩ := mem_primesLE_sdiff.mp hq
          have hdq : q * d ≤ 20 * t ^ 600 := (Nat.le_div_iff_mul_le hd_pos).mp hqU
          have h20_pow : 20 * t ^ 600 ≤ t ^ 601 := by
            calc 20 * t ^ 600 ≤ t * t ^ 600 := Nat.mul_le_mul_right _ (by omega)
              _ = t ^ 601 := by rw [← pow_succ']
          have hq_pow : q ≤ t ^ (601 - s) := by
            have hmul_lt : q * t ^ s < t ^ (601 - s) * t ^ s := by
              calc q * t ^ s < q * d := Nat.mul_lt_mul_of_pos_left hds hqp.pos
                _ ≤ t ^ 601 := le_trans hdq h20_pow
                _ = t ^ (601 - s) * t ^ s := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            exact (Nat.lt_of_mul_lt_mul_right hmul_lt).le
          have hqr : (q : ℝ) ≤ (t : ℝ) ^ (601 - s) := by exact_mod_cast hq_pow
          simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hqp.pos) hqr
      _ = ((U.primesLE \ L.primesLE).card : ℝ) * (((601 - s : ℕ) : ℝ) * Real.log (t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro d s _ hd1 hd560
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    set L := (10 * t ^ 600) / d
    set U := (21 * t ^ 600) / d
    have hLU : L ≤ U := Nat.div_le_div_right (by omega)
    have ht40_L : 10 * t ^ 40 ≤ L := by
      apply (Nat.le_div_iff_mul_le hd1).mpr
      calc 10 * t ^ 40 * d ≤ 10 * t ^ 40 * t ^ 560 := Nat.mul_le_mul_left _ hd560
        _ = 10 * (t ^ 40 * t ^ 560) := by ring
        _ = 10 * t ^ 600 := by rw [← pow_add]
    have hLN0 : N0 ≤ L := by omega
    set x : ℝ := (t : ℝ) ^ 600 / (d : ℝ)
    have hx1000 : (1000 : ℝ) ≤ x := by
      rw [le_div_iff₀ hdr]
      have h1 : 1000 * d ≤ t ^ 40 * t ^ 560 :=
        Nat.mul_le_mul (le_trans ht1000 ht_le_40) hd560
      have h2 : t ^ 40 * t ^ 560 = t ^ 600 := by rw [← pow_add]
      exact_mod_cast (h1.trans_eq h2)
    have hU_up : (U : ℝ) ≤ 21 * x := by
      rw [show 21 * x = (21 * (t : ℝ) ^ 600) / (d : ℝ) by ring, le_div_iff₀ hdr]
      exact_mod_cast Nat.div_mul_le_self (21 * t ^ 600) d
    have hL_lo : 10 * x - 1 ≤ (L : ℝ) := by
      have hdiv : 10 * t ^ 600 < (L + 1) * d := lt_succ_div_mul hd1
      have hcast : (10 : ℝ) * (t : ℝ) ^ 600 ≤ ((L : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hdiv.le
      have hdivr := (div_le_iff₀ hdr).mpr hcast
      rw [show (10 * (t : ℝ) ^ 600) / (d : ℝ) = 10 * x by ring] at hdivr
      linarith
    have htL := (htheta L hLN0 (by omega)).1
    have htU := (htheta U (le_trans hLN0 hLU) (by omega)).2
    have hdiff : Chebyshev.theta (U : ℝ) - Chebyshev.theta (L : ℝ) ≤
        (1105 / 100 : ℝ) * x := by
      linarith
    rw [theta_diff_eq_sum hLU] at hdiff
    refine le_trans ?_ hdiff
    set F := (U.primesLE \ L.primesLE).filter (fun q => t ^ s < q)
    calc (F.card : ℝ) * ((s : ℝ) * Real.log (t : ℝ))
        = ∑ _q ∈ F, (s : ℝ) * Real.log (t : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ F, Real.log (q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hqs : t ^ s < q := (Finset.mem_filter.mp hq).2
          have hqr : (t : ℝ) ^ s ≤ (q : ℝ) := by exact_mod_cast hqs.le
          simpa [Real.log_pow] using Real.log_le_log (pow_pos htr s) hqr
      _ ≤ ∑ q ∈ U.primesLE \ L.primesLE, Real.log (q : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro q hq _
          obtain ⟨_, _, hqp⟩ := mem_primesLE_sdiff.mp hq
          exact Real.log_nonneg (by exact_mod_cast hqp.one_le)

def lBand (i : ℕ) : ℕ := 121 + 8 * i
def rBand (i : ℕ) : ℕ := 120 + 16 * i

def lhsActive (i j : ℕ) : Bool :=
  decide (i < j ∧ lBand (i + 1) + 2 * lBand (j + 1) ≤ 600)

def lhsTermNat (i j : ℕ) : ℕ :=
  if lhsActive i j then
    (895 * 600 * 99 * 99 * 8 * 8 * 1000000) /
      (100 * (601 - lBand i - lBand j) * 100 * lBand (i + 1) * 100 * lBand (j + 1))
  else 0

def r2TermNat (i : ℕ) : ℕ :=
  (1105 * 600 * 101 * 16 * 1000000) /
    (100 * (600 - rBand (i + 1)) * 100 * rBand i) + 1

def r3Active (i j : ℕ) : Bool :=
  decide (i ≤ j ∧ rBand i < 201 ∧ rBand i + 2 * rBand j < 602)

def r3TermNat (i j : ℕ) : ℕ :=
  if r3Active i j then
    (1105 * 600 * 101 * 101 * 16 * 16 * 1000000) /
      (100 * max (rBand j) (600 - rBand (i + 1) - rBand (j + 1)) *
        100 * rBand i * 100 * rBand j) + 1
  else 0

lemma lhsSum_cert :
    2670000 ≤ ∑ i ∈ range 15, ∑ j ∈ range 15, lhsTermNat i j := by decide

lemma r2Sum_cert :
    ∑ i ∈ range 12, r2TermNat i ≤ 17500000 := by decide

lemma r3Sum_cert :
    ∑ i ∈ range 12, ∑ j ∈ range 12, r3TermNat i j ≤ 7500000 := by decide

lemma mem_band_sdiff {t a b p : ℕ} :
    p ∈ primesUpTo (t ^ b) \ primesUpTo (t ^ a) ↔ p.Prime ∧ t ^ a < p ∧ p ≤ t ^ b := by
  rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp, hpb⟩, hna⟩
    exact ⟨hp, lt_of_not_ge fun hpa => hna ⟨hp, hpa⟩, hpb⟩
  · rintro ⟨hp, hap, hpb⟩
    exact ⟨⟨hp, hpb⟩, fun ⟨_, hpa⟩ => by omega⟩

section ClassicalCounting

open Classical

noncomputable def mLeftSet (t : ℕ) : Finset ℕ :=
  (Finset.Icc (11 * t ^ 600) (20 * t ^ 600)).filter fun m =>
    ∃ q1 q2 q3, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧
      t ^ 121 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 * q2 * q3 = m

set_option maxRecDepth 8192 in
lemma mLeftSet_lower :
    ∀ᶠ t : ℕ in atTop,
      (267 / 100 : ℝ) * (t : ℝ) ^ 600 ≤
        ((mLeftSet t).card : ℝ) * (600 * Real.log (t : ℝ)) := by
  have hbands : ∀ᶠ t : ℕ in atTop, ∀ i ∈ range 15,
      (99 / 100 : ℝ) * (((lBand (i + 1) : ℝ) - lBand i) / lBand (i + 1)) ≤
        bandMass t (lBand i) (lBand (i + 1)) := by
    rw [eventually_all_finset]
    intro i _
    exact bandMass_lower_eventual (by unfold lBand; omega) (by unfold lBand; omega)
  filter_upwards [chebyshev_window_bounds, hbands] with t ⟨ht31, _, _, hq3_lo, _⟩ hbm
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  have ht600_nn : (0 : ℝ) ≤ (t : ℝ) ^ 600 := pow_nonneg htr.le 600
  let B (i : ℕ) : Finset ℕ := primesUpTo (t ^ lBand (i + 1)) \ primesUpTo (t ^ lBand i)
  let Q3 (d : ℕ) : Finset ℕ := ((20 * t ^ 600) / d).primesLE \ ((11 * t ^ 600) / d).primesLE
  let IJ : Finset (ℕ × ℕ) :=
    ((range 15) ×ˢ (range 15)).filter fun p => lhsActive p.1 p.2 = true
  let Triples :=
    IJ.sigma fun ij =>
      ((B ij.1) ×ˢ (B ij.2)).sigma fun q12 => Q3 (q12.1 * q12.2)
  have hcard_le : Triples.card ≤ (mLeftSet t).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2.1.1 * x.2.1.2 * x.2.2) ?_ ?_
    · rintro ⟨⟨i, j⟩, ⟨⟨q1, q2⟩, q3⟩⟩ hx
      obtain ⟨hij, hrest⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq12, hq3⟩ := Finset.mem_sigma.mp hrest
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
      obtain ⟨hij_prod, hact⟩ := Finset.mem_filter.mp hij
      obtain ⟨hi_r, hj_r⟩ := Finset.mem_product.mp hij_prod
      have hact' : i < j ∧ lBand (i + 1) + 2 * lBand (j + 1) ≤ 600 := by
        simpa [lhsActive] using hact
      obtain ⟨hp1, hq1_lo, hq1_hi⟩ := mem_band_sdiff.mp hq1
      obtain ⟨hp2, hq2_lo, hq2_hi⟩ := mem_band_sdiff.mp hq2
      obtain ⟨hq3_lo_div, hq3_hi_div, hp3⟩ := mem_primesLE_sdiff.mp hq3
      have hd_pos : 0 < q1 * q2 := Nat.mul_pos hp1.pos hp2.pos
      have hm_hi : q1 * q2 * q3 ≤ 20 * t ^ 600 := by
        have h := (Nat.le_div_iff_mul_le hd_pos).mp hq3_hi_div
        linarith
      have hm_lo : 11 * t ^ 600 < q1 * q2 * q3 := by
        have h1 : (11 * t ^ 600) / (q1 * q2) + 1 ≤ q3 := hq3_lo_div
        have h2 : ((11 * t ^ 600) / (q1 * q2) + 1) * (q1 * q2) ≤ q3 * (q1 * q2) :=
          Nat.mul_le_mul_right _ h1
        have h3 : 11 * t ^ 600 < ((11 * t ^ 600) / (q1 * q2) + 1) * (q1 * q2) :=
          lt_succ_div_mul hd_pos
        linarith
      have h12 : q1 < q2 := by
        have hpow : t ^ lBand (i + 1) ≤ t ^ lBand j :=
          Nat.pow_le_pow_right htpos (by unfold lBand; omega)
        exact lt_of_le_of_lt (le_trans hq1_hi hpow) hq2_lo
      have h23 : q2 < q3 := by
        have h12_pow : q1 * q2 ≤ t ^ (lBand (i + 1) + lBand (j + 1)) := by
          rw [pow_add]
          exact Nat.mul_le_mul hq1_hi hq2_hi
        have hrem : t ^ lBand (j + 1) ≤ t ^ (600 - lBand (i + 1) - lBand (j + 1)) :=
          Nat.pow_le_pow_right htpos (by omega)
        have hprod_le : (q1 * q2) * q2 ≤ t ^ 600 := by
          calc (q1 * q2) * q2 ≤ t ^ (lBand (i + 1) + lBand (j + 1)) * t ^ lBand (j + 1) :=
                Nat.mul_le_mul h12_pow hq2_hi
            _ ≤ t ^ (lBand (i + 1) + lBand (j + 1)) * t ^ (600 - lBand (i + 1) - lBand (j + 1)) :=
                Nat.mul_le_mul_left _ hrem
            _ = t ^ 600 := by rw [← pow_add]; congr 1; omega
        have hlt_prod : (q1 * q2) * q2 < (q1 * q2) * q3 := by linarith
        exact Nat.lt_of_mul_lt_mul_left hlt_prod
      have h121 : t ^ 121 < q1 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right htpos (by unfold lBand; omega)) hq1_lo
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo.le, hm_hi⟩,
        ⟨q1, q2, q3, hp1, hp2, hp3, h121, h12, h23, rfl⟩⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨q1, q2⟩, q3⟩⟩ hx ⟨⟨i', j'⟩, ⟨⟨q1', q2'⟩, q3'⟩⟩ hy heq
      have heq_prod : q1 * q2 * q3 = q1' * q2' * q3' := heq
      rw [Finset.mem_coe] at hx hy
      obtain ⟨hij, hrest⟩ := Finset.mem_sigma.mp hx
      dsimp only at hij hrest
      obtain ⟨hq12, hq3⟩ := Finset.mem_sigma.mp hrest
      dsimp only at hq12 hq3
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
      dsimp only at hq1 hq2
      obtain ⟨hij_prod, hact⟩ := Finset.mem_filter.mp hij
      dsimp only at hij_prod hact
      have hact' : i < j ∧ lBand (i + 1) + 2 * lBand (j + 1) ≤ 600 := by
        simpa [lhsActive] using hact
      obtain ⟨hij', hrest'⟩ := Finset.mem_sigma.mp hy
      dsimp only at hij' hrest'
      obtain ⟨hq12', hq3'⟩ := Finset.mem_sigma.mp hrest'
      dsimp only at hq12' hq3'
      obtain ⟨hq1', hq2'⟩ := Finset.mem_product.mp hq12'
      dsimp only at hq1' hq2'
      obtain ⟨hij_prod', hact2⟩ := Finset.mem_filter.mp hij'
      dsimp only at hij_prod' hact2
      have hact2' : i' < j' ∧ lBand (i' + 1) + 2 * lBand (j' + 1) ≤ 600 := by
        simpa [lhsActive] using hact2
      obtain ⟨hp1, hq1_lo, hq1_hi⟩ := mem_band_sdiff.mp hq1
      obtain ⟨hp2, hq2_lo, hq2_hi⟩ := mem_band_sdiff.mp hq2
      obtain ⟨hq3_lo_div, _, hp3⟩ := mem_primesLE_sdiff.mp hq3
      obtain ⟨hp1', hq1_lo', hq1_hi'⟩ := mem_band_sdiff.mp hq1'
      obtain ⟨hp2', hq2_lo', hq2_hi'⟩ := mem_band_sdiff.mp hq2'
      obtain ⟨hq3_lo_div', _, hp3'⟩ := mem_primesLE_sdiff.mp hq3'
      have h12 : q1 ≤ q2 := by
        have hpow : t ^ lBand (i + 1) ≤ t ^ lBand j :=
          Nat.pow_le_pow_right htpos (by unfold lBand; omega)
        exact le_trans (le_trans hq1_hi hpow) hq2_lo.le
      have h12' : q1' ≤ q2' := by
        have hpow : t ^ lBand (i' + 1) ≤ t ^ lBand j' :=
          Nat.pow_le_pow_right htpos (by unfold lBand; omega)
        exact le_trans (le_trans hq1_hi' hpow) hq2_lo'.le
      have h23 : q2 ≤ q3 := by
        have hd_pos : 0 < q1 * q2 := Nat.mul_pos hp1.pos hp2.pos
        have hm_lo : 11 * t ^ 600 < q1 * q2 * q3 := by
          have h1 : (11 * t ^ 600) / (q1 * q2) + 1 ≤ q3 := hq3_lo_div
          have h2 := Nat.mul_le_mul_right (q1 * q2) h1
          have h3 := lt_succ_div_mul (a := 11 * t ^ 600) hd_pos
          linarith
        have h12_pow : (q1 * q2) * q2 ≤ t ^ 600 := by
          calc (q1 * q2) * q2 ≤ (t ^ lBand (i + 1) * t ^ lBand (j + 1)) * t ^ lBand (j + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul hq1_hi hq2_hi) hq2_hi
            _ = t ^ (lBand (i + 1) + lBand (j + 1) + lBand (j + 1)) := by rw [← pow_add, ← pow_add]
            _ ≤ t ^ 600 := Nat.pow_le_pow_right htpos (by omega)
        have hlt_prod : (q1 * q2) * q2 < (q1 * q2) * q3 :=
          lt_of_le_of_lt h12_pow (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hm_lo)
        exact (Nat.lt_of_mul_lt_mul_left hlt_prod).le
      have h23' : q2' ≤ q3' := by
        have hd_pos : 0 < q1' * q2' := Nat.mul_pos hp1'.pos hp2'.pos
        have hm_lo : 11 * t ^ 600 < q1' * q2' * q3' := by
          have h1 : (11 * t ^ 600) / (q1' * q2') + 1 ≤ q3' := hq3_lo_div'
          have h2 := Nat.mul_le_mul_right (q1' * q2') h1
          have h3 := lt_succ_div_mul (a := 11 * t ^ 600) hd_pos
          linarith
        have h12_pow : (q1' * q2') * q2' ≤ t ^ 600 := by
          calc (q1' * q2') * q2' ≤
                (t ^ lBand (i' + 1) * t ^ lBand (j' + 1)) * t ^ lBand (j' + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul hq1_hi' hq2_hi') hq2_hi'
            _ = t ^ (lBand (i' + 1) + lBand (j' + 1) + lBand (j' + 1)) := by
                rw [← pow_add, ← pow_add]
            _ ≤ t ^ 600 := Nat.pow_le_pow_right htpos (by omega)
        have hlt_prod : (q1' * q2') * q2' < (q1' * q2') * q3' :=
          lt_of_le_of_lt h12_pow (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hm_lo)
        exact (Nat.lt_of_mul_lt_mul_left hlt_prod).le
      obtain ⟨hmf1, hmf2, hmf3⟩ := minFac_triple hp1 hp2 hp3 h12 h23
      obtain ⟨hmf1', hmf2', hmf3'⟩ := minFac_triple hp1' hp2' hp3' h12' h23'
      have heq1 : q1 = q1' := by rw [← hmf1, ← hmf1', heq_prod]
      subst heq1
      have heq2 : q2 = q2' := by rw [← hmf2, ← hmf2', heq_prod]
      subst heq2
      have heq3 : q3 = q3' := by rw [← hmf3, ← hmf3', heq_prod]
      subst heq3
      have hi_eq : i = i' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_p : t ^ lBand (i + 1) ≤ t ^ lBand i' :=
            Nat.pow_le_pow_right htpos (by unfold lBand; omega)
          exact absurd (lt_of_le_of_lt (le_trans hq1_hi hle_p) hq1_lo') (lt_irrefl _)
        · have hle_p : t ^ lBand (i' + 1) ≤ t ^ lBand i :=
            Nat.pow_le_pow_right htpos (by unfold lBand; omega)
          exact absurd (lt_of_le_of_lt (le_trans hq1_hi' hle_p) hq1_lo) (lt_irrefl _)
      have hj_eq : j = j' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_p : t ^ lBand (j + 1) ≤ t ^ lBand j' :=
            Nat.pow_le_pow_right htpos (by unfold lBand; omega)
          exact absurd (lt_of_le_of_lt (le_trans hq2_hi hle_p) hq2_lo') (lt_irrefl _)
        · have hle_p : t ^ lBand (j' + 1) ≤ t ^ lBand j :=
            Nat.pow_le_pow_right htpos (by unfold lBand; omega)
          exact absurd (lt_of_le_of_lt (le_trans hq2_hi' hle_p) hq2_lo) (lt_irrefl _)
      subst hi_eq hj_eq
      rfl
  have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have htriples_eq : (Triples.card : ℝ) =
      ∑ ij ∈ IJ, ∑ q12 ∈ (B ij.1) ×ˢ (B ij.2), ((Q3 (q12.1 * q12.2)).card : ℝ) := by
    simp only [Triples, Finset.card_sigma, Nat.cast_sum]
  have hterm_ij : ∀ ij ∈ IJ,
      ((lhsTermNat ij.1 ij.2 : ℝ) / 1000000) * (t : ℝ) ^ 600 ≤
        (∑ q12 ∈ (B ij.1) ×ˢ (B ij.2), ((Q3 (q12.1 * q12.2)).card : ℝ)) *
          (600 * Real.log (t : ℝ)) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hij_prod, hact⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi_r, hj_r⟩ := Finset.mem_product.mp hij_prod
    have hi15 : i < 15 := Finset.mem_range.mp hi_r
    have hj15 : j < 15 := Finset.mem_range.mp hj_r
    have hact' : i < j ∧ lBand (i + 1) + 2 * lBand (j + 1) ≤ 600 := by
      simpa [lhsActive] using hact
    set s := lBand i + lBand j
    have hs_le : s ≤ 600 := by unfold s lBand at *; omega
    have hden_pos : 0 < (601 - s : ℕ) := by omega
    have hden_r : (0 : ℝ) < ((601 - s : ℕ) : ℝ) := by exact_mod_cast hden_pos
    have hpoint : ∀ q12 ∈ (B i) ×ˢ (B j),
        (895 / 100 : ℝ) * ((600 : ℝ) / ((601 - s : ℕ) : ℝ)) *
          ((t : ℝ) ^ 600 * ((q12.1 : ℝ)⁻¹ * (q12.2 : ℝ)⁻¹)) ≤
          ((Q3 (q12.1 * q12.2)).card : ℝ) * (600 * Real.log (t : ℝ)) := by
      rintro ⟨q1, q2⟩ hq12
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
      obtain ⟨hp1, hq1_lo, hq1_hi⟩ := mem_band_sdiff.mp hq1
      obtain ⟨hp2, hq2_lo, hq2_hi⟩ := mem_band_sdiff.mp hq2
      have hds : t ^ s < q1 * q2 := by
        rw [show t ^ s = t ^ lBand i * t ^ lBand j by rw [← pow_add]]
        exact Nat.mul_lt_mul'' hq1_lo hq2_lo
      have hd560 : q1 * q2 ≤ t ^ 560 := by
        calc q1 * q2 ≤ t ^ lBand (i + 1) * t ^ lBand (j + 1) := Nat.mul_le_mul hq1_hi hq2_hi
          _ = t ^ (lBand (i + 1) + lBand (j + 1)) := by rw [← pow_add]
          _ ≤ t ^ 560 := Nat.pow_le_pow_right htpos (by unfold lBand at *; omega)
      have hraw := hq3_lo (q1 * q2) s hs_le hds hd560
      have hscaled := mul_le_mul_of_nonneg_right hraw (div_nonneg (by norm_num : (0 : ℝ) ≤ 600) hden_r.le)
      have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hp1.pos
      have hq2r : (0 : ℝ) < q2 := by exact_mod_cast hp2.pos
      convert hscaled using 1
      · push_cast; field_simp
      · dsimp only [Q3]; field_simp
    have hsum1 := Finset.sum_le_sum hpoint
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hprod_sum : (∑ q12 ∈ (B i) ×ˢ (B j), (q12.1 : ℝ)⁻¹ * (q12.2 : ℝ)⁻¹) =
        bandMass t (lBand i) (lBand (i + 1)) * bandMass t (lBand j) (lBand (j + 1)) := by
      unfold bandMass
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.mul_sum]
    rw [hprod_sum] at hsum1
    have hbi := hbm i hi_r
    have hbj := hbm j hj_r
    have hbi_sub : (lBand (i + 1) : ℝ) - lBand i = 8 := by
      unfold lBand; push_cast; ring
    have hbj_sub : (lBand (j + 1) : ℝ) - lBand j = 8 := by
      unfold lBand; push_cast; ring
    rw [hbi_sub] at hbi
    rw [hbj_sub] at hbj
    have hbm_prod :
        ((99 / 100 : ℝ) * (8 / (lBand (i + 1) : ℝ))) *
          ((99 / 100 : ℝ) * (8 / (lBand (j + 1) : ℝ))) ≤
          bandMass t (lBand i) (lBand (i + 1)) * bandMass t (lBand j) (lBand (j + 1)) := by
      apply mul_le_mul hbi hbj (by unfold lBand; positivity)
      exact le_trans (by unfold lBand; positivity) hbi
    have hdiv_nat := Nat.div_mul_le_self (895 * 600 * 99 * 99 * 8 * 8 * 1000000)
      (100 * (601 - lBand i - lBand j) * 100 * lBand (i + 1) * 100 * lBand (j + 1))
    have hterm_eq : lhsTermNat i j =
        (895 * 600 * 99 * 99 * 8 * 8 * 1000000) /
          (100 * (601 - lBand i - lBand j) * 100 * lBand (i + 1) * 100 * lBand (j + 1)) := by
      simp [lhsTermNat, hact]
    rw [← hterm_eq] at hdiv_nat
    have hdiv_r : ((lhsTermNat i j : ℝ)) *
        ((100 : ℝ) * ((601 - s : ℕ) : ℝ) * 100 * (lBand (i + 1) : ℝ) * 100 * (lBand (j + 1) : ℝ)) ≤
        (895 * 600 * 99 * 99 * 8 * 8 * 1000000 : ℝ) := by
      have hs_eq : 601 - lBand i - lBand j = 601 - s := by unfold s; omega
      rw [← hs_eq]
      exact_mod_cast hdiv_nat
    have hb1_pos : (0 : ℝ) < lBand (i + 1) := by unfold lBand; positivity
    have hb2_pos : (0 : ℝ) < lBand (j + 1) := by unfold lBand; positivity
    have hstep1 : (lhsTermNat i j : ℝ) / 1000000 ≤
        (895 / 100 : ℝ) * ((600 : ℝ) / ((601 - s : ℕ) : ℝ)) *
          (((99 / 100 : ℝ) * (8 / (lBand (i + 1) : ℝ))) *
            ((99 / 100 : ℝ) * (8 / (lBand (j + 1) : ℝ)))) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      have hpos_den : (0 : ℝ) < 100 * ((601 - s : ℕ) : ℝ) * 100 * (lBand (i + 1) : ℝ) *
          100 * (lBand (j + 1) : ℝ) := by positivity
      rw [show (895 / 100 : ℝ) * ((600 : ℝ) / ((601 - s : ℕ) : ℝ)) *
            (((99 / 100 : ℝ) * (8 / (lBand (i + 1) : ℝ))) *
              ((99 / 100 : ℝ) * (8 / (lBand (j + 1) : ℝ)))) * 1000000 =
          (895 * 600 * 99 * 99 * 8 * 8 * 1000000 : ℝ) /
            (100 * ((601 - s : ℕ) : ℝ) * 100 * (lBand (i + 1) : ℝ) * 100 * (lBand (j + 1) : ℝ))
          by field_simp]
      exact (le_div_iff₀ hpos_den).mpr hdiv_r
    have hstep2 : ((lhsTermNat i j : ℝ) / 1000000) * (t : ℝ) ^ 600 ≤
        (895 / 100 : ℝ) * ((600 : ℝ) / ((601 - s : ℕ) : ℝ)) *
          ((t : ℝ) ^ 600 *
            (bandMass t (lBand i) (lBand (i + 1)) * bandMass t (lBand j) (lBand (j + 1)))) := by
      have hcomb := le_trans hstep1 (mul_le_mul_of_nonneg_left hbm_prod (by positivity))
      have hmul := mul_le_mul_of_nonneg_right hcomb ht600_nn
      linarith
    exact le_trans hstep2 hsum1
  have hsum_IJ := Finset.sum_le_sum hterm_ij
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div] at hsum_IJ
  have hIJ_sum : (∑ ij ∈ IJ, (lhsTermNat ij.1 ij.2 : ℝ)) =
      ∑ i ∈ range 15, ∑ j ∈ range 15, (lhsTermNat i j : ℝ) := by
    rw [← Finset.sum_product']
    simp only [IJ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ => ?_
    by_cases h : lhsActive ij.1 ij.2 = true
    · simp [h]
    · simp [lhsTermNat, h]
  rw [hIJ_sum] at hsum_IJ
  have hcert_r : (2670000 : ℝ) ≤
      ∑ i ∈ range 15, ∑ j ∈ range 15, (lhsTermNat i j : ℝ) := by
    exact_mod_cast lhsSum_cert
  have h267 : (267 / 100 : ℝ) * (t : ℝ) ^ 600 ≤
      (∑ i ∈ range 15, ∑ j ∈ range 15, (lhsTermNat i j : ℝ)) / 1000000 * (t : ℝ) ^ 600 := by
    apply mul_le_mul_of_nonneg_right _ ht600_nn
    linarith
  have hcard_r : (Triples.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      ((mLeftSet t).card : ℝ) * (600 * Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  rw [← htriples_eq] at hsum_IJ
  exact le_trans h267 (le_trans hsum_IJ hcard_r)

noncomputable def mRightSet (t : ℕ) : Finset ℕ :=
  (Finset.Ioo (10 * t ^ 600) (21 * t ^ 600)).filter fun m =>
    1 < m ∧ t ^ 120 < m.minFac ∧ m < m.minFac ^ 5

set_option maxRecDepth 8192 in
lemma mRightSet_upper :
    ∀ᶠ t : ℕ in atTop,
      ((mRightSet t).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
        (1105 / 100 + 175 / 10 + 75 / 10 + 62 / 10 : ℝ) * (t : ℝ) ^ 600 := by
  have hbands : ∀ᶠ t : ℕ in atTop, ∀ i ∈ range 12,
      bandMass t (rBand i) (rBand (i + 1)) ≤
        (101 / 100 : ℝ) * (((rBand (i + 1) : ℝ) - rBand i) / rBand i) := by
    rw [eventually_all_finset]
    intro i _
    exact bandMass_upper_eventual (by unfold rBand; omega) (by unfold rBand; omega)
  filter_upwards [chebyshev_window_bounds, hbands, bandMass_120_184_eventual] with
    t ⟨ht31, _, _, _, hqk_hi⟩ hbm hbm4
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  have ht600_nn : (0 : ℝ) ≤ (t : ℝ) ^ 600 := pow_nonneg htr.le 600
  have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have h21_602 : 21 * t ^ 600 < t ^ 602 := by
    have h21 : 21 < t ^ 2 := by nlinarith
    calc 21 * t ^ 600 < t ^ 2 * t ^ 600 := Nat.mul_lt_mul_of_pos_right h21 (pow_pos htpos 600)
      _ = t ^ 602 := by rw [← pow_add]
  let QR (d s : ℕ) : Finset ℕ :=
    (((21 * t ^ 600) / d).primesLE \ ((10 * t ^ 600) / d).primesLE).filter fun q => t ^ s < q
  have hmem_QR : ∀ {d s q : ℕ}, 1 ≤ d → q.Prime → t ^ s < q →
      10 * t ^ 600 < d * q → d * q < 21 * t ^ 600 → q ∈ QR d s := by
    intro d s q hd1 hqp hqs hlo hhi
    refine Finset.mem_filter.mpr ⟨mem_primesLE_sdiff.mpr ⟨?_, ?_, hqp⟩, hqs⟩
    · have h1 := Nat.div_mul_le_self (10 * t ^ 600) d
      have h2 : ((10 * t ^ 600) / d) * d < q * d := by linarith
      exact Nat.lt_of_mul_lt_mul_right h2
    · exact (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
  let B (i : ℕ) : Finset ℕ := primesUpTo (t ^ rBand (i + 1)) \ primesUpTo (t ^ rBand i)
  let B4 : Finset ℕ := primesUpTo (t ^ 184) \ primesUpTo (t ^ 120)
  let M1 : Finset ℕ := (mRightSet t).filter Nat.Prime
  let M2 : Finset ℕ := (mRightSet t).filter fun m =>
    ∃ q1 q2, q1.Prime ∧ q2.Prime ∧ t ^ 120 < q1 ∧ q1 ≤ q2 ∧ q1 * q2 = m
  let M3 : Finset ℕ := (mRightSet t).filter fun m =>
    ∃ q1 q2 q3, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧
      t ^ 120 < q1 ∧ q1 ≤ q2 ∧ q2 ≤ q3 ∧ q1 * q2 * q3 = m
  let M4 : Finset ℕ := (mRightSet t).filter fun m =>
    ∃ q1 q2 q3 q4, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ q4.Prime ∧
      t ^ 120 < q1 ∧ q1 ≤ q2 ∧ q2 ≤ q3 ∧ q3 ≤ q4 ∧ q1 * q2 * q3 * q4 = m
  have hcover : mRightSet t ⊆ M1 ∪ (M2 ∪ (M3 ∪ M4)) := by
    intro m hm
    obtain ⟨hI, hm1, hm120, hm5⟩ := Finset.mem_filter.mp hm
    rcases rough_peel hm1 hm120 hm5 with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h3⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h4⟩)))
  have hcard_split : (mRightSet t).card ≤ M1.card + M2.card + M3.card + M4.card := by
    calc (mRightSet t).card
        ≤ (M1 ∪ (M2 ∪ (M3 ∪ M4))).card := Finset.card_le_card hcover
      _ ≤ M1.card + (M2 ∪ (M3 ∪ M4)).card := Finset.card_union_le _ _
      _ ≤ M1.card + (M2.card + (M3 ∪ M4).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ M1.card + (M2.card + (M3.card + M4.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = M1.card + M2.card + M3.card + M4.card := by omega
  -- Bound M1
  have hM1_sub : M1 ⊆ QR 1 600 := by
    intro m hm
    obtain ⟨hmR, hmp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hmR).1
    have hpow : t ^ 600 < m := by omega
    exact hmem_QR (by decide) hmp hpow (by omega) (by omega)
  have hM1_bound : (M1.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      (1105 / 100 : ℝ) * (t : ℝ) ^ 600 := by
    have hc : (M1.card : ℝ) ≤ ((QR 1 600).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hM1_sub
    have h1 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 600 * Real.log (t : ℝ))
    have h2 := hqk_hi 1 600 (Nat.succ_le_succ (Nat.zero_le _)) (le_refl 1) (Nat.one_le_pow _ _ htpos)
    rw [Nat.cast_one, div_one] at h2
    exact le_trans h1 (by simpa only [Nat.cast_ofNat] using h2)
  -- Helper: find band index in range 12 for any prime in (t^120, t^312]
  have hfind_band : ∀ {q : ℕ}, q.Prime → t ^ 120 < q → q ≤ t ^ 312 →
      ∃ i ∈ range 12, q ∈ B i := by
    intro q hqp hlo hhi
    by_contra! hnone
    have hstep : ∀ k ≤ 12, q ≤ t ^ rBand 0 ∨ t ^ rBand k < q := by
      intro k hk
      induction k with
      | zero => exact Or.inr hlo
      | succ k ih =>
          rcases ih (by omega) with hle0 | hgtk
          · exact Or.inl hle0
          · by_cases hlek1 : q ≤ t ^ rBand (k + 1)
            · exfalso
              exact hnone k (Finset.mem_range.mpr (by omega))
                (mem_band_sdiff.mpr ⟨hqp, hgtk, hlek1⟩)
            · exact Or.inr (lt_of_not_ge hlek1)
    rcases hstep 12 (le_refl _) with hle0 | hgt12
    · change q ≤ t ^ 120 at hle0; omega
    · change t ^ 312 < q at hgt12; omega
  -- Bound M2
  let S2 :=
    (range 12).sigma fun i => (B i).sigma fun q1 => QR q1 (600 - rBand (i + 1))
  have hM2_card : M2.card ≤ S2.card := by
    have hsurj : ∀ m ∈ M2, ∃ x ∈ S2, x.2.1 * x.2.2 = m := by
      intro m hm
      obtain ⟨hmR, ⟨q1, q2, hp1, hp2, hq1_120, h12, hmul⟩⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hmR).1
      have hq1_312 : q1 ≤ t ^ 312 := by
        have hsq : q1 * q1 < t ^ 301 * t ^ 301 := by
          calc q1 * q1 ≤ q1 * q2 := Nat.mul_le_mul_left q1 h12
            _ = m := hmul
            _ < t ^ 602 := lt_trans hm_hi h21_602
            _ = t ^ 301 * t ^ 301 := by rw [← pow_add]
        have h301 : q1 < t ^ 301 := by
          by_contra! hge
          have := Nat.mul_le_mul hge hge
          omega
        exact le_trans h301.le (Nat.pow_le_pow_right htpos (by decide))
      obtain ⟨i, hi_r, hq1_B⟩ := hfind_band hp1 hq1_120 hq1_312
      obtain ⟨_, _, hq1_hi⟩ := mem_band_sdiff.mp hq1_B
      have hi12 : i < 12 := Finset.mem_range.mp hi_r
      have hq2_s : t ^ (600 - rBand (i + 1)) < q2 := by
        have h1 : q1 * t ^ (600 - rBand (i + 1)) ≤ t ^ 600 := by
          calc q1 * t ^ (600 - rBand (i + 1))
              ≤ t ^ rBand (i + 1) * t ^ (600 - rBand (i + 1)) := Nat.mul_le_mul_right _ hq1_hi
            _ = t ^ 600 := by rw [← pow_add, Nat.add_sub_cancel' (by unfold rBand; omega)]
        have h2 : q1 * t ^ (600 - rBand (i + 1)) < q1 * q2 := by linarith
        exact Nat.lt_of_mul_lt_mul_left h2
      have hq2_QR : q2 ∈ QR q1 (600 - rBand (i + 1)) :=
        hmem_QR hp1.pos hp2 hq2_s (hmul ▸ hm_lo) (hmul ▸ hm_hi)
      exact ⟨⟨i, ⟨q1, q2⟩⟩, Finset.mem_sigma.mpr ⟨hi_r, Finset.mem_sigma.mpr ⟨hq1_B, hq2_QR⟩⟩, hmul⟩
    have hsub : M2 ⊆ S2.image (fun x => x.2.1 * x.2.2) := by
      intro m hm
      obtain ⟨x, hx, heq⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, hx, heq⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hM2_bound : (M2.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      (175 / 10 : ℝ) * (t : ℝ) ^ 600 := by
    have hS2_eq : (S2.card : ℝ) =
        ∑ i ∈ range 12, ∑ q1 ∈ B i, ((QR q1 (600 - rBand (i + 1))).card : ℝ) := by
      simp only [S2, Finset.card_sigma, Nat.cast_sum]
    have hterm2 : ∀ i ∈ range 12,
        (∑ q1 ∈ B i, ((QR q1 (600 - rBand (i + 1))).card : ℝ)) * (600 * Real.log (t : ℝ)) ≤
          ((r2TermNat i : ℝ) / 1000000) * (t : ℝ) ^ 600 := by
      intro i hi_r
      have hi12 : i < 12 := Finset.mem_range.mp hi_r
      set s := 600 - rBand (i + 1)
      have hs1 : 1 ≤ s := by unfold s rBand; omega
      have hsr : (0 : ℝ) < s := by exact_mod_cast hs1
      have hpt : ∀ q1 ∈ B i,
          ((QR q1 s).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
            (1105 / 100 : ℝ) * ((600 : ℝ) / s) * ((t : ℝ) ^ 600 * (q1 : ℝ)⁻¹) := by
        intro q1 hq1
        obtain ⟨hp1, _, hq1_hi⟩ := mem_band_sdiff.mp hq1
        have hq1_560 : q1 ≤ t ^ 560 :=
          le_trans hq1_hi (Nat.pow_le_pow_right htpos (by unfold rBand; omega))
        have hraw := hqk_hi q1 s hs1 hp1.pos hq1_560
        have hscaled := mul_le_mul_of_nonneg_right hraw (div_nonneg (by norm_num : (0 : ℝ) ≤ 600) hsr.le)
        have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hp1.pos
        convert hscaled using 1
        · field_simp; ring
        · field_simp
      have hsum1 := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      change _ ≤ (1105 / 100 : ℝ) * ((600 : ℝ) / s) * ((t : ℝ) ^ 600 * bandMass t (rBand i) (rBand (i + 1))) at hsum1
      have hbi := hbm i hi_r
      have hsub_eq : (rBand (i + 1) : ℝ) - rBand i = 16 := by unfold rBand; push_cast; ring
      rw [hsub_eq] at hbi
      have hden_nat_pos : 0 < 100 * (600 - rBand (i + 1)) * 100 * rBand i := by
        have h1 : 1 ≤ 600 - rBand (i + 1) := hs1
        have h2 : 1 ≤ rBand i := by unfold rBand; omega
        positivity
      have hdiv_lt : 1105 * 600 * 101 * 16 * 1000000 <
          r2TermNat i * (100 * (600 - rBand (i + 1)) * 100 * rBand i) :=
        lt_succ_div_mul hden_nat_pos
      have hdiv_r : (1105 * 600 * 101 * 16 * 1000000 : ℝ) ≤
          (r2TermNat i : ℝ) * ((100 : ℝ) * s * 100 * (rBand i : ℝ)) := by
        exact_mod_cast hdiv_lt.le
      have hu_pos : (0 : ℝ) < rBand i := by unfold rBand; positivity
      have hpos_den : (0 : ℝ) < 100 * (s : ℝ) * 100 * (rBand i : ℝ) := by positivity
      have hstep1 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) * ((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) ≤
          (r2TermNat i : ℝ) / 1000000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
        rw [show (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) * 1000000 =
            (1105 * 600 * 101 * 16 * 1000000 : ℝ) / (100 * (s : ℝ) * 100 * (rBand i : ℝ))
            by field_simp]
        exact (div_le_iff₀ hpos_den).mpr hdiv_r
      have hstep2 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
            ((t : ℝ) ^ 600 * bandMass t (rBand i) (rBand (i + 1))) ≤
          ((r2TermNat i : ℝ) / 1000000) * (t : ℝ) ^ 600 := by
        have hc1 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((t : ℝ) ^ 600 * bandMass t (rBand i) (rBand (i + 1))) ≤
            (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((t : ℝ) ^ 600 * ((101 / 100 : ℝ) * (16 / (rBand i : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbi ht600_nn) (by positivity)
        have hc2 := mul_le_mul_of_nonneg_right hstep1 ht600_nn
        linarith
      exact le_trans hsum1 hstep2
    have hsum_all := Finset.sum_le_sum hterm2
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← hS2_eq] at hsum_all
    have hcert_r : (∑ i ∈ range 12, (r2TermNat i : ℝ)) ≤ 17500000 := by
      exact_mod_cast r2Sum_cert
    have hcard_r : (M2.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
        (S2.card : ℝ) * (600 * Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM2_card) (by positivity)
    refine le_trans hcard_r (le_trans hsum_all ?_)
    apply mul_le_mul_of_nonneg_right _ ht600_nn
    linarith
  -- Bound M3
  let IJ3 : Finset (ℕ × ℕ) :=
    ((range 12) ×ˢ (range 12)).filter fun p => r3Active p.1 p.2 = true
  let S3 :=
    IJ3.sigma fun ij =>
      ((B ij.1) ×ˢ (B ij.2)).sigma fun q12 =>
        QR (q12.1 * q12.2) (max (rBand ij.2) (600 - rBand (ij.1 + 1) - rBand (ij.2 + 1)))
  have hM3_card : M3.card ≤ S3.card := by
    have hsurj : ∀ m ∈ M3, ∃ x ∈ S3, x.2.1.1 * x.2.1.2 * x.2.2 = m := by
      intro m hm
      obtain ⟨hmR, ⟨q1, q2, q3, hp1, hp2, hp3, hq1_120, h12, h23, hmul⟩⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hmR).1
      have hq1_201 : q1 < t ^ 201 := by
        by_contra! hge
        have hcube : t ^ 603 ≤ q1 * q2 * q3 := by
          calc t ^ 603 = t ^ 201 * t ^ 201 * t ^ 201 := by rw [← pow_add, ← pow_add]
            _ ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hge (le_trans hge h12))
                (le_trans hge (le_trans h12 h23))
        have h602_603 : t ^ 602 ≤ t ^ 603 := Nat.pow_le_pow_right htpos (by decide)
        linarith [lt_trans hm_hi h21_602]
      have hq2_241 : q2 < t ^ 241 := by
        by_contra! hge
        have hprod : t ^ 602 ≤ q1 * q2 * q3 := by
          calc t ^ 602 = t ^ 120 * t ^ 241 * t ^ 241 := by rw [← pow_add, ← pow_add]
            _ ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_120.le hge) (le_trans hge h23)
        linarith [lt_trans hm_hi h21_602]
      obtain ⟨i, hi_r, hq1_B⟩ := hfind_band hp1 hq1_120
        (le_trans hq1_201.le (Nat.pow_le_pow_right htpos (by decide)))
      obtain ⟨j, hj_r, hq2_B⟩ := hfind_band hp2 (lt_of_lt_of_le hq1_120 h12)
        (le_trans hq2_241.le (Nat.pow_le_pow_right htpos (by decide)))
      obtain ⟨_, hq1_lo, hq1_hi⟩ := mem_band_sdiff.mp hq1_B
      obtain ⟨_, hq2_lo, hq2_hi⟩ := mem_band_sdiff.mp hq2_B
      have hij_le : i ≤ j := by
        by_contra! hgt
        have : t ^ rBand (j + 1) ≤ t ^ rBand i :=
          Nat.pow_le_pow_right htpos (by unfold rBand; omega)
        omega
      have hu1_201 : rBand i < 201 := by
        by_contra! hge
        have : t ^ 201 ≤ t ^ rBand i := Nat.pow_le_pow_right htpos hge
        omega
      have hu12_602 : rBand i + 2 * rBand j < 602 := by
        by_contra! hge
        have hpow : t ^ 602 ≤ q1 * q2 * q3 := by
          calc t ^ 602 ≤ t ^ (rBand i + 2 * rBand j) := Nat.pow_le_pow_right htpos hge
            _ = t ^ rBand i * t ^ rBand j * t ^ rBand j := by
                rw [show rBand i + 2 * rBand j = rBand i + rBand j + rBand j by omega,
                  pow_add, pow_add]
            _ ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_lo.le hq2_lo.le)
                (le_trans hq2_lo.le h23)
        linarith [lt_trans hm_hi h21_602]
      have hact : r3Active i j = true := by
        simp [r3Active, hij_le, hu1_201, hu12_602]
      set s := max (rBand j) (600 - rBand (i + 1) - rBand (j + 1))
      have hq3_s : t ^ s < q3 := by
        dsimp only [s]
        rcases max_choice (rBand j) (600 - rBand (i + 1) - rBand (j + 1)) with hs1 | hs2
        · rw [hs1]; exact lt_of_lt_of_le hq2_lo h23
        · rw [hs2]
          have hv_sum : rBand (i + 1) + rBand (j + 1) ≤ 600 := by unfold rBand at *; omega
          have h1 : (q1 * q2) * t ^ (600 - rBand (i + 1) - rBand (j + 1)) ≤ t ^ 600 := by
            calc (q1 * q2) * t ^ (600 - rBand (i + 1) - rBand (j + 1))
                ≤ (t ^ rBand (i + 1) * t ^ rBand (j + 1)) *
                    t ^ (600 - rBand (i + 1) - rBand (j + 1)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hq1_hi hq2_hi) (le_refl _)
              _ = t ^ 600 := by
                  rw [← pow_add, ← pow_add]
                  congr 1; omega
          have h2 : (q1 * q2) * t ^ (600 - rBand (i + 1) - rBand (j + 1)) < (q1 * q2) * q3 := by
            linarith
          exact Nat.lt_of_mul_lt_mul_left h2
      have hq3_QR : q3 ∈ QR (q1 * q2) s :=
        hmem_QR (Nat.mul_pos hp1.pos hp2.pos) hp3 hq3_s (hmul ▸ hm_lo) (hmul ▸ hm_hi)
      exact ⟨⟨⟨i, j⟩, ⟨⟨q1, q2⟩, q3⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi_r, hj_r⟩, hact⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hq1_B, hq2_B⟩, hq3_QR⟩⟩,
        hmul⟩
    have hsub : M3 ⊆ S3.image (fun x => x.2.1.1 * x.2.1.2 * x.2.2) := by
      intro m hm
      obtain ⟨x, hx, heq⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, hx, heq⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hM3_bound : (M3.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      (75 / 10 : ℝ) * (t : ℝ) ^ 600 := by
    have hS3_eq : (S3.card : ℝ) =
        ∑ ij ∈ IJ3, ∑ q12 ∈ (B ij.1) ×ˢ (B ij.2),
          ((QR (q12.1 * q12.2) (max (rBand ij.2) (600 - rBand (ij.1 + 1) - rBand (ij.2 + 1)))).card : ℝ) := by
      simp only [S3, Finset.card_sigma, Nat.cast_sum]
    have hterm3 : ∀ ij ∈ IJ3,
        (∑ q12 ∈ (B ij.1) ×ˢ (B ij.2),
          ((QR (q12.1 * q12.2) (max (rBand ij.2) (600 - rBand (ij.1 + 1) - rBand (ij.2 + 1)))).card : ℝ)) *
          (600 * Real.log (t : ℝ)) ≤
          ((r3TermNat ij.1 ij.2 : ℝ) / 1000000) * (t : ℝ) ^ 600 := by
      rintro ⟨i, j⟩ hij
      obtain ⟨hij_prod, hact⟩ := Finset.mem_filter.mp hij
      obtain ⟨hi_r, hj_r⟩ := Finset.mem_product.mp hij_prod
      have hact' : i ≤ j ∧ rBand i < 201 ∧ rBand i + 2 * rBand j < 602 := by
        simpa [r3Active] using hact
      set s := max (rBand j) (600 - rBand (i + 1) - rBand (j + 1))
      have hs1 : 1 ≤ s := le_trans (by unfold rBand; omega : 1 ≤ rBand j) (le_max_left _ _)
      have hsr : (0 : ℝ) < s := by exact_mod_cast hs1
      have hpt : ∀ q12 ∈ (B i) ×ˢ (B j),
          ((QR (q12.1 * q12.2) s).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
            (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((t : ℝ) ^ 600 * ((q12.1 : ℝ)⁻¹ * (q12.2 : ℝ)⁻¹)) := by
        rintro ⟨q1, q2⟩ hq12
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
        obtain ⟨hp1, _, hq1_hi⟩ := mem_band_sdiff.mp hq1
        obtain ⟨hp2, _, hq2_hi⟩ := mem_band_sdiff.mp hq2
        have hd560 : q1 * q2 ≤ t ^ 560 := by
          calc q1 * q2 ≤ t ^ rBand (i + 1) * t ^ rBand (j + 1) := Nat.mul_le_mul hq1_hi hq2_hi
            _ = t ^ (rBand (i + 1) + rBand (j + 1)) := by rw [← pow_add]
            _ ≤ t ^ 560 := Nat.pow_le_pow_right htpos (by unfold rBand at *; omega)
        have hraw := hqk_hi (q1 * q2) s hs1 (Nat.mul_pos hp1.pos hp2.pos) hd560
        have hscaled := mul_le_mul_of_nonneg_right hraw (div_nonneg (by norm_num : (0 : ℝ) ≤ 600) hsr.le)
        have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hp1.pos
        have hq2r : (0 : ℝ) < q2 := by exact_mod_cast hp2.pos
        convert hscaled using 1
        · field_simp; ring
        · push_cast; field_simp
      have hsum1 := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hprod_sum : (∑ q12 ∈ (B i) ×ˢ (B j), (q12.1 : ℝ)⁻¹ * (q12.2 : ℝ)⁻¹) =
          bandMass t (rBand i) (rBand (i + 1)) * bandMass t (rBand j) (rBand (j + 1)) := by
        unfold bandMass
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.mul_sum]
      rw [hprod_sum] at hsum1
      have hbi := hbm i hi_r
      have hbj := hbm j hj_r
      have hbi_sub : (rBand (i + 1) : ℝ) - rBand i = 16 := by unfold rBand; push_cast; ring
      have hbj_sub : (rBand (j + 1) : ℝ) - rBand j = 16 := by unfold rBand; push_cast; ring
      rw [hbi_sub] at hbi
      rw [hbj_sub] at hbj
      have hbm_nonneg : ∀ k, 0 ≤ bandMass t (rBand k) (rBand (k + 1)) := by
        intro k; unfold bandMass; exact Finset.sum_nonneg fun _ _ => by positivity
      have hbm_prod :
          bandMass t (rBand i) (rBand (i + 1)) * bandMass t (rBand j) (rBand (j + 1)) ≤
            ((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) *
              ((101 / 100 : ℝ) * (16 / (rBand j : ℝ))) :=
        mul_le_mul hbi hbj (hbm_nonneg j) (by unfold rBand; positivity)
      have hden3_pos : 0 < 100 * s * 100 * rBand i * 100 * rBand j := by
        have : 1 ≤ rBand i := by unfold rBand; omega
        have : 1 ≤ rBand j := by unfold rBand; omega
        positivity
      have hdiv_lt : 1105 * 600 * 101 * 101 * 16 * 16 * 1000000 <
          ((1105 * 600 * 101 * 101 * 16 * 16 * 1000000) /
            (100 * s * 100 * rBand i * 100 * rBand j) + 1) *
            (100 * s * 100 * rBand i * 100 * rBand j) :=
        lt_succ_div_mul hden3_pos
      have hterm_eq : r3TermNat i j =
          (1105 * 600 * 101 * 101 * 16 * 16 * 1000000) /
            (100 * s * 100 * rBand i * 100 * rBand j) + 1 := by
        simp [r3TermNat, hact, s]
      rw [← hterm_eq] at hdiv_lt
      have hdiv_r : (1105 * 600 * 101 * 101 * 16 * 16 * 1000000 : ℝ) ≤
          (r3TermNat i j : ℝ) * ((100 : ℝ) * s * 100 * (rBand i : ℝ) * 100 * (rBand j : ℝ)) := by
        exact_mod_cast hdiv_lt.le
      have hu1_pos : (0 : ℝ) < rBand i := by unfold rBand; positivity
      have hu2_pos : (0 : ℝ) < rBand j := by unfold rBand; positivity
      have hpos_den : (0 : ℝ) < 100 * (s : ℝ) * 100 * (rBand i : ℝ) * 100 * (rBand j : ℝ) := by
        positivity
      have hstep1 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
            (((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) *
              ((101 / 100 : ℝ) * (16 / (rBand j : ℝ)))) ≤
          (r3TermNat i j : ℝ) / 1000000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
        rw [show (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              (((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) *
                ((101 / 100 : ℝ) * (16 / (rBand j : ℝ)))) * 1000000 =
            (1105 * 600 * 101 * 101 * 16 * 16 * 1000000 : ℝ) /
              (100 * (s : ℝ) * 100 * (rBand i : ℝ) * 100 * (rBand j : ℝ)) by field_simp]
        exact (div_le_iff₀ hpos_den).mpr hdiv_r
      have hstep2 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
            ((t : ℝ) ^ 600 *
              (bandMass t (rBand i) (rBand (i + 1)) * bandMass t (rBand j) (rBand (j + 1)))) ≤
          ((r3TermNat i j : ℝ) / 1000000) * (t : ℝ) ^ 600 := by
        have hc1 : (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((t : ℝ) ^ 600 *
                (bandMass t (rBand i) (rBand (i + 1)) * bandMass t (rBand j) (rBand (j + 1)))) ≤
            (1105 / 100 : ℝ) * ((600 : ℝ) / s) *
              ((t : ℝ) ^ 600 *
                (((101 / 100 : ℝ) * (16 / (rBand i : ℝ))) *
                  ((101 / 100 : ℝ) * (16 / (rBand j : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm_prod ht600_nn) (by positivity)
        have hc2 := mul_le_mul_of_nonneg_right hstep1 ht600_nn
        linarith
      exact le_trans hsum1 hstep2
    have hsum_all := Finset.sum_le_sum hterm3
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← hS3_eq] at hsum_all
    have hIJ3_sum : (∑ ij ∈ IJ3, (r3TermNat ij.1 ij.2 : ℝ)) =
        ∑ i ∈ range 12, ∑ j ∈ range 12, (r3TermNat i j : ℝ) := by
      rw [← Finset.sum_product']
      simp only [IJ3, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ => ?_
      by_cases h : r3Active ij.1 ij.2 = true
      · simp [h]
      · simp [r3TermNat, h]
    rw [hIJ3_sum] at hsum_all
    have hcert_r : (∑ i ∈ range 12, ∑ j ∈ range 12, (r3TermNat i j : ℝ)) ≤ 7500000 := by
      exact_mod_cast r3Sum_cert
    have hcard_r : (M3.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
        (S3.card : ℝ) * (600 * Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM3_card) (by positivity)
    refine le_trans hcard_r (le_trans hsum_all ?_)
    apply mul_le_mul_of_nonneg_right _ ht600_nn
    linarith
  -- Bound M4
  let S4 :=
    ((B4 ×ˢ B4) ×ˢ B4).sigma fun q123 =>
      QR (q123.1.1 * q123.1.2 * q123.2) 120
  have hM4_card : M4.card ≤ S4.card := by
    have hsurj : ∀ m ∈ M4, ∃ x ∈ S4, x.1.1.1 * x.1.1.2 * x.1.2 * x.2 = m := by
      intro m hm
      obtain ⟨hmR, ⟨q1, q2, q3, q4, hp1, hp2, hp3, hp4, hq1_120, h12, h23, h34, hmul⟩⟩ :=
        Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hmR).1
      have hq3_184 : q3 ≤ t ^ 184 := by
        have h181 : q3 < t ^ 181 := by
          by_contra! hge
          have hprod : t ^ 602 ≤ q1 * q2 * q3 * q4 := by
            calc t ^ 602 = t ^ 120 * t ^ 120 * t ^ 181 * t ^ 181 := by
                  rw [← pow_add, ← pow_add, ← pow_add]
              _ ≤ q1 * q2 * q3 * q4 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_120.le
                  (le_trans hq1_120.le h12)) hge) (le_trans hge h34)
          linarith [lt_trans hm_hi h21_602]
        exact le_trans h181.le (Nat.pow_le_pow_right htpos (by decide))
      have hq1_B4 : q1 ∈ B4 :=
        mem_band_sdiff.mpr ⟨hp1, hq1_120, le_trans (le_trans h12 h23) hq3_184⟩
      have hq2_B4 : q2 ∈ B4 :=
        mem_band_sdiff.mpr ⟨hp2, lt_of_lt_of_le hq1_120 h12, le_trans h23 hq3_184⟩
      have hq3_B4 : q3 ∈ B4 :=
        mem_band_sdiff.mpr ⟨hp3, lt_of_lt_of_le hq1_120 (le_trans h12 h23), hq3_184⟩
      have hq4_QR : q4 ∈ QR (q1 * q2 * q3) 120 :=
        hmem_QR (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4
          (lt_of_lt_of_le hq1_120 (le_trans h12 (le_trans h23 h34)))
          (hmul ▸ hm_lo) (hmul ▸ hm_hi)
      exact ⟨⟨((q1, q2), q3), q4⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq1_B4, hq2_B4⟩, hq3_B4⟩,
          hq4_QR⟩,
        hmul⟩
    have hsub : M4 ⊆ S4.image (fun x => x.1.1.1 * x.1.1.2 * x.1.2 * x.2) := by
      intro m hm
      obtain ⟨x, hx, heq⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, hx, heq⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hM4_bound : (M4.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      (62 / 10 : ℝ) * (t : ℝ) ^ 600 := by
    have hS4_eq : (S4.card : ℝ) =
        ∑ q123 ∈ (B4 ×ˢ B4) ×ˢ B4,
          ((QR (q123.1.1 * q123.1.2 * q123.2) 120).card : ℝ) := by
      simp only [S4, Finset.card_sigma, Nat.cast_sum]
    have hpt : ∀ q123 ∈ (B4 ×ˢ B4) ×ˢ B4,
        ((QR (q123.1.1 * q123.1.2 * q123.2) 120).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
          (1105 / 100 : ℝ) * (5 : ℝ) *
            ((t : ℝ) ^ 600 * ((q123.1.1 : ℝ)⁻¹ * (q123.1.2 : ℝ)⁻¹ * (q123.2 : ℝ)⁻¹)) := by
      rintro ⟨⟨q1, q2⟩, q3⟩ hq123
      obtain ⟨hq12, hq3⟩ := Finset.mem_product.mp hq123
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
      obtain ⟨hp1, _, hq1_hi⟩ := mem_band_sdiff.mp hq1
      obtain ⟨hp2, _, hq2_hi⟩ := mem_band_sdiff.mp hq2
      obtain ⟨hp3, _, hq3_hi⟩ := mem_band_sdiff.mp hq3
      have hd560 : q1 * q2 * q3 ≤ t ^ 560 := by
        calc q1 * q2 * q3 ≤ t ^ 184 * t ^ 184 * t ^ 184 :=
              Nat.mul_le_mul (Nat.mul_le_mul hq1_hi hq2_hi) hq3_hi
          _ = t ^ 552 := by rw [← pow_add, ← pow_add]
          _ ≤ t ^ 560 := Nat.pow_le_pow_right htpos (by decide)
      have hraw := hqk_hi (q1 * q2 * q3) 120 (by decide)
        (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hd560
      have hscaled := mul_le_mul_of_nonneg_right hraw (by norm_num : (0 : ℝ) ≤ 5)
      have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hp1.pos
      have hq2r : (0 : ℝ) < q2 := by exact_mod_cast hp2.pos
      have hq3r : (0 : ℝ) < q3 := by exact_mod_cast hp3.pos
      convert hscaled using 1
      · push_cast; ring
      · push_cast; field_simp
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← hS4_eq] at hsum1
    have hcube_sum :
        (∑ q123 ∈ (B4 ×ˢ B4) ×ˢ B4,
          (q123.1.1 : ℝ)⁻¹ * (q123.1.2 : ℝ)⁻¹ * (q123.2 : ℝ)⁻¹) =
        (bandMass t 120 184) ^ 3 := by
      have hbm_def : bandMass t 120 184 = ∑ q ∈ B4, (q : ℝ)⁻¹ := rfl
      have h2 : (∑ q12 ∈ B4 ×ˢ B4, (q12.1 : ℝ)⁻¹ * (q12.2 : ℝ)⁻¹) =
          (∑ q ∈ B4, (q : ℝ)⁻¹) * (∑ q ∈ B4, (q : ℝ)⁻¹) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.mul_sum]
      rw [hbm_def, Finset.sum_product]
      calc (∑ x ∈ B4 ×ˢ B4, ∑ y ∈ B4, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ * (y : ℝ)⁻¹)
          = ∑ x ∈ B4 ×ˢ B4, ((x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) * (∑ y ∈ B4, (y : ℝ)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ x ∈ B4 ×ˢ B4, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) * (∑ y ∈ B4, (y : ℝ)⁻¹) :=
            (Finset.sum_mul _ _ _).symm
        _ = ((∑ q ∈ B4, (q : ℝ)⁻¹) * (∑ q ∈ B4, (q : ℝ)⁻¹)) * (∑ y ∈ B4, (y : ℝ)⁻¹) := by
            rw [h2]
        _ = (∑ q ∈ B4, (q : ℝ)⁻¹) ^ 3 := by ring
    rw [hcube_sum] at hsum1
    have hbm4_nn : 0 ≤ bandMass t 120 184 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hpow3 : (bandMass t 120 184) ^ 3 ≤ (48 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hbm4_nn hbm4 3
    have hcard_r : (M4.card : ℝ) * (600 * Real.log (t : ℝ)) ≤
        (S4.card : ℝ) * (600 * Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM4_card) (by positivity)
    refine le_trans hcard_r (le_trans hsum1 ?_)
    have hc : (1105 / 100 : ℝ) * 5 * ((t : ℝ) ^ 600 * (bandMass t 120 184) ^ 3) ≤
        (1105 / 100 : ℝ) * 5 * ((t : ℝ) ^ 600 * (48 / 100 : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow3 ht600_nn) (by norm_num)
    have hnum : (1105 / 100 : ℝ) * 5 * (48 / 100 : ℝ) ^ 3 ≤ 62 / 10 := by norm_num
    have hc2 := mul_le_mul_of_nonneg_right hnum ht600_nn
    linarith
  -- Combine M1, M2, M3, M4
  have hsplit_r : ((mRightSet t).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
      (M1.card : ℝ) * (600 * Real.log (t : ℝ)) +
      (M2.card : ℝ) * (600 * Real.log (t : ℝ)) +
      (M3.card : ℝ) * (600 * Real.log (t : ℝ)) +
      (M4.card : ℝ) * (600 * Real.log (t : ℝ)) := by
    have hc : ((mRightSet t).card : ℝ) ≤
        (M1.card : ℝ) + (M2.card : ℝ) + (M3.card : ℝ) + (M4.card : ℝ) := by
      exact_mod_cast hcard_split
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 600 * Real.log (t : ℝ))
    linarith
  linarith

end ClassicalCounting

noncomputable def cutS (n : ℕ) : Finset ℕ :=
  {x6 ∈ Finset.range n |
    Nat.Prime x6 ∧ n < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * n ∧
    (1 : ℕ) < n - x6 ∧ n < (n - x6).minFac ^ (5 : ℕ)}

noncomputable def cutT (n : ℕ) : Finset ℕ :=
  {x6 ∈ cutS n |
    have x7 : ℕ := n - x6;
    have x8 : ℕ := x7.minFac;
    have x9 : ℕ := (x7 / x8).minFac;
    have x10 : ℕ := x7 / x8 / x9;
    Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧
    x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7}

def evenWindow (t : ℕ) : Finset ℕ :=
  (Finset.Icc (30 * t ^ 600) (31 * t ^ 600)).filter Even

set_option maxRecDepth 8192 in
theorem refutation :
    ¬ (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 →
      have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) =>
        {x6 ∈ Finset.range x5 | Nat.Prime x6 ∧ x5 < (3 : ℕ) * x6 ∧
          (3 : ℕ) * x6 < (2 : ℕ) * x5 ∧ (1 : ℕ) < x5 - x6 ∧ x5 < (x5 - x6).minFac ^ (5 : ℕ)};
      ↑{x6 ∈ x5 x2 |
          have x7 : ℕ := x2 - x6;
          have x8 : ℕ := x7.minFac;
          have x9 : ℕ := (x7 / x8).minFac;
          have x10 : ℕ := x7 / x8 / x9;
          Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧
          x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7}.card ≤
        (1 / 20 : ℝ) * ↑(x5 x2).card) := by
  rintro ⟨x1, hcut⟩
  obtain ⟨t, ht_all⟩ :=
    eventually_atTop.mp (eventually_ge_atTop x1 |>.and
      (chebyshev_window_bounds.and (mLeftSet_lower.and mRightSet_upper)))
  obtain ⟨ht_ge, ⟨ht31, hp_lo, hp_hi, _, _⟩, hmL_lo, hmR_hi⟩ := ht_all t (le_refl t)
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  have ht600_pos : (0 : ℝ) < (t : ℝ) ^ 600 := pow_pos htr 600
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hx1_win : ∀ n ∈ evenWindow t, x1 ≤ n ∧ Even n := by
    intro n hn
    obtain ⟨hn_Icc, hn_ev⟩ := Finset.mem_filter.mp hn
    have hn_lo := (Finset.mem_Icc.mp hn_Icc).1
    have ht_pow : t ≤ t ^ 600 := Nat.le_self_pow (Nat.succ_ne_zero _) t
    exact ⟨by omega, hn_ev⟩
  have hsum_cut :
      20 * (∑ n ∈ evenWindow t, ((cutT n).card : ℝ)) ≤
        ∑ n ∈ evenWindow t, ((cutS n).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn_x1, hn_ev⟩ := hx1_win n hn
    have hn_cut : ((cutT n).card : ℝ) ≤ (1 / 20 : ℝ) * ((cutS n).card : ℝ) :=
      hcut n hn_x1 hn_ev
    linarith
  -- Fiber lower bound for sum of cutT
  classical
  let PL (m : ℕ) : Finset ℕ := (31 * t ^ 600 - m).primesLE \ (30 * t ^ 600 - m).primesLE
  have hfiber_L :
      (∑ m ∈ mLeftSet t, (PL m).card) ≤ ∑ n ∈ evenWindow t, (cutT n).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x : Σ _ : ℕ, ℕ => (⟨x.2 + x.1, x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · rintro ⟨m, p⟩ hx
      rw [Finset.mem_coe] at hx
      obtain ⟨hm, hp⟩ := Finset.mem_sigma.mp hx
      dsimp only at hm hp
      obtain ⟨hm_Icc, ⟨q1, q2, q3, hp1, hp2, hp3, hq1_121, h12, h23, hmul⟩⟩ :=
        Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_Icc
      obtain ⟨hp_lo_m, hp_hi_m, hpp⟩ := mem_primesLE_sdiff.mp hp
      have h1_600 : 1 ≤ t ^ 600 := Nat.one_le_pow _ _ htpos
      have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
      have ht_121 : 2 < t ^ 121 := by
        calc 2 < 31 := by decide
          _ ≤ t := ht31
          _ ≤ t ^ 121 := Nat.le_self_pow (by decide) t
      have hm_odd : Odd m := by
        rw [← hmul]
        exact ((hp1.odd_of_ne_two (by omega)).mul (hp2.odd_of_ne_two (by omega))).mul
          (hp3.odd_of_ne_two (by omega))
      have hn_mem : p + m ∈ evenWindow t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_odd.add_odd hm_odd⟩
      obtain ⟨hmf1, hmf2, hmf3⟩ := minFac_triple hp1 hp2 hp3 h12.le h23.le
      have hrough5 : p + m < m.minFac ^ 5 := by
        rw [← hmul, hmf1]
        have hpow5 : (t ^ 121) ^ 5 < q1 ^ 5 := Nat.pow_lt_pow_left hq1_121 (by decide)
        have h31_pow : 31 * t ^ 600 < (t ^ 121) ^ 5 := by
          have ht5 : 31 < t ^ 5 := by
            calc 31 < 31 ^ 5 := by decide
              _ ≤ t ^ 5 := Nat.pow_le_pow_left ht31 5
          calc 31 * t ^ 600 < t ^ 5 * t ^ 600 :=
                Nat.mul_lt_mul_of_pos_right ht5 (pow_pos htpos 600)
            _ = t ^ 605 := by rw [← pow_add]
            _ = (t ^ 121) ^ 5 := by rw [← pow_mul]
        omega
      have hp_S : p ∈ cutS (p + m) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact ⟨hpp, by omega, by omega, by omega, hrough5⟩
      have hp_T : p ∈ cutT (p + m) := by
        refine Finset.mem_filter.mpr ⟨hp_S, ?_⟩
        dsimp only
        simp only [Nat.add_sub_cancel_left]
        rw [← hmul]
        rw [hmf1, hmf2, hmf3]
        exact ⟨hp1, hp2, hp3, h12, h23, rfl⟩
      exact Finset.mem_sigma.mpr ⟨hn_mem, hp_T⟩
    · rintro ⟨m1, p1⟩ _ ⟨m2, p2⟩ _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      dsimp only at h1 h2
      subst h2
      have hm_eq : m1 = m2 := by omega
      subst hm_eq
      rfl
  -- Fiber upper bound for sum of cutS
  let PR (m : ℕ) : Finset ℕ := (31 * t ^ 600 - m).primesLE \ (30 * t ^ 600 - m - 1).primesLE
  have hfiber_R :
      (∑ n ∈ evenWindow t, (cutS n).card) ≤ ∑ m ∈ mRightSet t, (PR m).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x : Σ _ : ℕ, ℕ => (⟨x.1 - x.2, x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · rintro ⟨n, p⟩ hx
      rw [Finset.mem_coe] at hx
      obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hx
      dsimp only at hn hp
      obtain ⟨hn_Icc, _⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc
      obtain ⟨hp_lt, hpp, hn_3p, h3p_2n, hm1, hm5⟩ := Finset.mem_filter.mp hp
      have hp_lt_n : p < n := Finset.mem_range.mp hp_lt
      set m := n - p
      have hm_lo : 10 * t ^ 600 < m := by omega
      have hm_hi : m < 21 * t ^ 600 := by omega
      have hm_120 : t ^ 120 < m.minFac := by
        by_contra! hle
        have hpow : m.minFac ^ 5 ≤ t ^ 600 := by
          calc m.minFac ^ 5 ≤ (t ^ 120) ^ 5 := Nat.pow_le_pow_left hle 5
            _ = t ^ 600 := by rw [← pow_mul]
        omega
      have hm_mem : m ∈ mRightSet t :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hm_lo, hm_hi⟩, hm1, hm_120, by omega⟩
      have h1_600 : 1 ≤ t ^ 600 := Nat.one_le_pow _ _ htpos
      have hp_mem : p ∈ PR m :=
        mem_primesLE_sdiff.mpr ⟨by omega, by omega, hpp⟩
      exact Finset.mem_sigma.mpr ⟨hm_mem, hp_mem⟩
    · rintro ⟨n1, p1⟩ hx ⟨n2, p2⟩ hy heq
      rw [Finset.mem_coe] at hx hy
      have hp1_lt : p1 < n1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      have hp2_lt : p2 < n2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).1
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      dsimp only at h1 h2
      subst h2
      have hn_eq : n1 = n2 := by omega
      subst hn_eq
      rfl
  -- Combine lower and upper bounds
  have hlog600_nn : (0 : ℝ) ≤ 600 * Real.log (t : ℝ) := mul_nonneg (by norm_num) hlogt_pos.le
  have hT_lower :
      ((267 / 100 : ℝ) * (97 / 100 : ℝ) * (600 / 601 : ℝ)) * ((t : ℝ) ^ 600) ^ 2 ≤
        (∑ n ∈ evenWindow t, ((cutT n).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2 := by
    have hpt : ∀ m ∈ mLeftSet t,
        (97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600 ≤
          ((PL m).card : ℝ) * (600 * Real.log (t : ℝ)) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hraw := hp_lo m hm_lo hm_hi
      have hscaled := mul_le_mul_of_nonneg_right hraw (by norm_num : (0 : ℝ) ≤ 600 / 601)
      linarith
    have hsum : ((mLeftSet t).card : ℝ) * ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600) ≤
        (∑ m ∈ mLeftSet t, ((PL m).card : ℝ)) * (600 * Real.log (t : ℝ)) := by
      calc ((mLeftSet t).card : ℝ) * ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600)
          = ∑ _m ∈ mLeftSet t, ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ mLeftSet t, ((PL m).card : ℝ) * (600 * Real.log (t : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (∑ m ∈ mLeftSet t, ((PL m).card : ℝ)) * (600 * Real.log (t : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
    have hfib_r : (∑ m ∈ mLeftSet t, ((PL m).card : ℝ)) ≤
        ∑ n ∈ evenWindow t, ((cutT n).card : ℝ) := by
      exact_mod_cast hfiber_L
    calc ((267 / 100 : ℝ) * (97 / 100 : ℝ) * (600 / 601 : ℝ)) * ((t : ℝ) ^ 600) ^ 2
        = ((267 / 100 : ℝ) * (t : ℝ) ^ 600) *
            ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600) := by ring
      _ ≤ (((mLeftSet t).card : ℝ) * (600 * Real.log (t : ℝ))) *
            ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600) :=
          mul_le_mul_of_nonneg_right hmL_lo (mul_nonneg (by norm_num) ht600_pos.le)
      _ = (((mLeftSet t).card : ℝ) * ((97 / 100 : ℝ) * (600 / 601 : ℝ) * (t : ℝ) ^ 600)) *
            (600 * Real.log (t : ℝ)) := by ring
      _ ≤ ((∑ m ∈ mLeftSet t, ((PL m).card : ℝ)) * (600 * Real.log (t : ℝ))) *
            (600 * Real.log (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum hlog600_nn
      _ = (∑ m ∈ mLeftSet t, ((PL m).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2 := by ring
      _ ≤ (∑ n ∈ evenWindow t, ((cutT n).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hfib_r (sq_nonneg _)
  have hS_upper :
      (∑ n ∈ evenWindow t, ((cutS n).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2 ≤
        ((1105 / 100 + 175 / 10 + 75 / 10 + 62 / 10 : ℝ) * (103 / 100 : ℝ)) *
          ((t : ℝ) ^ 600) ^ 2 := by
    have hpt : ∀ m ∈ mRightSet t,
        ((PR m).card : ℝ) * (600 * Real.log (t : ℝ)) ≤
          (103 / 100 : ℝ) * (t : ℝ) ^ 600 := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
      exact hp_hi m hm_lo hm_hi
    have hsum : (∑ m ∈ mRightSet t, ((PR m).card : ℝ)) * (600 * Real.log (t : ℝ)) ≤
        ((mRightSet t).card : ℝ) * ((103 / 100 : ℝ) * (t : ℝ) ^ 600) := by
      calc (∑ m ∈ mRightSet t, ((PR m).card : ℝ)) * (600 * Real.log (t : ℝ))
          = ∑ m ∈ mRightSet t, ((PR m).card : ℝ) * (600 * Real.log (t : ℝ)) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _m ∈ mRightSet t, ((103 / 100 : ℝ) * (t : ℝ) ^ 600) :=
            Finset.sum_le_sum hpt
        _ = ((mRightSet t).card : ℝ) * ((103 / 100 : ℝ) * (t : ℝ) ^ 600) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hfib_r : (∑ n ∈ evenWindow t, ((cutS n).card : ℝ)) ≤
        ∑ m ∈ mRightSet t, ((PR m).card : ℝ) := by
      exact_mod_cast hfiber_R
    calc (∑ n ∈ evenWindow t, ((cutS n).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2
        ≤ (∑ m ∈ mRightSet t, ((PR m).card : ℝ)) * (600 * Real.log (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hfib_r (sq_nonneg _)
      _ = ((∑ m ∈ mRightSet t, ((PR m).card : ℝ)) * (600 * Real.log (t : ℝ))) *
            (600 * Real.log (t : ℝ)) := by ring
      _ ≤ (((mRightSet t).card : ℝ) * ((103 / 100 : ℝ) * (t : ℝ) ^ 600)) *
            (600 * Real.log (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum hlog600_nn
      _ = (((mRightSet t).card : ℝ) * (600 * Real.log (t : ℝ))) *
            ((103 / 100 : ℝ) * (t : ℝ) ^ 600) := by ring
      _ ≤ ((1105 / 100 + 175 / 10 + 75 / 10 + 62 / 10 : ℝ) * (t : ℝ) ^ 600) *
            ((103 / 100 : ℝ) * (t : ℝ) ^ 600) :=
          mul_le_mul_of_nonneg_right hmR_hi (mul_nonneg (by norm_num) ht600_pos.le)
      _ = ((1105 / 100 + 175 / 10 + 75 / 10 + 62 / 10 : ℝ) * (103 / 100 : ℝ)) *
            ((t : ℝ) ^ 600) ^ 2 := by ring
  have hcut_mul := mul_le_mul_of_nonneg_right hsum_cut (sq_nonneg (600 * Real.log (t : ℝ)))
  have hsq_pos : 0 < ((t : ℝ) ^ 600) ^ 2 := sq_pos_of_pos ht600_pos
  have hnum_contra :
      ((1105 / 100 + 175 / 10 + 75 / 10 + 62 / 10 : ℝ) * (103 / 100 : ℝ)) <
        20 * ((267 / 100 : ℝ) * (97 / 100 : ℝ) * (600 / 601 : ℝ)) := by norm_num
  nlinarith

end Conjectures.Cuts.Refute539ddbf98d6a0d5e7607c192_aux

theorem Conjectures.Cuts.Refute539ddbf98d6a0d5e7607c192 :
    ¬ (∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       Even x2 →         have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range x5 | Nat.Prime x6 ∧ x5 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x5 ∧ (1 : ℕ) < x5 - x6 ∧ x5 < (x5 - x6).minFac ^ (5 : ℕ)};         ↑{x6 ∈ x5 x2 |                 have x7 : ℕ := x2 - x6;                 have x8 : ℕ := x7.minFac;                 have x9 : ℕ := (x7 / x8).minFac;                 have x10 : ℕ := x7 / x8 / x9;                 Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x8 < x9 ∧ x9 < x10 ∧ x8 * x9 * x10 = x7}.card ≤           (1 / 20 : ℝ) * ↑(x5 x2).card) :=
  Conjectures.Cuts.Refute539ddbf98d6a0d5e7607c192_aux.refutation
