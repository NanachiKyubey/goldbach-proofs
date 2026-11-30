import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachLargeModPsi

private lemma log_ten_gt : (23 / 10 : ℝ) < Real.log 10 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h1 : Real.exp (23 / 100 : ℝ) < (12587 / 10000 : ℝ) := by
    have h := Real.exp_bound (x := (23 / 100 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h10 : Real.exp (23 / 10 : ℝ) = (Real.exp (23 / 100 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h10]
  calc
    (Real.exp (23 / 100 : ℝ)) ^ 10 < (12587 / 10000 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    _ < 10 := by norm_num

private lemma log_100_gt : (46 / 10 : ℝ) < Real.log 100 := by
  have h1 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1, Real.log_pow]
  push_cast
  linarith [log_ten_gt]

private lemma log_three_gt : (109 / 100 : ℝ) < Real.log 3 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h1 : Real.exp (109 / 400 : ℝ) < (1314 / 1000 : ℝ) := by
    have h := Real.exp_bound (x := (109 / 400 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h4 : Real.exp (109 / 100 : ℝ) = (Real.exp (109 / 400 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc
    (Real.exp (109 / 400 : ℝ)) ^ 4 < (1314 / 1000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    _ < 3 := by norm_num

private lemma card_Icc_modEq_le (N q a : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).card ≤ N / q + 1 := by
  have hmaps : Set.MapsTo (fun n : ℕ => n / q)
      ↑((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]))
      ↑(Finset.range (N / q + 1)) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
  have hinj : Set.InjOn (fun n : ℕ => n / q)
      ↑((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])) := by
    intro m hm n hn hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hm hn
    have hmod : Nat.mod m q = Nat.mod n q := by
      have hm1 : Nat.mod m q = Nat.mod a q := hm.2
      have hn1 : Nat.mod n q = Nat.mod a q := hn.2
      exact hm1.trans hn1.symm
    have hdiv' : m / q = n / q := hdiv
    calc
      m = q * (m / q) + Nat.mod m q := (Nat.div_add_mod m q).symm
      _ = q * (n / q) + Nat.mod n q := by rw [hdiv', hmod]
      _ = n := Nat.div_add_mod n q
  calc
    ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).card
      ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / q + 1 := Finset.card_range _

private lemma prod_div_pred_le_card_add_one :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (k : ℝ) + 1 := by
  intro k
  induction k with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro S hcard hge2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_ge2 : 2 ≤ m := hge2 m hm_mem
    have hsub : S ⊆ Finset.Icc 2 m := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨hge2 p hp, Finset.le_max' S p hp⟩
    have hm_ge_k : k + 2 ≤ m := by
      have hc := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at hc
      omega
    set S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hge2' : ∀ p ∈ S', 2 ≤ p := fun p hp => hge2 p (Finset.mem_of_mem_erase hp)
    have hih := ih S' hcard' hge2'
    have hprod_eq : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
        ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S', ((p : ℝ) / ((p : ℝ) - 1)) :=
      (Finset.mul_prod_erase S (fun p => (p : ℝ) / ((p : ℝ) - 1)) hm_mem).symm
    rw [hprod_eq]
    have hm_r : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge_k
    have hfrac : (m : ℝ) / ((m : ℝ) - 1) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hprod_nonneg : 0 ≤ ∏ p ∈ S', ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg ?_
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge2' p hp
      exact div_nonneg (by linarith) (by linarith)
    calc
      ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S', ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul hfrac hih hprod_nonneg (by positivity)
      _ = (k : ℝ) + 2 := div_mul_cancel₀ _ (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

private lemma totient_ratio_le_card_add_one (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ (q.primeFactors.card : ℝ) + 1 := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hrat : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hreal : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hcast
  have hprod_eq : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hprod_ne : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hreal
    linarith
  have hratio_eq : (q : ℝ) / (q.totient : ℝ) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hprod_eq, hreal]
    field_simp [hprod_ne]
  rw [hratio_eq]
  refine prod_div_pred_le_card_add_one q.primeFactors.card q.primeFactors rfl ?_
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).two_le

private lemma primeFactors_card_le_log (q : ℕ) (hq : 3 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 3 + 1 := by
  set S' := q.primeFactors.erase 2
  have h3pow : 3 ^ S'.card ≤ q := by
    have h1 : 3 ^ S'.card = ∏ _p ∈ S', (3 : ℕ) := by simp
    have h2 : ∏ _p ∈ S', (3 : ℕ) ≤ ∏ p ∈ S', p := by
      refine Finset.prod_le_prod ?_
      intro p hp
      have hp_mem : p ∈ q.primeFactors := Finset.mem_of_mem_erase hp
      have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem).two_le
      omega
    have h3 : ∏ p ∈ S', p ∣ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset S' q.primeFactors id (Finset.erase_subset 2 q.primeFactors)
    have h4 : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
    have h5 : ∏ p ∈ S', p ≤ q := Nat.le_of_dvd (by omega) (dvd_trans h3 h4)
    omega
  have h3pow_r : (3 : ℝ) ^ S'.card ≤ (q : ℝ) := by exact_mod_cast h3pow
  have hlog_le : (S'.card : ℝ) * Real.log 3 ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_log (by positivity) h3pow_r
    rwa [Real.log_pow] at h
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS'_le : (S'.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 3 :=
    (le_div_iff₀ hlog3_pos).mpr hlog_le
  have hcard_le : q.primeFactors.card ≤ S'.card + 1 := by
    by_cases h2 : 2 ∈ q.primeFactors
    · have heq : S'.card + 1 = q.primeFactors.card := Finset.card_erase_add_one h2
      omega
    · have heq : S' = q.primeFactors := Finset.erase_eq_of_notMem h2
      rw [heq]
      omega
  have hcard_r : (q.primeFactors.card : ℝ) ≤ (S'.card : ℝ) + 1 := by exact_mod_cast hcard_le
  linarith

end GoldbachLargeModPsi

theorem Conjectures.Cuts.Taskc80dc9ec69a12f1c3969d1de : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → √x2 ≤ ↑x3 → |∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient| ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro _ x q a hx hq _ hq_ge
  have hx_pos : 0 < x := by linarith
  have hsq_ge10 : (10 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlx_gt : (46 / 10 : ℝ) < Real.log x :=
    lt_of_lt_of_le GoldbachLargeModPsi.log_100_gt (Real.log_le_log (by norm_num) hx)
  have hlx_pos : 0 < Real.log x := by linarith
  have hlq_ge : Real.log x / 2 ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_log hsq_pos hq_ge
    rwa [Real.log_sqrt hx_pos.le] at h
  have hlq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  set S : ℝ := ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]),
    (ArithmeticFunction.vonMangoldt n : ℝ)
  set M : ℝ := x / (q.totient : ℝ)
  set B : ℝ := Real.sqrt x *
    (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi)
      + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hM_nonneg : 0 ≤ M := div_nonneg hx_pos.le htot_pos.le
  have hS_le_B : S ≤ B := by
    have hterm : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log x := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hn_le : (n : ℝ) ≤ x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
          (Nat.floor_le hx_pos.le)
      have hvm : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      exact le_trans hvm (Real.log_le_log (by exact_mod_cast hn1) hn_le)
    have hS_le_card : S ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℝ) * Real.log x := by
      calc
        S ≤ ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]), Real.log x :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_nat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])).card ≤ ⌊x⌋₊ / q + 1 :=
      GoldbachLargeModPsi.card_Icc_modEq_le ⌊x⌋₊ q a (by omega)
    have hdiv_le : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ Real.sqrt x := by
      have h1 : q * (⌊x⌋₊ / q) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ q
      have h2 : (q : ℝ) * ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x :=
        le_trans (by exact_mod_cast h1) (Nat.floor_le hx_pos.le)
      have h3 : Real.sqrt x * ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ Real.sqrt x * Real.sqrt x := by
        have hmul := mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg (⌊x⌋₊ / q))
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        linarith
      exact le_of_mul_le_mul_left h3 hsq_pos
    have hcard_r : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
        Real.sqrt x + 1 := by
      have hc : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤
          ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith
    have hS_ub : S ≤ (Real.sqrt x + 1) * Real.log x :=
      le_trans hS_le_card (mul_le_mul_of_nonneg_right hcard_r hlx_pos.le)
    have hRHS_lb : (Real.sqrt x + 1) * Real.log x ≤ B := by
      have h1 : Real.log x ^ 2 / (4 * Real.pi) ≤ Real.log (q : ℝ) * Real.log x / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : Real.log x ^ 2 ≤ 2 * Real.log (q : ℝ) * Real.log x := by nlinarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      have h2 : Real.log x * (Real.log x / (8 * Real.pi) + Real.log x / (4 * Real.pi)) ≥
          (5 / 10 : ℝ) * Real.log x := by
        have h38 : (5 / 10 : ℝ) ≤ 3 * Real.log x / (8 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have heq : Real.log x / (8 * Real.pi) + Real.log x / (4 * Real.pi) =
            3 * Real.log x / (8 * Real.pi) := by ring
        rw [heq]
        nlinarith
      have h3 : (1 / 2 : ℝ) * Real.log (q : ℝ) ≥ (1 / 4 : ℝ) * Real.log x := by linarith
      have hinner : (1 + 1 / Real.sqrt x) * Real.log x ≤
          Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi)
          + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
        have hinv : 1 / Real.sqrt x ≤ (1 / 10 : ℝ) := by
          rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
        have hsq_term : Real.log x ^ 2 / (8 * Real.pi) + Real.log x ^ 2 / (4 * Real.pi) =
            Real.log x * (Real.log x / (8 * Real.pi) + Real.log x / (4 * Real.pi)) := by ring
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hinner hsq_pos.le
      have heq_l : Real.sqrt x * ((1 + 1 / Real.sqrt x) * Real.log x) = (Real.sqrt x + 1) * Real.log x := by
        field_simp [hsq_pos.ne']
      rw [heq_l] at hmul
      exact hmul
    exact le_trans hS_ub hRHS_lb
  have hM_le_B : M ≤ B := by
    have hxq : x / (q : ℝ) ≤ Real.sqrt x := by
      rw [div_le_iff₀ hq_pos]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      nlinarith
    have hratio : (q : ℝ) / (q.totient : ℝ) ≤ Real.log (q : ℝ) / Real.log 3 + 2 := by
      have h1 := GoldbachLargeModPsi.totient_ratio_le_card_add_one q (by omega)
      have h2 := GoldbachLargeModPsi.primeFactors_card_le_log q hq
      linarith
    have hM_ub : M ≤ Real.sqrt x * (Real.log (q : ℝ) / Real.log 3 + 2) := by
      have hMeq : M = (x / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
        simp only [M]; field_simp [hq_pos.ne', htot_pos.ne']
      rw [hMeq]
      exact mul_le_mul hxq hratio (by positivity) hsq_pos.le
    have hinner : Real.log (q : ℝ) / Real.log 3 + 2 ≤
        Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi)
        + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
      have hl3 : (109 / 100 : ℝ) < Real.log 3 := GoldbachLargeModPsi.log_three_gt
      have hinv3 : 1 / Real.log 3 < (92 / 100 : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hcoeff_lq : (92 / 100 : ℝ) ≤ Real.log x / (2 * Real.pi) + 1 / 2 := by
        have h1 : (73 / 100 : ℝ) ≤ Real.log x / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      have hterm_lq : Real.log (q : ℝ) / Real.log 3 ≤
          Real.log (q : ℝ) * Real.log x / (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
        have h1 : Real.log (q : ℝ) / Real.log 3 ≤ (92 / 100 : ℝ) * Real.log (q : ℝ) := by
          rw [div_eq_mul_one_div]
          nlinarith
        have h2 : (92 / 100 : ℝ) * Real.log (q : ℝ) ≤
            (Real.log x / (2 * Real.pi) + 1 / 2) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff_lq hlq_pos.le
        have heq : (Real.log x / (2 * Real.pi) + 1 / 2) * Real.log (q : ℝ) =
            Real.log (q : ℝ) * Real.log x / (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (q : ℝ) := by
          ring
        linarith
      have hconst : (2 : ℝ) ≤ Real.log x ^ 2 / (8 * Real.pi) + (3 / 4 : ℝ) * Real.log x := by
        have hnonneg : 0 ≤ Real.log x ^ 2 / (8 * Real.pi) := by positivity
        linarith
      linarith
    exact le_trans hM_ub (mul_le_mul_of_nonneg_left hinner hsq_pos.le)
  rw [abs_le]
  constructor <;> linarith
