import Mathlib
import Conjectures.Cuts.Task265b2a5865d8b2cdaff35858
import Conjectures.QuadraticPrimes.SieveTerminalGaussian
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands

namespace Conjectures.Cuts.Task72eb96a673899806799c5c5f_aux

open scoped BigOperators ArithmeticFunction.Moebius
open Finset Filter Topology

noncomputable section

/-! ### Section 1: Elementary arithmetic, divisor, and interval-residue bounds -/

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

lemma two_pow_primeFactors_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      apply Finset.prod_le_prod
      intro p hp
      have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hn (Nat.dvd_of_mem_primeFactors hp)
      omega

lemma six_pow_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    (6 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) ^ 3 := by
  have h2 : (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast two_pow_primeFactors_le_card_divisors hn
  calc (6 : ℝ) ^ n.primeFactors.card ≤ ((2 : ℝ) ^ 3) ^ n.primeFactors.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2 : ℝ) ^ n.primeFactors.card) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (n.divisors.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3

lemma sum_div_two_pow_eq (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1), ((t : ℝ) + 1) / (2 : ℝ) ^ t) =
      4 - ((K : ℝ) + 3) / (2 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

lemma sum_div_two_pow_le_four (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1), ((t : ℝ) + 1) / (2 : ℝ) ^ t) ≤ 4 := by
  rw [sum_div_two_pow_eq]
  have hnn : (0 : ℝ) ≤ ((K : ℝ) + 3) / (2 : ℝ) ^ K := by positivity
  linarith

lemma harmonic_sum_le (A : ℕ) (hA : 1 ≤ A) :
    (∑ b ∈ Finset.Icc 1 A, (1 : ℝ) / (b : ℝ)) ≤ 1 + Real.log (A : ℝ) := by
  induction A with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := by omega
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hprev := ih hn1
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hnp hnp1)
        rw [Real.log_div hnp.ne' hnp1.ne'] at hlog
        have hcalc : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
          field_simp; ring
        rw [hcalc] at hlog
        push_cast
        linarith
      linarith

/-- Exact parameterization of an arithmetic progression inside `[A, A + L)` by an `Ico` interval. -/
lemma Ico_filter_mod_eq_image (A L M r : ℕ) (hM : 0 < M) (hr : r < M) :
    (Finset.Ico A (A + L)).filter (fun x => x % M = r) =
      (Finset.Ico ((A + M - 1 - r) / M) ((A + L + M - 1 - r) / M)).image (fun i => r + M * i) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨hxA, hxAL⟩, hxmod⟩
    have hdiv := Nat.div_add_mod x M
    rw [hxmod] at hdiv
    refine ⟨x / M, ⟨?_, ?_⟩, by omega⟩
    · rw [Nat.div_le_iff_le_mul_add_pred hM]
      have hsub : A + M - 1 - r + r + 1 = A + M := by omega
      have hmul : x / M * M = M * (x / M) := mul_comm _ _
      omega
    · have hsub : A + L + M - 1 - r + r + 1 = A + L + M := by omega
      have hle : (x / M + 1) * M ≤ A + L + M - 1 - r := by
        have hmul : (x / M + 1) * M = M * (x / M) + M := by ring
        omega
      have hle' : x / M + 1 ≤ (A + L + M - 1 - r) / M := (Nat.le_div_iff_mul_le hM).mpr hle
      omega
  · rintro ⟨i, ⟨hi0, hi1⟩, rfl⟩
    have h0 : A ≤ r + M * i := by
      have h := (Nat.div_le_iff_le_mul_add_pred hM).mp hi0
      have hsub : A + M - 1 - r + r + 1 = A + M := by omega
      have hmul : i * M = M * i := mul_comm _ _
      omega
    have h1 : r + M * i < A + L := by
      have hle : i + 1 ≤ (A + L + M - 1 - r) / M := by omega
      have h := (Nat.le_div_iff_mul_le hM).mp hle
      have hsub : A + L + M - 1 - r + r + 1 = A + L + M := by omega
      have hmul : (i + 1) * M = M * i + M := by ring
      omega
    have hmod : (r + M * i) % M = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    exact ⟨⟨h0, h1⟩, hmod⟩

lemma card_Ico_filter_mod_eq (A L M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ((Finset.Ico A (A + L)).filter (fun x => x % M = r)).card =
      (A + L + M - 1 - r) / M - (A + M - 1 - r) / M := by
  rw [Ico_filter_mod_eq_image A L M r hM hr, Finset.card_image_of_injective]
  · rw [Nat.card_Ico]
  · intro i j hij
    dsimp only at hij
    have : M * i = M * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hM this

lemma card_Ico_filter_mod_eq_discrepancy (A L M r : ℕ) (hM : 0 < M) (hr : r < M) :
    |((((Finset.Ico A (A + L)).filter (fun x => x % M = r)).card : ℕ) : ℝ) -
      (L : ℝ) / (M : ℝ)| ≤ 1 := by
  rw [card_Ico_filter_mod_eq A L M r hM hr]
  set i0 := (A + M - 1 - r) / M
  set i1 := (A + L + M - 1 - r) / M
  have hle : i0 ≤ i1 := Nat.div_le_div_right (by omega)
  have h0a : M * i0 ≤ A + M - 1 - r := Nat.mul_div_le _ _
  have h0b : A + M - 1 - r < M * (i0 + 1) := Nat.lt_mul_div_succ (A + M - 1 - r) hM
  have h1a : M * i1 ≤ A + L + M - 1 - r := Nat.mul_div_le _ _
  have h1b : A + L + M - 1 - r < M * (i1 + 1) := Nat.lt_mul_div_succ (A + L + M - 1 - r) hM
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcast : ((i1 - i0 : ℕ) : ℝ) = (i1 : ℝ) - (i0 : ℝ) := Nat.cast_sub hle
  rw [hcast]
  have h0aR : (M : ℝ) * (i0 : ℝ) ≤ (A : ℝ) + (M : ℝ) - 1 - (r : ℝ) := by
    have : A + M - 1 - r + (r + 1) = A + M := by omega
    have h0' : (M * i0 : ℕ) + (r + 1) ≤ A + M := by omega
    have h0'' : (M : ℝ) * (i0 : ℝ) + ((r : ℝ) + 1) ≤ (A : ℝ) + (M : ℝ) := by exact_mod_cast h0'
    linarith
  have h0bR : (A : ℝ) + (M : ℝ) - 1 - (r : ℝ) < (M : ℝ) * ((i0 : ℝ) + 1) := by
    have h0' : A + M < M * (i0 + 1) + (r + 1) := by omega
    have h0'' : (A : ℝ) + (M : ℝ) < (M : ℝ) * ((i0 : ℝ) + 1) + ((r : ℝ) + 1) := by
      exact_mod_cast h0'
    linarith
  have h1aR : (M : ℝ) * (i1 : ℝ) ≤ (A : ℝ) + (L : ℝ) + (M : ℝ) - 1 - (r : ℝ) := by
    have h1' : (M * i1 : ℕ) + (r + 1) ≤ A + L + M := by omega
    have h1'' : (M : ℝ) * (i1 : ℝ) + ((r : ℝ) + 1) ≤ (A : ℝ) + (L : ℝ) + (M : ℝ) := by
      exact_mod_cast h1'
    linarith
  have h1bR : (A : ℝ) + (L : ℝ) + (M : ℝ) - 1 - (r : ℝ) < (M : ℝ) * ((i1 : ℝ) + 1) := by
    have h1' : A + L + M < M * (i1 + 1) + (r + 1) := by omega
    have h1'' : (A : ℝ) + (L : ℝ) + (M : ℝ) < (M : ℝ) * ((i1 : ℝ) + 1) + ((r : ℝ) + 1) := by
      exact_mod_cast h1'
    linarith
  rw [abs_le]
  constructor
  · have h2 : (L : ℝ) / (M : ℝ) ≤ (i1 : ℝ) - (i0 : ℝ) + 1 :=
      (div_le_iff₀ hMp).mpr (by linarith)
    linarith
  · have h2 : (i1 : ℝ) - (i0 : ℝ) - 1 ≤ (L : ℝ) / (M : ℝ) :=
      (le_div_iff₀ hMp).mpr (by linarith)
    linarith

lemma card_Ico_filter_mod_eq_full (A q M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ((Finset.Ico A (A + q * M)).filter (fun x => x % M = r)).card = q := by
  rw [card_Ico_filter_mod_eq A (q * M) M r hM hr]
  have heq : A + q * M + M - 1 - r = (A + M - 1 - r) + q * M := by omega
  rw [heq, Nat.add_mul_div_right _ _ hM]
  omega

/-! ### Section 2: Periodic extension of `FareyHyperbolaRectangles` -/

lemma sum_moebius_div_eq_totient_div (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ)) = (n.totient : ℝ) / (n : ℝ) := by
  have h1 : (∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ)) = (n.totient : ℤ) := by
    have htot : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, (d.totient : ℤ) = (m : ℤ) := fun m _ => by
      exact_mod_cast Nat.sum_totient m
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun m : ℕ => (m.totient : ℤ)) (g := fun m : ℕ => (m : ℤ))).mp htot n hn
    rw [← hmob]
    exact (Nat.sum_divisorsAntidiagonal (f := fun a b : ℕ => (μ a : ℤ) * (b : ℤ))).symm
  have h1R : (∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ)) = (n.totient : ℝ) := by
    have hcast : ((∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) : ℤ) : ℝ) =
        ((n.totient : ℤ) : ℝ) := congrArg Int.cast h1
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← h1R, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hdiv : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := by
    rw [Nat.cast_div hdvd hdpos.ne']
  rw [hdiv]
  field_simp [hnR, hdpos.ne']

lemma coprime_indicator_eq_sum_moebius (y n : ℕ) (hn : 0 < n) :
    (if y.Coprime n then (1 : ℝ) else 0) =
      ∑ d ∈ n.divisors, if d ∣ y then (μ d : ℝ) else 0 := by
  have hsub : n.divisors.filter (fun d => d ∣ y) = (Nat.gcd y n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdy⟩
      exact ⟨Nat.dvd_gcd hdy hdn, (Nat.gcd_pos_of_pos_right y hn).ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right y n), hn.ne'⟩, hdg.trans (Nat.gcd_dvd_left y n)⟩
  rw [← Finset.sum_filter, hsub]
  have hmob : (∑ d ∈ (Nat.gcd y n).divisors, (μ d : ℤ)) =
      if Nat.gcd y n = 1 then 1 else 0 := by
    have h := ArithmeticFunction.ext_iff.mp ArithmeticFunction.moebius_mul_coe_zeta (Nat.gcd y n)
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    rw [← h, ← Nat.sum_divisorsAntidiagonal (f := fun a _ => (μ a : ℤ))]
    apply Finset.sum_congr rfl
    intro x hx
    have hx2 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).ne'
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
  have hmobR : (∑ d ∈ (Nat.gcd y n).divisors, (μ d : ℝ)) =
      if Nat.gcd y n = 1 then 1 else 0 := by
    have hc := congrArg (Int.cast (R := ℝ)) hmob
    simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using hc
  simpa only [Nat.Coprime] using hmobR.symm

lemma unit_count_Ico_discrepancy (n A L : ℕ) (hn : 0 < n) :
    |((((Finset.Ico A (A + L)).filter (fun y => y.Coprime n)).card : ℕ) : ℝ) -
      (L : ℝ) * (n.totient : ℝ) / (n : ℝ)| ≤ (n.divisors.card : ℝ) := by
  have hcard : ((((Finset.Ico A (A + L)).filter (fun y => y.Coprime n)).card : ℕ) : ℝ) =
      ∑ d ∈ n.divisors, (μ d : ℝ) *
        ((((Finset.Ico A (A + L)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc (∑ y ∈ Finset.Ico A (A + L), ((if y.Coprime n then 1 else 0 : ℕ) : ℝ))
        = ∑ y ∈ Finset.Ico A (A + L), (if y.Coprime n then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
      _ = ∑ y ∈ Finset.Ico A (A + L), ∑ d ∈ n.divisors, if d ∣ y then (μ d : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro y _; exact coprime_indicator_eq_sum_moebius y n hn
      _ = ∑ d ∈ n.divisors, ∑ y ∈ Finset.Ico A (A + L), if d ∣ y then (μ d : ℝ) else 0 :=
            Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl
            intro d _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain : (L : ℝ) * (n.totient : ℝ) / (n : ℝ) =
      ∑ d ∈ n.divisors, (μ d : ℝ) * ((L : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc, ← sum_moebius_div_eq_totient_div n hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _; ring
  rw [hcard, hmain, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ n.divisors, ((μ d : ℝ) *
          ((((Finset.Ico A (A + L)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) -
          (μ d : ℝ) * ((L : ℝ) / (d : ℝ)))|
      ≤ ∑ d ∈ n.divisors, |(μ d : ℝ) *
          ((((Finset.Ico A (A + L)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) -
          (μ d : ℝ) * ((L : ℝ) / (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hmu : |(μ d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hflt : (Finset.Ico A (A + L)).filter (fun y => d ∣ y) =
            (Finset.Ico A (A + L)).filter (fun y => y % d = 0) := by
          apply Finset.filter_congr; intro y _; exact Nat.dvd_iff_mod_eq_zero
        have hdisc := card_Ico_filter_mod_eq_discrepancy A L d 0 hdpos hdpos
        rw [← hflt] at hdisc
        rw [← mul_sub, abs_mul]
        calc |(μ d : ℝ)| * |((((Finset.Ico A (A + L)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) -
              (L : ℝ) / (d : ℝ)| ≤ 1 * 1 := mul_le_mul hmu hdisc (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (n.divisors.card : ℝ) := by simp

lemma unit_count_Ico_full (n A q : ℕ) (hn : 0 < n) :
    ((Finset.Ico A (A + q * n)).filter (fun y => y.Coprime n)).card = q * n.totient := by
  have hcard : ((((Finset.Ico A (A + q * n)).filter (fun y => y.Coprime n)).card : ℕ) : ℝ) =
      ((q * n.totient : ℕ) : ℝ) := by
    have h1 : ((((Finset.Ico A (A + q * n)).filter (fun y => y.Coprime n)).card : ℕ) : ℝ) =
        ∑ d ∈ n.divisors, (μ d : ℝ) *
          ((((Finset.Ico A (A + q * n)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      calc (∑ y ∈ Finset.Ico A (A + q * n), ((if y.Coprime n then 1 else 0 : ℕ) : ℝ))
          = ∑ y ∈ Finset.Ico A (A + q * n), (if y.Coprime n then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
        _ = ∑ y ∈ Finset.Ico A (A + q * n), ∑ d ∈ n.divisors, if d ∣ y then (μ d : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro y _; exact coprime_indicator_eq_sum_moebius y n hn
        _ = ∑ d ∈ n.divisors, ∑ y ∈ Finset.Ico A (A + q * n), if d ∣ y then (μ d : ℝ) else 0 :=
              Finset.sum_comm
        _ = _ := by
              apply Finset.sum_congr rfl; intro d _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, (μ d : ℝ) *
          ((((Finset.Ico A (A + q * n)).filter (fun y => d ∣ y)).card : ℕ) : ℝ) =
        (q : ℝ) * (n : ℝ) * ∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hflt : (Finset.Ico A (A + q * n)).filter (fun y => d ∣ y) =
          (Finset.Ico A (A + (q * (n / d)) * d)).filter (fun y => y % d = 0) := by
        have hmul : q * (n / d) * d = q * n := by rw [mul_assoc, Nat.div_mul_cancel hdvd]
        rw [hmul]
        apply Finset.filter_congr; intro y _; exact Nat.dvd_iff_mod_eq_zero
      rw [hflt, card_Ico_filter_mod_eq_full A (q * (n / d)) d 0 hdpos hdpos]
      have hnd : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
        Nat.cast_div hdvd (by exact_mod_cast hdpos.ne')
      push_cast
      rw [hnd]
      ring
    rw [h2, sum_moebius_div_eq_totient_div n hn]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp [hnR]
  exact_mod_cast hcard

def hypCount (n c A₁ L₁ A₂ L₂ : ℕ) : ℕ :=
  ((Finset.Ico A₁ (A₁ + L₁) ×ˢ Finset.Ico A₂ (A₂ + L₂)).filter
    (fun p => (p.1 * p.2) % n = c % n)).card

lemma hypCount_comm (n c A₁ L₁ A₂ L₂ : ℕ) :
    hypCount n c A₁ L₁ A₂ L₂ = hypCount n c A₂ L₂ A₁ L₁ := by
  unfold hypCount
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [mul_comm]; exact hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      by rw [mul_comm]; exact hp.2⟩, rfl⟩

lemma hypCount_add_left (n c A₁ L₁ L₁' A₂ L₂ : ℕ) :
    hypCount n c A₁ (L₁ + L₁') A₂ L₂ =
      hypCount n c A₁ L₁ A₂ L₂ + hypCount n c (A₁ + L₁) L₁' A₂ L₂ := by
  unfold hypCount
  have hunion : Finset.Ico A₁ (A₁ + (L₁ + L₁')) =
      Finset.Ico A₁ (A₁ + L₁) ∪ Finset.Ico (A₁ + L₁) (A₁ + L₁ + L₁') := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico A₁ (A₁ + L₁)) (Finset.Ico (A₁ + L₁) (A₁ + L₁ + L₁')) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hunion, Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1

lemma hypCount_add_right (n c A₁ L₁ A₂ L₂ L₂' : ℕ) :
    hypCount n c A₁ L₁ A₂ (L₂ + L₂') =
      hypCount n c A₁ L₁ A₂ L₂ + hypCount n c A₁ L₁ (A₂ + L₂) L₂' := by
  rw [hypCount_comm, hypCount_add_left, hypCount_comm n c A₂ L₂, hypCount_comm n c (A₂ + L₂)]

lemma hypCount_full_left (n c A₁ q₁ A₂ L₂ : ℕ) (hn : 0 < n) (hc : c.Coprime n) :
    hypCount n c A₁ (q₁ * n) A₂ L₂ =
      q₁ * ((Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y.Coprime n)).card := by
  have : NeZero n := ⟨hn.ne'⟩
  unfold hypCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  have hrow : ∀ y ∈ Finset.Ico A₂ (A₂ + L₂),
      (∑ x ∈ Finset.Ico A₁ (A₁ + q₁ * n), if (x * y) % n = c % n then 1 else 0) =
        if y.Coprime n then q₁ else 0 := by
    intro y _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases hy : y.Coprime n
    · rw [ite_eq_left hy]
      let r := ((c : ZMod n) * (y : ZMod n)⁻¹).val
      have hr : r < n := ZMod.val_lt _
      have hflt : (Finset.Ico A₁ (A₁ + q₁ * n)).filter (fun x => (x * y) % n = c % n) =
          (Finset.Ico A₁ (A₁ + q₁ * n)).filter (fun x => x % n = r) := by
        apply Finset.filter_congr
        intro x _
        have hxy : (x * y) % n = c % n ↔ ((x : ZMod n) * (y : ZMod n) = (c : ZMod n)) := by
          rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
        have hxr : x % n = r ↔ (x : ZMod n) = (c : ZMod n) * (y : ZMod n)⁻¹ := by
          rw [← Nat.mod_eq_of_lt hr, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
        rw [hxy, hxr]
        have hyu : (y : ZMod n) * (y : ZMod n)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y hy
        constructor
        · intro h
          calc (x : ZMod n) = (x : ZMod n) * ((y : ZMod n) * (y : ZMod n)⁻¹) := by rw [hyu, mul_one]
            _ = ((x : ZMod n) * (y : ZMod n)) * (y : ZMod n)⁻¹ := by ring
            _ = (c : ZMod n) * (y : ZMod n)⁻¹ := by rw [h]
        · intro h
          rw [h, mul_assoc, mul_comm (y : ZMod n)⁻¹, hyu, mul_one]
      rw [hflt, card_Ico_filter_mod_eq_full A₁ q₁ n r hn hr]
    · rw [ite_eq_right hy]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro x _ hmod
      have hcast : (x : ZMod n) * (y : ZMod n) = (c : ZMod n) := by
        rw [← Nat.cast_mul]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
      have huc : IsUnit (c : ZMod n) := (ZMod.isUnit_iff_coprime c n).mpr hc
      have huy : IsUnit (y : ZMod n) := isUnit_of_mul_isUnit_right (hcast.symm ▸ huc)
      exact hy ((ZMod.isUnit_iff_coprime y n).mp huy)
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma add_mod_eq_of_lt (S k n : ℕ) (h : S % n + k < n) : (S + k) % n = S % n + k := by
  have hk : k < n := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

lemma hypCount_Ico_mod_le (n c S₁ r₁ S₂ r₂ : ℕ) (_hn : 1 < n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h1 : S₁ % n + r₁ ≤ n) (h2 : S₂ % n + r₂ ≤ n) :
    hypCount n c S₁ r₁ S₂ r₂ =
      ((Finset.Icc (S₁ % n) (S₁ % n + r₁ - 1) ×ˢ Finset.Icc (S₂ % n) (S₂ % n + r₂ - 1)).filter
        (fun p => (p.1 * p.2) % n = c % n)).card := by
  unfold hypCount
  refine Finset.card_bij (fun p _ => (p.1 % n, p.2 % n)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
    have hmod1 : p.1 % n = S₁ % n + (p.1 - S₁) := by
      have hk1 : p.1 = S₁ + (p.1 - S₁) := by omega
      conv_lhs => rw [hk1]
      exact add_mod_eq_of_lt S₁ (p.1 - S₁) n (by omega)
    have hmod2 : p.2 % n = S₂ % n + (p.2 - S₂) := by
      have hk2 : p.2 = S₂ + (p.2 - S₂) := by omega
      conv_lhs => rw [hk2]
      exact add_mod_eq_of_lt S₂ (p.2 - S₂) n (by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rw [← Nat.mul_mod, hp.2]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
    have hfst : p₁.1 % n = p₂.1 % n := congrArg Prod.fst heq
    have hsnd : p₁.2 % n = p₂.2 % n := congrArg Prod.snd heq
    have hmod1 : ∀ x, S₁ ≤ x → x < S₁ + r₁ → x % n = S₁ % n + (x - S₁) := by
      intro x hx1 hx2
      have hxk : x = S₁ + (x - S₁) := by omega
      conv_lhs => rw [hxk]
      exact add_mod_eq_of_lt S₁ (x - S₁) n (by omega)
    have hmod2 : ∀ y, S₂ ≤ y → y < S₂ + r₂ → y % n = S₂ % n + (y - S₂) := by
      intro y hy1 hy2
      have hyk : y = S₂ + (y - S₂) := by omega
      conv_lhs => rw [hyk]
      exact add_mod_eq_of_lt S₂ (y - S₂) n (by omega)
    rw [hmod1 p₁.1 hp₁.1.1.1 hp₁.1.1.2, hmod1 p₂.1 hp₂.1.1.1 hp₂.1.1.2] at hfst
    rw [hmod2 p₁.2 hp₁.1.2.1 hp₁.1.2.2, hmod2 p₂.2 hp₂.1.2.1 hp₂.1.2.2] at hsnd
    exact Prod.ext (by omega) (by omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hm1 : (S₁ + (q.1 - S₁ % n)) % n = q.1 := by
      rw [add_mod_eq_of_lt S₁ (q.1 - S₁ % n) n (by omega)]; omega
    have hm2 : (S₂ + (q.2 - S₂ % n)) % n = q.2 := by
      rw [add_mod_eq_of_lt S₂ (q.2 - S₂ % n) n (by omega)]; omega
    refine ⟨(S₁ + (q.1 - S₁ % n), S₂ + (q.2 - S₂ % n)), ?_, Prod.ext hm1 hm2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rw [Nat.mul_mod, hm1, hm2]
    exact hq.2

lemma hypCount_no_wrap_bound {ε C : ℝ}
    (hFarey : ∀ n : ℕ, 1 < n → ∀ c l h a b : ℕ, c.Coprime n → h < n → b < n →
      let I := Finset.Icc l h
      let J := Finset.Icc a b
      |((((I.product J).filter (fun (x : ℕ × ℕ) => (x.1 * x.2) % n = c % n)).card : ℝ) -
        (I.card : ℝ) * (J.card : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2)| ≤
        C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε))
    (hC : 0 < C)
    (n c S₁ r₁ S₂ r₂ : ℕ) (hn : 1 < n) (hc : c.Coprime n)
    (h1 : S₁ % n + r₁ ≤ n) (h2 : S₂ % n + r₂ ≤ n) :
    |(hypCount n c S₁ r₁ S₂ r₂ : ℝ) -
      (r₁ : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2| ≤
      C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁; simp [hypCount]; positivity
  by_cases hr₂ : r₂ = 0
  · subst hr₂; simp [hypCount]; positivity
  have hr₁' : 0 < r₁ := Nat.pos_of_ne_zero hr₁
  have hr₂' : 0 < r₂ := Nat.pos_of_ne_zero hr₂
  rw [hypCount_Ico_mod_le n c S₁ r₁ S₂ r₂ hn hr₁' hr₂' h1 h2]
  have hF := hFarey n hn c (S₁ % n) (S₁ % n + r₁ - 1) (S₂ % n) (S₂ % n + r₂ - 1) hc
    (by omega) (by omega)
  dsimp only at hF
  have hc1 : (Finset.Icc (S₁ % n) (S₁ % n + r₁ - 1)).card = r₁ := by
    rw [Nat.card_Icc]; omega
  have hc2 : (Finset.Icc (S₂ % n) (S₂ % n + r₂ - 1)).card = r₂ := by
    rw [Nat.card_Icc]; omega
  rw [hc1, hc2] at hF
  exact hF

lemma hypCount_half_wrap_bound {ε C : ℝ}
    (hFarey : ∀ n : ℕ, 1 < n → ∀ c l h a b : ℕ, c.Coprime n → h < n → b < n →
      let I := Finset.Icc l h
      let J := Finset.Icc a b
      |((((I.product J).filter (fun (x : ℕ × ℕ) => (x.1 * x.2) % n = c % n)).card : ℝ) -
        (I.card : ℝ) * (J.card : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2)| ≤
        C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε))
    (hC : 0 < C)
    (n c S₁ r₁ S₂ r₂ : ℕ) (hn : 1 < n) (hc : c.Coprime n)
    (h1 : S₁ % n + r₁ ≤ n) (hr₂ : r₂ < n) :
    |(hypCount n c S₁ r₁ S₂ r₂ : ℝ) -
      (r₁ : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2| ≤
      2 * C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  by_cases h2 : S₂ % n + r₂ ≤ n
  · exact (hypCount_no_wrap_bound hFarey hC n c S₁ r₁ S₂ r₂ hn hc h1 h2).trans
      (by have : 0 ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by positivity
          linarith)
  · set a := n - S₂ % n
    set b := r₂ - a
    have hlt2 : S₂ % n < n := Nat.mod_lt S₂ (by omega)
    have hab : r₂ = a + b := by omega
    have h2a : S₂ % n + a ≤ n := by omega
    have h2b_mod : (S₂ + a) % n = 0 := by
      have hdiv := Nat.div_add_mod S₂ n
      have hmul : S₂ + a = (S₂ / n + 1) * n := by
        have ha : S₂ % n + a = n := by omega
        linarith [show (S₂ / n + 1) * n = n * (S₂ / n) + n by ring]
      rw [hmul, Nat.mul_mod_left]
    have h2b : (S₂ + a) % n + b ≤ n := by rw [h2b_mod]; omega
    rw [hab, hypCount_add_right]
    have hA := hypCount_no_wrap_bound hFarey hC n c S₁ r₁ S₂ a hn hc h1 h2a
    have hB := hypCount_no_wrap_bound hFarey hC n c S₁ r₁ (S₂ + a) b hn hc h1 h2b
    push_cast
    have hid :
        (hypCount n c S₁ r₁ S₂ a : ℝ) + (hypCount n c S₁ r₁ (S₂ + a) b : ℝ) -
          (r₁ : ℝ) * ((a : ℝ) + (b : ℝ)) * (n.totient : ℝ) / (n : ℝ) ^ 2 =
        ((hypCount n c S₁ r₁ S₂ a : ℝ) -
          (r₁ : ℝ) * (a : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2) +
        ((hypCount n c S₁ r₁ (S₂ + a) b : ℝ) -
          (r₁ : ℝ) * (b : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)

lemma hypCount_short_bound {ε C : ℝ}
    (hFarey : ∀ n : ℕ, 1 < n → ∀ c l h a b : ℕ, c.Coprime n → h < n → b < n →
      let I := Finset.Icc l h
      let J := Finset.Icc a b
      |((((I.product J).filter (fun (x : ℕ × ℕ) => (x.1 * x.2) % n = c % n)).card : ℝ) -
        (I.card : ℝ) * (J.card : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2)| ≤
        C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε))
    (hC : 0 < C)
    (n c S₁ r₁ S₂ r₂ : ℕ) (hn : 1 < n) (hc : c.Coprime n)
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) :
    |(hypCount n c S₁ r₁ S₂ r₂ : ℝ) -
      (r₁ : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2| ≤
      4 * C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  by_cases h1 : S₁ % n + r₁ ≤ n
  · exact (hypCount_half_wrap_bound hFarey hC n c S₁ r₁ S₂ r₂ hn hc h1 hr₂).trans
      (by have : 0 ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by positivity
          linarith)
  · set a := n - S₁ % n
    set b := r₁ - a
    have hlt1 : S₁ % n < n := Nat.mod_lt S₁ (by omega)
    have hab : r₁ = a + b := by omega
    have h1a : S₁ % n + a ≤ n := by omega
    have h1b_mod : (S₁ + a) % n = 0 := by
      have hdiv := Nat.div_add_mod S₁ n
      have hmul : S₁ + a = (S₁ / n + 1) * n := by
        have ha : S₁ % n + a = n := by omega
        linarith [show (S₁ / n + 1) * n = n * (S₁ / n) + n by ring]
      rw [hmul, Nat.mul_mod_left]
    have h1b : (S₁ + a) % n + b ≤ n := by rw [h1b_mod]; omega
    rw [hab, hypCount_add_left]
    have hA := hypCount_half_wrap_bound hFarey hC n c S₁ a S₂ r₂ hn hc h1a hr₂
    have hB := hypCount_half_wrap_bound hFarey hC n c (S₁ + a) b S₂ r₂ hn hc h1b hr₂
    push_cast
    have hid :
        (hypCount n c S₁ a S₂ r₂ : ℝ) + (hypCount n c (S₁ + a) b S₂ r₂ : ℝ) -
          ((a : ℝ) + (b : ℝ)) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2 =
        ((hypCount n c S₁ a S₂ r₂ : ℝ) -
          (a : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2) +
        ((hypCount n c (S₁ + a) b S₂ r₂ : ℝ) -
          (b : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)

/-- Periodic extension of `FareyHyperbolaRectangles` to arbitrary `Ico` intervals. -/
theorem hypCount_discrepancy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n c A₁ L₁ A₂ L₂ : ℕ, 0 < n → c.Coprime n →
      |(hypCount n c A₁ L₁ A₂ L₂ : ℝ) -
        (L₁ : ℝ) * (L₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2| ≤
        (((L₁ / n : ℕ) : ℝ) + ((L₂ / n : ℕ) : ℝ)) * (n.divisors.card : ℝ) +
          4 * C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C, hC, hFarey⟩ := Conjectures.Goldbach.FareyHyperbolaRectangles ε hε
  refine ⟨C, hC, ?_⟩
  intro n c A₁ L₁ A₂ L₂ hn hc
  by_cases hn1 : n = 1
  · subst hn1
    have hfull : hypCount 1 c A₁ L₁ A₂ L₂ = L₁ * L₂ := by
      unfold hypCount
      have hflt : ((Finset.Ico A₁ (A₁ + L₁) ×ˢ Finset.Ico A₂ (A₂ + L₂)).filter
          (fun p => (p.1 * p.2) % 1 = c % 1)) =
          Finset.Ico A₁ (A₁ + L₁) ×ˢ Finset.Ico A₂ (A₂ + L₂) := by
        apply Finset.filter_true_of_mem; intro p _; simp only [Nat.mod_one]
      rw [hflt, Finset.card_product, Nat.card_Ico, Nat.card_Ico,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    rw [hfull]
    simp only [Nat.totient_one, Nat.cast_mul, Nat.cast_one, mul_one, one_pow, div_one, sub_self,
      abs_zero]
    positivity
  have hngt : 1 < n := by omega
  set q₁ := L₁ / n
  set r₁ := L₁ % n
  set q₂ := L₂ / n
  set r₂ := L₂ % n
  have hL1 : L₁ = q₁ * n + r₁ := by
    have h := Nat.div_add_mod L₁ n; rw [mul_comm] at h; exact h.symm
  have hL2 : L₂ = q₂ * n + r₂ := by
    have h := Nat.div_add_mod L₂ n; rw [mul_comm] at h; exact h.symm
  have hr1 : r₁ < n := Nat.mod_lt L₁ hn
  have hr2 : r₂ < n := Nat.mod_lt L₂ hn
  have hsplit : hypCount n c A₁ L₁ A₂ L₂ =
      hypCount n c A₁ (q₁ * n) A₂ (q₂ * n) +
      hypCount n c A₁ (q₁ * n) (A₂ + q₂ * n) r₂ +
      hypCount n c (A₁ + q₁ * n) r₁ A₂ (q₂ * n) +
      hypCount n c (A₁ + q₁ * n) r₁ (A₂ + q₂ * n) r₂ := by
    conv_lhs => rw [hL1, hL2]
    rw [hypCount_add_left, hypCount_add_right, hypCount_add_right]
    ring
  have hP1 : hypCount n c A₁ (q₁ * n) A₂ (q₂ * n) = q₁ * q₂ * n.totient := by
    rw [hypCount_full_left n c A₁ q₁ A₂ (q₂ * n) hn hc, unit_count_Ico_full n A₂ q₂ hn]
    ring
  have hP2 : hypCount n c A₁ (q₁ * n) (A₂ + q₂ * n) r₂ =
      q₁ * ((Finset.Ico (A₂ + q₂ * n) (A₂ + q₂ * n + r₂)).filter (fun y => y.Coprime n)).card :=
    hypCount_full_left n c A₁ q₁ (A₂ + q₂ * n) r₂ hn hc
  have hP3 : hypCount n c (A₁ + q₁ * n) r₁ A₂ (q₂ * n) =
      q₂ * ((Finset.Ico (A₁ + q₁ * n) (A₁ + q₁ * n + r₁)).filter (fun y => y.Coprime n)).card := by
    rw [hypCount_comm]
    exact hypCount_full_left n c A₂ q₂ (A₁ + q₁ * n) r₁ hn hc
  have hE2 := unit_count_Ico_discrepancy n (A₂ + q₂ * n) r₂ hn
  have hE3 := unit_count_Ico_discrepancy n (A₁ + q₁ * n) r₁ hn
  have hE4 := hypCount_short_bound hFarey hC n c (A₁ + q₁ * n) r₁ (A₂ + q₂ * n) r₂ hngt hc hr1 hr2
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL1R : (L₁ : ℝ) = (q₁ : ℝ) * (n : ℝ) + (r₁ : ℝ) := by exact_mod_cast hL1
  have hL2R : (L₂ : ℝ) = (q₂ : ℝ) * (n : ℝ) + (r₂ : ℝ) := by exact_mod_cast hL2
  have hdiff :
      (hypCount n c A₁ L₁ A₂ L₂ : ℝ) - (L₁ : ℝ) * (L₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2 =
      (q₁ : ℝ) * ((((Finset.Ico (A₂ + q₂ * n) (A₂ + q₂ * n + r₂)).filter
          (fun y => y.Coprime n)).card : ℝ) - (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ)) +
      (q₂ : ℝ) * ((((Finset.Ico (A₁ + q₁ * n) (A₁ + q₁ * n + r₁)).filter
          (fun y => y.Coprime n)).card : ℝ) - (r₁ : ℝ) * (n.totient : ℝ) / (n : ℝ)) +
      ((hypCount n c (A₁ + q₁ * n) r₁ (A₂ + q₂ * n) r₂ : ℝ) -
        (r₁ : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2) := by
    rw [hsplit, hP1, hP2, hP3, hL1R, hL2R]
    push_cast
    field_simp [hnR]
    ring
  rw [hdiff]
  have h1 := abs_add_le
    ((q₁ : ℝ) * ((((Finset.Ico (A₂ + q₂ * n) (A₂ + q₂ * n + r₂)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ)) +
     (q₂ : ℝ) * ((((Finset.Ico (A₁ + q₁ * n) (A₁ + q₁ * n + r₁)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₁ : ℝ) * (n.totient : ℝ) / (n : ℝ)))
    ((hypCount n c (A₁ + q₁ * n) r₁ (A₂ + q₂ * n) r₂ : ℝ) -
      (r₁ : ℝ) * (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2)
  have h2 := abs_add_le
    ((q₁ : ℝ) * ((((Finset.Ico (A₂ + q₂ * n) (A₂ + q₂ * n + r₂)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ)))
    ((q₂ : ℝ) * ((((Finset.Ico (A₁ + q₁ * n) (A₁ + q₁ * n + r₁)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₁ : ℝ) * (n.totient : ℝ) / (n : ℝ)))
  have hq1 : |(q₁ : ℝ) * ((((Finset.Ico (A₂ + q₂ * n) (A₂ + q₂ * n + r₂)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₂ : ℝ) * (n.totient : ℝ) / (n : ℝ))| ≤
      (q₁ : ℝ) * (n.divisors.card : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₁)]
    exact mul_le_mul_of_nonneg_left hE2 (Nat.cast_nonneg q₁)
  have hq2 : |(q₂ : ℝ) * ((((Finset.Ico (A₁ + q₁ * n) (A₁ + q₁ * n + r₁)).filter
        (fun y => y.Coprime n)).card : ℝ) - (r₁ : ℝ) * (n.totient : ℝ) / (n : ℝ))| ≤
      (q₂ : ℝ) * (n.divisors.card : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q₂)]
    exact mul_le_mul_of_nonneg_left hE3 (Nat.cast_nonneg q₂)
  linarith

/-! ### Section 3: Congruence decomposition and exact sieve remainder bound -/

def quadDensityFun (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (4 / (p : ℝ) - 4 / (p : ℝ) ^ 2)

def quadDensity : ArithmeticFunction ℝ where
  toFun := quadDensityFun
  map_zero' := by simp [quadDensityFun]

lemma quadDensity_apply (n : ℕ) : quadDensity n = quadDensityFun n := rfl

lemma quadDensity_isMultiplicative : quadDensity.IsMultiplicative := by
  constructor
  · simp [quadDensity_apply, quadDensityFun]
  · intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp [quadDensity_apply, quadDensityFun]
    by_cases hn : n = 0
    · subst hn; simp [quadDensity_apply, quadDensityFun]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [quadDensity_apply, quadDensityFun, hm, hn, hmn, ite_false]
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

lemma quadDensity_prime {p : ℕ} (hp : p.Prime) :
    quadDensity p = 4 / (p : ℝ) - 4 / (p : ℝ) ^ 2 := by
  simp [quadDensity_apply, quadDensityFun, hp.ne_zero, hp.primeFactors]

lemma quadDensity_prime_pos {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    0 < quadDensity p := by
  rw [quadDensity_prime hp]
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
    have : 5 ≤ p := by have := hp.two_le; omega
    exact_mod_cast this
  have hden : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have heq : 4 / (p : ℝ) - 4 / (p : ℝ) ^ 2 = (4 * (p : ℝ) - 4) / (p : ℝ) ^ 2 := by
    field_simp
  rw [heq]
  exact div_pos (by linarith) hden

lemma quadDensity_prime_lt_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    quadDensity p < 1 := by
  rw [quadDensity_prime hp]
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
    have : 5 ≤ p := by have := hp.two_le; omega
    exact_mod_cast this
  have heq : 1 - (4 / (p : ℝ) - 4 / (p : ℝ) ^ 2) = (1 - 2 / (p : ℝ)) ^ 2 := by ring
  have hpos : (0 : ℝ) < (1 - 2 / (p : ℝ)) ^ 2 := by
    apply sq_pos_of_pos
    have h1 : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  linarith

def quadFiber (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.Ico A₁ (A₁ + L₁) ×ˢ Finset.Ico A₂ (A₂ + L₂)).filter
    (fun p => (b : ℤ) ∣ ((p.1 : ℤ) * (p.2 : ℤ) - s))

def quadVal (b : ℕ) (s : ℤ) (p : ℕ × ℕ) : ℕ :=
  (p.1 ^ 2 + b ^ 2) * ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)

def triPairs (S : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S)

lemma mem_triPairs {S : Finset ℕ} {ab : Finset ℕ × Finset ℕ} :
    ab ∈ triPairs S ↔ ab.1 ⊆ S ∧ ab.2 ⊆ S ∧ ab.1 ∪ ab.2 = S := by
  simp [triPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]

lemma subset_erase_of_subset_insert {a : ℕ} {A S : Finset ℕ} (hA : A ⊆ insert a S) :
    A.erase a ⊆ S := by
  intro x hx
  have hx1 := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (hA hx1.2)).resolve_left hx1.1

lemma subset_of_subset_insert_notMem {a : ℕ} {A S : Finset ℕ} (hA : A ⊆ insert a S) (haA : a ∉ A) :
    A ⊆ S := by
  intro x hx
  have hxne : x ≠ a := fun h => haA (h ▸ hx)
  exact (Finset.mem_insert.mp (hA hx)).resolve_left hxne

/-- Master expansion for a product of a three-term sum over a finite set. -/
lemma prod_triPairs (S : Finset ℕ) (g₁ g₂ g₃ : ℕ → ℝ) :
    (∏ ℓ ∈ S, (g₁ ℓ + g₂ ℓ + g₃ ℓ)) =
      ∑ ab ∈ triPairs S,
        (∏ ℓ ∈ ab.1 \ ab.2, g₁ ℓ) * (∏ ℓ ∈ ab.2 \ ab.1, g₂ ℓ) * (∏ ℓ ∈ ab.1 ∩ ab.2, g₃ ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : triPairs ∅ = {(∅, ∅)} := by
      ext ab
      simp only [mem_triPairs, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, _⟩; exact Prod.ext h1 h2
      · rintro rfl; simp
    rw [h0]
    simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih]
    let f1 : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun ab => (insert a ab.1, ab.2)
    let f2 : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun ab => (ab.1, insert a ab.2)
    let f3 : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun ab => (insert a ab.1, insert a ab.2)
    have hsplit : triPairs (insert a S) =
        (triPairs S).image f1 ∪ (triPairs S).image f2 ∪ (triPairs S).image f3 := by
      ext ⟨A, B⟩
      simp only [mem_triPairs, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hA, hB, hU⟩
        have haU : a ∈ A ∪ B := by rw [hU]; exact Finset.mem_insert_self a S
        have hU_erase : ∀ (X Y : Finset ℕ), X ⊆ S → Y ⊆ S →
            (∀ x ∈ S, x ∈ X ∨ x ∈ Y) → X ∪ Y = S := by
          intro X Y hX hY hcov
          ext x
          simp only [Finset.mem_union]
          exact ⟨fun h => h.elim (fun hx => hX hx) (fun hy => hY hy), fun hx => hcov x hx⟩
        rcases Finset.mem_union.mp haU with haA | haB
        · by_cases haB : a ∈ B
          · right
            refine ⟨(A.erase a, B.erase a),
              ⟨subset_erase_of_subset_insert hA, subset_erase_of_subset_insert hB,
                hU_erase _ _ (subset_erase_of_subset_insert hA) (subset_erase_of_subset_insert hB)
                  (fun x hx => by
                    have hne : x ≠ a := fun h => ha (h ▸ hx)
                    have hxU : x ∈ A ∪ B := by rw [hU]; exact Finset.mem_insert_of_mem hx
                    rcases Finset.mem_union.mp hxU with hxA | hxB
                    · exact Or.inl (Finset.mem_erase.mpr ⟨hne, hxA⟩)
                    · exact Or.inr (Finset.mem_erase.mpr ⟨hne, hxB⟩))⟩,
              Prod.ext (Finset.insert_erase haA) (Finset.insert_erase haB)⟩
          · left; left
            refine ⟨(A.erase a, B),
              ⟨subset_erase_of_subset_insert hA, subset_of_subset_insert_notMem hB haB,
                hU_erase _ _ (subset_erase_of_subset_insert hA) (subset_of_subset_insert_notMem hB haB)
                  (fun x hx => by
                    have hne : x ≠ a := fun h => ha (h ▸ hx)
                    have hxU : x ∈ A ∪ B := by rw [hU]; exact Finset.mem_insert_of_mem hx
                    rcases Finset.mem_union.mp hxU with hxA | hxB
                    · exact Or.inl (Finset.mem_erase.mpr ⟨hne, hxA⟩)
                    · exact Or.inr hxB)⟩,
              Prod.ext (Finset.insert_erase haA) rfl⟩
        · by_cases haA : a ∈ A
          · right
            refine ⟨(A.erase a, B.erase a),
              ⟨subset_erase_of_subset_insert hA, subset_erase_of_subset_insert hB,
                hU_erase _ _ (subset_erase_of_subset_insert hA) (subset_erase_of_subset_insert hB)
                  (fun x hx => by
                    have hne : x ≠ a := fun h => ha (h ▸ hx)
                    have hxU : x ∈ A ∪ B := by rw [hU]; exact Finset.mem_insert_of_mem hx
                    rcases Finset.mem_union.mp hxU with hxA | hxB
                    · exact Or.inl (Finset.mem_erase.mpr ⟨hne, hxA⟩)
                    · exact Or.inr (Finset.mem_erase.mpr ⟨hne, hxB⟩))⟩,
              Prod.ext (Finset.insert_erase haA) (Finset.insert_erase haB)⟩
          · left; right
            refine ⟨(A, B.erase a),
              ⟨subset_of_subset_insert_notMem hA haA, subset_erase_of_subset_insert hB,
                hU_erase _ _ (subset_of_subset_insert_notMem hA haA) (subset_erase_of_subset_insert hB)
                  (fun x hx => by
                    have hne : x ≠ a := fun h => ha (h ▸ hx)
                    have hxU : x ∈ A ∪ B := by rw [hU]; exact Finset.mem_insert_of_mem hx
                    rcases Finset.mem_union.mp hxU with hxA | hxB
                    · exact Or.inl hxA
                    · exact Or.inr (Finset.mem_erase.mpr ⟨hne, hxB⟩))⟩,
              Prod.ext rfl (Finset.insert_erase haB)⟩
      · rintro ((⟨⟨A', B'⟩, ⟨hA', hB', hU'⟩, heq⟩ | ⟨⟨A', B'⟩, ⟨hA', hB', hU'⟩, heq⟩) |
          ⟨⟨A', B'⟩, ⟨hA', hB', hU'⟩, heq⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨Finset.insert_subset_insert a hA', hB'.trans (Finset.subset_insert a S), ?_⟩
          rw [Finset.insert_union, hU']
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨hA'.trans (Finset.subset_insert a S), Finset.insert_subset_insert a hB', ?_⟩
          rw [Finset.union_insert, hU']
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨Finset.insert_subset_insert a hA', Finset.insert_subset_insert a hB', ?_⟩
          rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem, hU']
    have hd12 : Disjoint ((triPairs S).image f1) ((triPairs S).image f2) := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp h2
      have h1' : a ∈ p2.1 := by
        have hfst : p2.1 = insert a p1.1 := congrArg Prod.fst heq
        rw [hfst]; exact Finset.mem_insert_self a _
      exact ha ((mem_triPairs.mp hp2).1 h1')
    have hd123 : Disjoint ((triPairs S).image f1 ∪ (triPairs S).image f2) ((triPairs S).image f3) := by
      rw [Finset.disjoint_left]
      intro ab h12 h3
      obtain ⟨p3, _, rfl⟩ := Finset.mem_image.mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨p1, hp1, heq⟩ := Finset.mem_image.mp h1
        have hsnd : p1.2 = insert a p3.2 := congrArg Prod.snd heq
        exact ha ((mem_triPairs.mp hp1).2.1 (hsnd ▸ Finset.mem_insert_self a _))
      · obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp h2
        have hfst : p2.1 = insert a p3.1 := congrArg Prod.fst heq
        exact ha ((mem_triPairs.mp hp2).1 (hfst ▸ Finset.mem_insert_self a _))
    have hinj1 : Set.InjOn f1 (triPairs S : Set (Finset ℕ × Finset ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 : insert a p1.1 = insert a p2.1 := (Prod.mk.inj heq).1
      have h2 : p1.2 = p2.2 := (Prod.mk.inj heq).2
      have ha1 : a ∉ p1.1 := fun h => ha ((mem_triPairs.mp hp1).1 h)
      have ha2 : a ∉ p2.1 := fun h => ha ((mem_triPairs.mp hp2).1 h)
      have hfst : p1.1 = p2.1 := by
        ext x; by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have := Finset.ext_iff.mp h1 x; simp [hxa] at this; exact this
      exact Prod.ext hfst h2
    have hinj2 : Set.InjOn f2 (triPairs S : Set (Finset ℕ × Finset ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 : p1.1 = p2.1 := (Prod.mk.inj heq).1
      have h2 : insert a p1.2 = insert a p2.2 := (Prod.mk.inj heq).2
      have ha1 : a ∉ p1.2 := fun h => ha ((mem_triPairs.mp hp1).2.1 h)
      have ha2 : a ∉ p2.2 := fun h => ha ((mem_triPairs.mp hp2).2.1 h)
      have hsnd : p1.2 = p2.2 := by
        ext x; by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have := Finset.ext_iff.mp h2 x; simp [hxa] at this; exact this
      exact Prod.ext h1 hsnd
    have hinj3 : Set.InjOn f3 (triPairs S : Set (Finset ℕ × Finset ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      have h1 : insert a p1.1 = insert a p2.1 := congrArg Prod.fst heq
      have h2 : insert a p1.2 = insert a p2.2 := congrArg Prod.snd heq
      have ha1 : a ∉ p1.1 := fun h => ha ((mem_triPairs.mp hp1).1 h)
      have ha2 : a ∉ p2.1 := fun h => ha ((mem_triPairs.mp hp2).1 h)
      have hb1 : a ∉ p1.2 := fun h => ha ((mem_triPairs.mp hp1).2.1 h)
      have hb2 : a ∉ p2.2 := fun h => ha ((mem_triPairs.mp hp2).2.1 h)
      have hfst : p1.1 = p2.1 := by
        ext x; by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have := Finset.ext_iff.mp h1 x; simp [hxa] at this; exact this
      have hsnd : p1.2 = p2.2 := by
        ext x; by_cases hxa : x = a
        · subst hxa; simp [hb1, hb2]
        · have := Finset.ext_iff.mp h2 x; simp [hxa] at this; exact this
      exact Prod.ext hfst hsnd
    rw [hsplit, Finset.sum_union hd123, Finset.sum_union hd12,
      Finset.sum_image hinj1, Finset.sum_image hinj2, Finset.sum_image hinj3]
    have hT1 : ∑ ab ∈ triPairs S,
        (∏ ℓ ∈ (f1 ab).1 \ (f1 ab).2, g₁ ℓ) * (∏ ℓ ∈ (f1 ab).2 \ (f1 ab).1, g₂ ℓ) *
          (∏ ℓ ∈ (f1 ab).1 ∩ (f1 ab).2, g₃ ℓ) =
        g₁ a * ∑ ab ∈ triPairs S,
          (∏ ℓ ∈ ab.1 \ ab.2, g₁ ℓ) * (∏ ℓ ∈ ab.2 \ ab.1, g₂ ℓ) *
            (∏ ℓ ∈ ab.1 ∩ ab.2, g₃ ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      have ha1 : a ∉ ab.1 := fun h => ha ((mem_triPairs.mp hab).1 h)
      have ha2 : a ∉ ab.2 := fun h => ha ((mem_triPairs.mp hab).2.1 h)
      have hs1 : (insert a ab.1) \ ab.2 = insert a (ab.1 \ ab.2) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx1, hx2⟩; exact Or.inl rfl; exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩); exact ⟨Or.inl rfl, ha2⟩; exact ⟨Or.inr hx1, hx2⟩
      have hs2 : ab.2 \ (insert a ab.1) = ab.2 \ ab.1 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hx => ha2 (hx ▸ h.1), h.2⟩⟩
      have hs3 : (insert a ab.1) ∩ ab.2 = ab.1 ∩ ab.2 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun h => ⟨h.1.elim (fun hx => absurd (hx ▸ h.2) ha2) id, h.2⟩,
          fun h => ⟨Or.inr h.1, h.2⟩⟩
      dsimp only [f1]
      rw [hs1, hs2, hs3, Finset.prod_insert (fun h => ha1 (Finset.mem_sdiff.mp h).1)]
      ring
    have hT2 : ∑ ab ∈ triPairs S,
        (∏ ℓ ∈ (f2 ab).1 \ (f2 ab).2, g₁ ℓ) * (∏ ℓ ∈ (f2 ab).2 \ (f2 ab).1, g₂ ℓ) *
          (∏ ℓ ∈ (f2 ab).1 ∩ (f2 ab).2, g₃ ℓ) =
        g₂ a * ∑ ab ∈ triPairs S,
          (∏ ℓ ∈ ab.1 \ ab.2, g₁ ℓ) * (∏ ℓ ∈ ab.2 \ ab.1, g₂ ℓ) *
            (∏ ℓ ∈ ab.1 ∩ ab.2, g₃ ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      have ha1 : a ∉ ab.1 := fun h => ha ((mem_triPairs.mp hab).1 h)
      have ha2 : a ∉ ab.2 := fun h => ha ((mem_triPairs.mp hab).2.1 h)
      have hs1 : ab.1 \ (insert a ab.2) = ab.1 \ ab.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hx => ha1 (hx ▸ h.1), h.2⟩⟩
      have hs2 : (insert a ab.2) \ ab.1 = insert a (ab.2 \ ab.1) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx1, hx2⟩; exact Or.inl rfl; exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩); exact ⟨Or.inl rfl, ha1⟩; exact ⟨Or.inr hx1, hx2⟩
      have hs3 : ab.1 ∩ (insert a ab.2) = ab.1 ∩ ab.2 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun h => ⟨h.1, h.2.elim (fun hx => absurd (hx ▸ h.1) ha1) id⟩,
          fun h => ⟨h.1, Or.inr h.2⟩⟩
      dsimp only [f2]
      rw [hs1, hs2, hs3, Finset.prod_insert (fun h => ha2 (Finset.mem_sdiff.mp h).1)]
      ring
    have hT3 : ∑ ab ∈ triPairs S,
        (∏ ℓ ∈ (f3 ab).1 \ (f3 ab).2, g₁ ℓ) * (∏ ℓ ∈ (f3 ab).2 \ (f3 ab).1, g₂ ℓ) *
          (∏ ℓ ∈ (f3 ab).1 ∩ (f3 ab).2, g₃ ℓ) =
        g₃ a * ∑ ab ∈ triPairs S,
          (∏ ℓ ∈ ab.1 \ ab.2, g₁ ℓ) * (∏ ℓ ∈ ab.2 \ ab.1, g₂ ℓ) *
            (∏ ℓ ∈ ab.1 ∩ ab.2, g₃ ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      have ha1 : a ∉ ab.1 := fun h => ha ((mem_triPairs.mp hab).1 h)
      have ha2 : a ∉ ab.2 := fun h => ha ((mem_triPairs.mp hab).2.1 h)
      have hs1 : (insert a ab.1) \ (insert a ab.2) = ab.1 \ ab.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun h => ⟨h.1.resolve_left h.2.1, h.2.2⟩,
          fun h => ⟨Or.inr h.1, fun hx => ha1 (hx ▸ h.1), h.2⟩⟩
      have hs2 : (insert a ab.2) \ (insert a ab.1) = ab.2 \ ab.1 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun h => ⟨h.1.resolve_left h.2.1, h.2.2⟩,
          fun h => ⟨Or.inr h.1, fun hx => ha2 (hx ▸ h.1), h.2⟩⟩
      have hs3 : (insert a ab.1) ∩ (insert a ab.2) = insert a (ab.1 ∩ ab.2) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | hx1, h2 | hx2⟩
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h2
          · exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr hx1, Or.inr hx2⟩
      dsimp only [f3]
      rw [hs1, hs2, hs3, Finset.prod_insert (fun h => ha1 (Finset.mem_inter.mp h).1)]
      ring
    rw [hT1, hT2, hT3]
    ring

lemma card_triPairs (S : Finset ℕ) : (triPairs S).card = 3 ^ S.card := by
  have h := prod_triPairs S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, Finset.sum_const, nsmul_eq_mul] at h
  have h1 : (∏ _ℓ ∈ S, ((1 : ℝ) + 1 + 1)) = (3 : ℝ) ^ S.card := by
    rw [Finset.prod_const]; norm_num
  rw [h1] at h
  exact_mod_cast h.symm

lemma prod_prime_dvd_iff {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (N : ℕ) :
    (∏ ℓ ∈ S, ℓ) ∣ N ↔ ∀ ℓ ∈ S, ℓ ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : a.Coprime (∏ ℓ ∈ S, ℓ) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      exact (Nat.coprime_primes haP (hSP ℓ hℓ)).mpr (fun h => ha (h ▸ hℓ))
    rw [Finset.prod_insert ha]
    constructor
    · intro h ℓ hℓ
      rcases Finset.mem_insert.mp hℓ with rfl | hℓS
      · exact (dvd_mul_right _ _).trans h
      · exact (ih hSP).mp ((dvd_mul_left _ _).trans h) ℓ hℓS
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a S))
        ((ih hSP).mpr fun ℓ hℓ => h ℓ (Finset.mem_insert_of_mem hℓ))

lemma prod_coprime_of_disjoint {S T : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (hd : Disjoint S T) : (∏ ℓ ∈ S, ℓ).Coprime (∏ ℓ ∈ T, ℓ) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes (hS p hp) (hT q hq)).mpr
    (fun h => Finset.disjoint_left.mp hd hp (h ▸ hq))

lemma prod_prime_totient {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).totient = ∏ ℓ ∈ S, (ℓ - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : a.Coprime (∏ ℓ ∈ S, ℓ) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro ℓ hℓ
      exact (Nat.coprime_primes haP (hSP ℓ hℓ)).mpr (fun h => ha (h ▸ hℓ))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime haP, ih hSP]

lemma dvd_mul_indicator_triPairs {m : ℕ} (hm : Squarefree m) (P Q : ℕ) :
    (if m ∣ P * Q then (1 : ℝ) else 0) =
      ∑ ab ∈ triPairs m.primeFactors,
        (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
          (if (∏ ℓ ∈ ab.1, ℓ) ∣ P ∧ (∏ ℓ ∈ ab.2, ℓ) ∣ Q then 1 else 0) := by
  classical
  have hP : ∀ ℓ ∈ m.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hmprod : ∏ ℓ ∈ m.primeFactors, ℓ = m := Nat.prod_primeFactors_of_squarefree hm
  have hlhs : (if m ∣ P * Q then (1 : ℝ) else 0) =
      ∏ ℓ ∈ m.primeFactors,
        ((if ℓ ∣ P then (1 : ℝ) else 0) + (if ℓ ∣ Q then 1 else 0) +
          (if ℓ ∣ P ∧ ℓ ∣ Q then -1 else 0)) := by
    have hterm : ∀ ℓ ∈ m.primeFactors,
        (if ℓ ∣ P then (1 : ℝ) else 0) + (if ℓ ∣ Q then 1 else 0) +
          (if ℓ ∣ P ∧ ℓ ∣ Q then -1 else 0) = if ℓ ∣ P * Q then 1 else 0 := by
      intro ℓ hℓ
      have hiff : ℓ ∣ P * Q ↔ ℓ ∣ P ∨ ℓ ∣ Q := (hP ℓ hℓ).dvd_mul
      by_cases hp : ℓ ∣ P <;> by_cases hq : ℓ ∣ Q <;> simp [hiff, hp, hq]
    rw [Finset.prod_congr rfl hterm]
    by_cases hdiv : m ∣ P * Q
    · rw [ite_eq_left hdiv]
      symm
      apply Finset.prod_eq_one
      intro ℓ hℓ
      have hℓm : ℓ ∣ m := Nat.dvd_of_mem_primeFactors hℓ
      exact ite_eq_left (hℓm.trans hdiv)
    · rw [ite_eq_right hdiv]
      have hnot : ¬ ∀ ℓ ∈ m.primeFactors, ℓ ∣ P * Q := by
        intro hall
        exact hdiv (hmprod ▸ (prod_prime_dvd_iff hP (P * Q)).mpr hall)
      push Not at hnot
      obtain ⟨ℓ, hℓ, hnd⟩ := hnot
      exact (Finset.prod_eq_zero hℓ (ite_eq_right hnd)).symm
  rw [hlhs, prod_triPairs]
  apply Finset.sum_congr rfl
  intro ab hab
  have hA : ab.1 ⊆ m.primeFactors := (mem_triPairs.mp hab).1
  have hB : ab.2 ⊆ m.primeFactors := (mem_triPairs.mp hab).2.1
  have hPA : ∀ ℓ ∈ ab.1, ℓ.Prime := fun ℓ hℓ => hP ℓ (hA hℓ)
  have hPB : ∀ ℓ ∈ ab.2, ℓ.Prime := fun ℓ hℓ => hP ℓ (hB hℓ)
  by_cases hcond : (∏ ℓ ∈ ab.1, ℓ) ∣ P ∧ (∏ ℓ ∈ ab.2, ℓ) ∣ Q
  · rw [ite_eq_left hcond, mul_one]
    have hP1 : ∀ ℓ ∈ ab.1, ℓ ∣ P := (prod_prime_dvd_iff hPA P).mp hcond.1
    have hQ1 : ∀ ℓ ∈ ab.2, ℓ ∣ Q := (prod_prime_dvd_iff hPB Q).mp hcond.2
    have hp1 : ∏ ℓ ∈ ab.1 \ ab.2, (if ℓ ∣ P then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun ℓ hℓ => ite_eq_left (hP1 ℓ (Finset.mem_sdiff.mp hℓ).1)
    have hp2 : ∏ ℓ ∈ ab.2 \ ab.1, (if ℓ ∣ Q then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun ℓ hℓ => ite_eq_left (hQ1 ℓ (Finset.mem_sdiff.mp hℓ).1)
    have hp3 : ∏ ℓ ∈ ab.1 ∩ ab.2, (if ℓ ∣ P ∧ ℓ ∣ Q then (-1 : ℝ) else 0) =
        (-1 : ℝ) ^ (ab.1 ∩ ab.2).card := by
      calc (∏ ℓ ∈ ab.1 ∩ ab.2, if ℓ ∣ P ∧ ℓ ∣ Q then (-1 : ℝ) else 0)
          = ∏ _ℓ ∈ ab.1 ∩ ab.2, (-1 : ℝ) := Finset.prod_congr rfl fun ℓ hℓ =>
              ite_eq_left ⟨hP1 ℓ (Finset.mem_inter.mp hℓ).1, hQ1 ℓ (Finset.mem_inter.mp hℓ).2⟩
        _ = (-1 : ℝ) ^ (ab.1 ∩ ab.2).card := Finset.prod_const _
    rw [hp1, hp2, hp3]; ring
  · rw [ite_eq_right hcond, mul_zero]
    rw [prod_prime_dvd_iff hPA P, prod_prime_dvd_iff hPB Q] at hcond
    by_cases hAllA : ∀ ℓ ∈ ab.1, ℓ ∣ P
    · have hNotB : ¬ ∀ ℓ ∈ ab.2, ℓ ∣ Q := fun h => hcond ⟨hAllA, h⟩
      push Not at hNotB
      obtain ⟨ℓ, hℓB, hndQ⟩ := hNotB
      by_cases hℓA : ℓ ∈ ab.1
      · have hz : ∏ x ∈ ab.1 ∩ ab.2, (if x ∣ P ∧ x ∣ Q then (-1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hℓA, hℓB⟩)
            (ite_eq_right (fun h => hndQ h.2))
        rw [hz, mul_zero]
      · have hz : ∏ x ∈ ab.2 \ ab.1, (if x ∣ Q then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hℓB, hℓA⟩) (ite_eq_right hndQ)
        rw [hz, mul_zero, zero_mul]
    · push Not at hAllA
      obtain ⟨ℓ, hℓA, hndP⟩ := hAllA
      by_cases hℓB : ℓ ∈ ab.2
      · have hz : ∏ x ∈ ab.1 ∩ ab.2, (if x ∣ P ∧ x ∣ Q then (-1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hℓA, hℓB⟩)
            (ite_eq_right (fun h => hndP h.1))
        rw [hz, mul_zero]
      · have hz : ∏ x ∈ ab.1 \ ab.2, (if x ∣ P then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hℓA, hℓB⟩) (ite_eq_right hndP)
        rw [hz, zero_mul, zero_mul]

lemma sum_triPairs_density {m : ℕ} (hm : Squarefree m) :
    (∑ ab ∈ triPairs m.primeFactors,
      (-1 : ℝ) ^ (ab.1 ∩ ab.2).card * (2 : ℝ) ^ m.primeFactors.card *
        (1 / (((∏ ℓ ∈ ab.1 \ ab.2, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ ab.1 ∩ ab.2, ℓ : ℕ) : ℝ) ^ 2)) *
        (((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ).totient : ℝ) /
          ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ) : ℝ) ^ 2)) =
      quadDensity m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hP : ∀ ℓ ∈ m.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  rw [quadDensity_apply, quadDensityFun, ite_eq_right hm0]
  have heq : (∏ ℓ ∈ m.primeFactors, (4 / (ℓ : ℝ) - 4 / (ℓ : ℝ) ^ 2)) =
      ∏ ℓ ∈ m.primeFactors, (2 / (ℓ : ℝ) + 2 * ((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 2 + -(2 / (ℓ : ℝ) ^ 2)) := by
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (hP ℓ hℓ).ne_zero
    field_simp [hℓ0]
    ring
  rw [heq, prod_triPairs]
  apply Finset.sum_congr rfl
  intro ab hab
  have hB : ab.2 ⊆ m.primeFactors := (mem_triPairs.mp hab).2.1
  have hU : ab.1 ∪ ab.2 = m.primeFactors := (mem_triPairs.mp hab).2.2
  have hcard : (ab.1 \ ab.2).card + (ab.2 \ ab.1).card + (ab.1 ∩ ab.2).card = m.primeFactors.card := by
    have h1 : ab.1 \ ab.2 ∪ ab.1 ∩ ab.2 = ab.1 := Finset.sdiff_union_inter ab.1 ab.2
    have h2 : Disjoint (ab.1 \ ab.2) (ab.1 ∩ ab.2) := Finset.disjoint_sdiff_inter ab.1 ab.2
    have h3 : ab.1 ∪ ab.2 \ ab.1 = ab.1 ∪ ab.2 := Finset.union_sdiff_self_eq_union
    have h4 : Disjoint ab.1 (ab.2 \ ab.1) := Finset.disjoint_sdiff
    have hc1 := Finset.card_union_of_disjoint h2
    have hc2 := Finset.card_union_of_disjoint h4
    rw [h1] at hc1
    rw [h3, hU] at hc2
    omega
  have hVprime : ∀ ℓ ∈ ab.2 \ ab.1, ℓ.Prime := fun ℓ hℓ => hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1)
  have htot : ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ).totient : ℝ) =
      ∏ ℓ ∈ ab.2 \ ab.1, ((ℓ : ℝ) - 1) := by
    rw [prod_prime_totient hVprime, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    exact Nat.cast_sub (hVprime ℓ hℓ).one_le
  have h1 : (∏ ℓ ∈ ab.1 \ ab.2, (2 : ℝ) / (ℓ : ℝ)) =
      (2 : ℝ) ^ (ab.1 \ ab.2).card / ((∏ ℓ ∈ ab.1 \ ab.2, ℓ : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  have h2 : (∏ ℓ ∈ ab.2 \ ab.1, 2 * ((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 2) =
      (2 : ℝ) ^ (ab.2 \ ab.1).card * ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ).totient : ℝ) /
        ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ) : ℝ) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, htot,
      Finset.prod_pow, Nat.cast_prod]
  have h3 : (∏ ℓ ∈ ab.1 ∩ ab.2, -((2 : ℝ) / (ℓ : ℝ) ^ 2)) =
      (-1 : ℝ) ^ (ab.1 ∩ ab.2).card * (2 : ℝ) ^ (ab.1 ∩ ab.2).card /
        ((∏ ℓ ∈ ab.1 ∩ ab.2, ℓ : ℕ) : ℝ) ^ 2 := by
    have hneg : (∏ ℓ ∈ ab.1 ∩ ab.2, -((2 : ℝ) / (ℓ : ℝ) ^ 2)) =
        ∏ ℓ ∈ ab.1 ∩ ab.2, ((-1 : ℝ) * ((2 : ℝ) / (ℓ : ℝ) ^ 2)) := by
      apply Finset.prod_congr rfl; intro _ _; ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_pow, Nat.cast_prod]
    ring
  rw [h1, h2, h3, ← hcard, pow_add, pow_add]
  ring

/-! #### Unit and CRT helpers -/

def unitInv {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : R :=
  ((hu.unit⁻¹ : Rˣ) : R)

lemma unitInv_isUnit {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : IsUnit (unitInv hu) :=
  hu.unit⁻¹.isUnit

lemma mul_unitInv {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : u * unitInv hu = 1 := by
  unfold unitInv
  have h : (hu.unit : R) * ((hu.unit⁻¹ : Rˣ) : R) = 1 := Units.mul_inv hu.unit
  rwa [hu.unit_spec] at h

lemma unitInv_mul {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : unitInv hu * u = 1 := by
  rw [mul_comm]; exact mul_unitInv hu

lemma isUnit_mul_eq_zero {R : Type*} [CommRing R] {u x : R} (hu : IsUnit u) (h : u * x = 0) :
    x = 0 := by
  calc x = (unitInv hu * u) * x := by rw [unitInv_mul hu, one_mul]
    _ = unitInv hu * (u * x) := by ring
    _ = 0 := by rw [h, mul_zero]

lemma chineseRemainder_fst_nat {a b : ℕ} (hab : a.Coprime b) (k : ℕ) :
    (ZMod.chineseRemainder hab (k : ZMod (a * b))).1 = (k : ZMod a) := by
  simp [map_natCast]

lemma chineseRemainder_snd_nat {a b : ℕ} (hab : a.Coprime b) (k : ℕ) :
    (ZMod.chineseRemainder hab (k : ZMod (a * b))).2 = (k : ZMod b) := by
  simp [map_natCast]

lemma chineseRemainder_fst_int {a b : ℕ} (hab : a.Coprime b) (k : ℤ) :
    (ZMod.chineseRemainder hab (k : ZMod (a * b))).1 = (k : ZMod a) := by
  simp [map_intCast]

lemma chineseRemainder_snd_int {a b : ℕ} (hab : a.Coprime b) (k : ℤ) :
    (ZMod.chineseRemainder hab (k : ZMod (a * b))).2 = (k : ZMod b) := by
  simp [map_intCast]

def negOneRoots (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun r : ZMod m => r ^ 2 = -1)

lemma card_negOneRoots_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (negOneRoots p).card = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  have hi2 : i ^ 2 = -1 := by rw [sq]; exact hi.symm
  have hne : i ≠ -i := by
    intro h
    have h2i : (2 : ZMod p) * i = 0 := by linear_combination h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have h2 : 2 ≤ p := hp.two_le
      omega
    have hi0 : i = 0 := (mul_eq_zero.mp h2i).resolve_left h2ne
    rw [hi0, zero_pow (by norm_num)] at hi2
    have h10 : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -(-1) := by ring
        _ = -0 := by rw [← hi2]
        _ = 0 := by ring
    exact one_ne_zero h10
  have hset : negOneRoots p = {i, -i} := by
    ext r
    simp only [negOneRoots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr
      have hfac : (r - i) * (r + i) = 0 := by
        calc (r - i) * (r + i) = r ^ 2 - i ^ 2 := by ring
          _ = (-1) - (-1) := by rw [hr, hi2]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl)
      · exact hi2
      · rw [neg_sq]; exact hi2
  rw [hset, Finset.card_pair hne]

lemma card_negOneRoots_mul {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : m₁.Coprime m₂) :
    (negOneRoots (m₁ * m₂)).card = (negOneRoots m₁).card * (negOneRoots m₂).card := by
  rw [← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [negOneRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hr ⊢
    have h := congrArg e hr
    rw [map_pow, map_neg, map_one] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · intro r₁ _ r₂ _ h
    exact e.injective h
  · intro p hp
    simp only [negOneRoots, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [negOneRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, map_neg, map_one, e.apply_symm_apply]
    exact Prod.ext hp.1 hp.2

lemma card_negOneRoots_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    (negOneRoots a).card = (negOneRoots b).card := by
  subst h; rfl

lemma card_negOneRoots_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1)
    (hpos : 0 < ∏ p ∈ S, p) :
    haveI : NeZero (∏ p ∈ S, p) := ⟨hpos.ne'⟩
    (negOneRoots (∏ p ∈ S, p)).card = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hset : negOneRoots 1 = {0} := by
      ext r
      simp only [negOneRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim r 0, fun _ => Subsingleton.elim _ _⟩
    simp [hset]
  | @insert a S ha ih =>
    have haP : a.Prime := (hS a (Finset.mem_insert_self a S)).1
    have ha4 : a % 4 = 1 := (hS a (Finset.mem_insert_self a S)).2
    have hS' : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hSpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS' p hp).1.pos
    have : NeZero a := ⟨haP.ne_zero⟩
    have : NeZero (∏ p ∈ S, p) := ⟨hSpos.ne'⟩
    have : NeZero (∏ p ∈ insert a S, p) := ⟨hpos.ne'⟩
    have hcop : a.Coprime (∏ p ∈ S, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes haP (hS' p hp).1).mpr (fun h => ha (h ▸ hp))
    have h1 := card_negOneRoots_prime haP ha4
    have h2 := ih hS' hSpos
    have hmul : (negOneRoots (a * ∏ p ∈ S, p)).card =
        (negOneRoots a).card * (negOneRoots (∏ p ∈ S, p)).card :=
      card_negOneRoots_mul hcop
    rw [card_negOneRoots_congr (Finset.prod_insert ha), hmul, h1, h2,
      Finset.card_insert_of_notMem ha, pow_succ']

lemma card_negOneRoots {m : ℕ} [NeZero m] (hm : Squarefree m)
    (h4 : ∀ p ∈ m.primeFactors, p % 4 = 1) :
    (negOneRoots m).card = 2 ^ m.primeFactors.card := by
  have hmprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  have hS : ∀ p ∈ m.primeFactors, p.Prime ∧ p % 4 = 1 :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h4 p hp⟩
  have hpos : 0 < ∏ p ∈ m.primeFactors, p := by rw [hmprod]; exact NeZero.pos m
  have : NeZero (∏ p ∈ m.primeFactors, p) := ⟨hpos.ne'⟩
  rw [← card_negOneRoots_congr hmprod]
  exact card_negOneRoots_prod m.primeFactors hS hpos

lemma isUnit_sign_zmod (n : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) : IsUnit (s : ZMod n) := by
  rcases hs with rfl | rfl
  · simp
  · exact isUnit_iff_exists_inv.mpr ⟨(-1 : ZMod n), by ring⟩

def rootSlice (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (u v w r : ℕ) (d₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico A₁ (A₁ + L₁) ×ˢ Finset.Ico A₂ (A₂ + L₂)).filter fun p =>
    p.1 % (u * w) = (r * b) % (u * w) ∧
    p.2 % w = d₀ ∧
    (((p.1 : ℤ) - (r : ℤ) * (b : ℤ)) * (p.2 : ℤ) : ZMod (b * v)) = (s : ZMod (b * v))

def rootTargetD (w b r : ℕ) (s : ℤ) (hu : IsUnit ((2 : ZMod w) * (r : ZMod w) * (b : ZMod w))) : ℕ :=
  ((s : ZMod w) * unitInv hu).val

lemma rootTargetD_lt {w b r : ℕ} [NeZero w] (s : ℤ)
    (hu : IsUnit ((2 : ZMod w) * (r : ZMod w) * (b : ZMod w))) :
    rootTargetD w b r s hu < w :=
  ZMod.val_lt _

lemma rootTargetD_iff {w b r d : ℕ} [NeZero w] {s : ℤ}
    (hu : IsUnit ((2 : ZMod w) * (r : ZMod w) * (b : ZMod w))) :
    d % w = rootTargetD w b r s hu ↔
      (2 : ZMod w) * (r : ZMod w) * (b : ZMod w) * (d : ZMod w) = (s : ZMod w) := by
  have hlt := rootTargetD_lt s hu
  have h1 : d % w = rootTargetD w b r s hu ↔ (d : ZMod w) = (s : ZMod w) * unitInv hu := by
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.natCast_eq_natCast_iff']
    simp [rootTargetD]
  rw [h1]
  have hmul : ((2 : ZMod w) * (r : ZMod w) * (b : ZMod w)) * unitInv hu = 1 := mul_unitInv hu
  constructor
  · intro hd
    rw [hd]
    calc (2 : ZMod w) * (r : ZMod w) * (b : ZMod w) * ((s : ZMod w) * unitInv hu)
        = (s : ZMod w) * (((2 : ZMod w) * (r : ZMod w) * (b : ZMod w)) * unitInv hu) := by ring
      _ = (s : ZMod w) := by rw [hmul, mul_one]
  · intro heq
    calc (d : ZMod w) = (((2 : ZMod w) * (r : ZMod w) * (b : ZMod w)) * unitInv hu) *
          (d : ZMod w) := by rw [hmul, one_mul]
      _ = ((2 : ZMod w) * (r : ZMod w) * (b : ZMod w) * (d : ZMod w)) * unitInv hu := by ring
      _ = (s : ZMod w) * unitInv hu := by rw [heq]

lemma zmod_sq_add_sq_eq_zero_iff_dvd (n : ℕ) (x : ℤ) (y : ℕ) :
    (n : ℕ) ∣ x.natAbs ^ 2 + y ^ 2 ↔ ((x : ZMod n) ^ 2 + (y : ZMod n) ^ 2 = 0) := by
  have h1 : (n : ℕ) ∣ x.natAbs ^ 2 + y ^ 2 ↔ (n : ℤ) ∣ x ^ 2 + (y : ℤ) ^ 2 := by
    have heq : ((x.natAbs ^ 2 + y ^ 2 : ℕ) : ℤ) = x ^ 2 + (y : ℤ) ^ 2 := by
      push_cast; rw [sq_abs]
    rw [← heq]
    exact Int.ofNat_dvd.symm
  rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

lemma isUnit_two_r_b {w b m : ℕ} [NeZero m] (hwm : w ∣ m)
    (hm4 : ∀ p ∈ m.primeFactors, p % 4 = 1) (hbm : m.Coprime b)
    {r : ZMod m} (hr : r ∈ negOneRoots m) :
    IsUnit ((2 : ZMod w) * (r.val : ZMod w) * (b : ZMod w)) := by
  have h2m : Nat.Coprime 2 m := by
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ?_
    have hmem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, NeZero.ne m⟩
    have := hm4 2 hmem
    omega
  have h2w : Nat.Coprime 2 w := h2m.coprime_dvd_right hwm
  have hbw : Nat.Coprime b w := hbm.symm.coprime_dvd_right hwm
  have hu2 : IsUnit (2 : ZMod w) := (ZMod.isUnit_iff_coprime 2 w).mpr h2w
  have hub : IsUnit (b : ZMod w) := (ZMod.isUnit_iff_coprime b w).mpr hbw
  have hr2m : (r : ZMod m) ^ 2 = -1 := (Finset.mem_filter.mp hr).2
  have hr2w : (r.val : ZMod w) ^ 2 = -1 := by
    have hcast : ZMod.castHom hwm (ZMod w) (r ^ 2) = ZMod.castHom hwm (ZMod w) (-1) :=
      congrArg _ hr2m
    simp only [map_pow, map_neg, map_one] at hcast
    have hval : ZMod.castHom hwm (ZMod w) r = (r.val : ZMod w) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      rw [map_natCast]
    rwa [hval] at hcast
  have hur : IsUnit (r.val : ZMod w) :=
    isUnit_iff_exists_inv.mpr ⟨-(r.val : ZMod w), by linear_combination -hr2w⟩
  exact (hu2.mul hur).mul hub

/-- Exact root decomposition of a tripartition slice into pairwise-disjoint `rootSlice` fibers. -/
lemma card_filter_triPair_eq_sum_roots
    (A₁ L₁ A₂ L₂ b : ℕ) (hb : 0 < b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    {m : ℕ} [NeZero m] (hm : Squarefree m) (hm4 : ∀ p ∈ m.primeFactors, p % 4 = 1)
    (hbm : m.Coprime b) (ab : Finset ℕ × Finset ℕ) (hab : ab ∈ triPairs m.primeFactors) :
    let u := ∏ ℓ ∈ ab.1 \ ab.2, ℓ
    let v := ∏ ℓ ∈ ab.2 \ ab.1, ℓ
    let w := ∏ ℓ ∈ ab.1 ∩ ab.2, ℓ
    ((quadFiber A₁ L₁ A₂ L₂ b s).filter fun p =>
      (u * w) ∣ (p.1 ^ 2 + b ^ 2) ∧
      (v * w) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)).card =
      ∑ r ∈ (negOneRoots m).attach,
        (rootSlice A₁ L₁ A₂ L₂ b s u v w r.1.val
          (rootTargetD w b r.1.val s
            (isUnit_two_r_b
              (by
                have hA := (mem_triPairs.mp hab).1
                have hW : ab.1 ∩ ab.2 ⊆ m.primeFactors :=
                  Finset.inter_subset_left.trans hA
                rw [← Nat.prod_primeFactors_of_squarefree hm]
                exact Finset.prod_dvd_prod_of_subset _ _ _ hW)
              hm4 hbm r.2))).card := by
  classical
  dsimp only
  set u := ∏ ℓ ∈ ab.1 \ ab.2, ℓ
  set v := ∏ ℓ ∈ ab.2 \ ab.1, ℓ
  set w := ∏ ℓ ∈ ab.1 ∩ ab.2, ℓ
  have hP : ∀ ℓ ∈ m.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hA : ab.1 ⊆ m.primeFactors := (mem_triPairs.mp hab).1
  have hB : ab.2 ⊆ m.primeFactors := (mem_triPairs.mp hab).2.1
  have hU : ab.1 ∪ ab.2 = m.primeFactors := (mem_triPairs.mp hab).2.2
  have hmprod : ∏ ℓ ∈ m.primeFactors, ℓ = m := Nat.prod_primeFactors_of_squarefree hm
  have huw_eq : u * w = ∏ ℓ ∈ ab.1, ℓ := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter ab.1 ab.2), Finset.sdiff_union_inter]
  have hvw_eq : v * w = ∏ ℓ ∈ ab.2, ℓ := by
    have hw_comm : w = ∏ ℓ ∈ ab.2 ∩ ab.1, ℓ := by dsimp only [w]; rw [Finset.inter_comm]
    rw [hw_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter ab.2 ab.1),
      Finset.sdiff_union_inter]
  have hm_eq : (u * w) * v = m := by
    rw [huw_eq, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, hU,
      hmprod]
  have hwm : w ∣ m := by
    rw [← hm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left w u) v
  have huwm : u * w ∣ m := ⟨v, hm_eq.symm⟩
  have hvm : v ∣ m := ⟨u * w, by rw [mul_comm, hm_eq]⟩
  have huw_pos : 0 < u * w := by
    rw [huw_eq]; exact Finset.prod_pos fun ℓ hℓ => (hP ℓ (hA hℓ)).pos
  have hv_pos : 0 < v := Finset.prod_pos fun ℓ hℓ => (hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1)).pos
  have hw_pos : 0 < w := Finset.prod_pos fun ℓ hℓ => (hP ℓ (hA (Finset.mem_inter.mp hℓ).1)).pos
  have : NeZero (u * w) := ⟨huw_pos.ne'⟩
  have : NeZero v := ⟨hv_pos.ne'⟩
  have : NeZero w := ⟨hw_pos.ne'⟩
  have : NeZero (b * v) := ⟨(Nat.mul_pos hb hv_pos).ne'⟩
  have hcop_uw_v : (u * w).Coprime v := by
    rw [huw_eq]
    exact prod_coprime_of_disjoint (fun ℓ hℓ => hP ℓ (hA hℓ))
      (fun ℓ hℓ => hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1)) Finset.disjoint_sdiff
  have hcop_v_w : v.Coprime w :=
    prod_coprime_of_disjoint (fun ℓ hℓ => hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1))
      (fun ℓ hℓ => hP ℓ (hA (Finset.mem_inter.mp hℓ).1))
      (Finset.disjoint_left.mpr fun ℓ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1)
  have hcop_b_uw : b.Coprime (u * w) := hbm.symm.coprime_dvd_right huwm
  have hcop_b_v : b.Coprime v := hbm.symm.coprime_dvd_right hvm
  have hcop_b_w : b.Coprime w := hbm.symm.coprime_dvd_right hwm
  let d0Of (r : {x // x ∈ negOneRoots m}) : ℕ :=
    rootTargetD w b r.1.val s (isUnit_two_r_b hwm hm4 hbm r.2)
  let slice (r : {x // x ∈ negOneRoots m}) : Finset (ℕ × ℕ) :=
    rootSlice A₁ L₁ A₂ L₂ b s u v w r.1.val (d0Of r)
  let LHS := (quadFiber A₁ L₁ A₂ L₂ b s).filter fun p =>
    (u * w) ∣ (p.1 ^ 2 + b ^ 2) ∧
    (v * w) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)
  have hmem_slice_to_LHS : ∀ r : {x // x ∈ negOneRoots m}, ∀ p ∈ slice r, p ∈ LHS := by
    intro r p hp
    simp only [slice, rootSlice, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨hpIJ, hmod1, hmod2, hbv⟩ := hp
    have hr2m : r.1 ^ 2 = -1 := (Finset.mem_filter.mp r.2).2
    have hrcast : ∀ {k : ℕ} (hkm : k ∣ m), (r.1.val : ZMod k) ^ 2 = -1 := by
      intro k hkm
      have h := congrArg (ZMod.castHom hkm (ZMod k)) hr2m
      simp only [map_pow, map_neg, map_one] at h
      have hval : ZMod.castHom hkm (ZMod k) r.1 = (r.1.val : ZMod k) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val r.1]
        rw [map_natCast]
      rwa [hval] at h
    have hb_dvd : (b : ℤ) ∣ ((p.1 : ℤ) * (p.2 : ℤ) - s) := by
      have hproj := congrArg (ZMod.castHom (dvd_mul_right b v) (ZMod b)) hbv
      simp only [map_mul, map_sub, map_intCast, map_natCast, Int.cast_natCast,
        ZMod.natCast_self, mul_zero, sub_zero] at hproj
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination hproj
    set c : ℤ := ((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)
    have hbc : (b : ℤ) * c = (p.1 : ℤ) * (p.2 : ℤ) - s := Int.mul_ediv_cancel' hb_dvd
    have ha_uw : (p.1 : ZMod (u * w)) = (r.1.val : ZMod (u * w)) * (b : ZMod (u * w)) := by
      have h := (ZMod.natCast_eq_natCast_iff' p.1 (r.1.val * b) (u * w)).mpr hmod1
      simpa only [Nat.cast_mul] using h
    have hdvd_p : (u * w) ∣ (p.1 ^ 2 + b ^ 2) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ha_uw]
      have hr2 := hrcast huwm
      linear_combination (b : ZMod (u * w)) ^ 2 * hr2
    have hdvd_qv : v ∣ (c.natAbs ^ 2 + p.2 ^ 2) := by
      rw [zmod_sq_add_sq_eq_zero_iff_dvd]
      have hproj := congrArg (ZMod.castHom (dvd_mul_left v b) (ZMod v)) hbv
      simp only [map_mul, map_sub, map_intCast, map_natCast, Int.cast_natCast] at hproj
      have hbc_v : (b : ZMod v) * (c : ZMod v) = (p.1 : ZMod v) * (p.2 : ZMod v) - (s : ZMod v) := by
        have hc := congrArg (Int.cast (R := ZMod v)) hbc
        simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
      have hbc_eq : (b : ZMod v) * ((c : ZMod v) - (r.1.val : ZMod v) * (p.2 : ZMod v)) = 0 := by
        linear_combination hbc_v + hproj
      have hubv : IsUnit (b : ZMod v) := (ZMod.isUnit_iff_coprime b v).mpr hcop_b_v
      have hcv : (c : ZMod v) = (r.1.val : ZMod v) * (p.2 : ZMod v) :=
        sub_eq_zero.mp (isUnit_mul_eq_zero hubv hbc_eq)
      rw [hcv]
      have hr2 := hrcast hvm
      linear_combination (p.2 : ZMod v) ^ 2 * hr2
    have hdvd_qw : w ∣ (c.natAbs ^ 2 + p.2 ^ 2) := by
      rw [zmod_sq_add_sq_eq_zero_iff_dvd]
      have h2rbd : (2 : ZMod w) * (r.1.val : ZMod w) * (b : ZMod w) * (p.2 : ZMod w) =
          (s : ZMod w) := (rootTargetD_iff (isUnit_two_r_b hwm hm4 hbm r.2)).mp hmod2
      have haw : (p.1 : ZMod w) = (r.1.val : ZMod w) * (b : ZMod w) := by
        have h := congrArg (ZMod.castHom (dvd_mul_left w u) (ZMod w)) ha_uw
        simpa only [map_mul, map_natCast] using h
      have hbc_w : (b : ZMod w) * (c : ZMod w) = (p.1 : ZMod w) * (p.2 : ZMod w) - (s : ZMod w) := by
        have hc := congrArg (Int.cast (R := ZMod w)) hbc
        simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
      have hbc_eq : (b : ZMod w) * ((c : ZMod w) + (r.1.val : ZMod w) * (p.2 : ZMod w)) = 0 := by
        linear_combination hbc_w + (p.2 : ZMod w) * haw + h2rbd
      have hubw : IsUnit (b : ZMod w) := (ZMod.isUnit_iff_coprime b w).mpr hcop_b_w
      have hcw : (c : ZMod w) = -(r.1.val : ZMod w) * (p.2 : ZMod w) := by
        have h0 := isUnit_mul_eq_zero hubw hbc_eq
        linear_combination h0
      rw [hcw]
      have hr2 := hrcast hwm
      linear_combination (p.2 : ZMod w) ^ 2 * hr2
    have hdvd_q : (v * w) ∣ (c.natAbs ^ 2 + p.2 ^ 2) :=
      hcop_v_w.mul_dvd_of_dvd_of_dvd hdvd_qv hdvd_qw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpIJ, hb_dvd⟩, hdvd_p, hdvd_q⟩
  have hLHS_exists_unique : ∀ p ∈ LHS, ∃! r : {x // x ∈ negOneRoots m}, p ∈ slice r := by
    intro p hp
    simp only [LHS, quadFiber, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hpIJ, hb_dvd⟩, hdvd_p, hdvd_q⟩ := hp
    set c : ℤ := ((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)
    have hbc : (b : ℤ) * c = (p.1 : ℤ) * (p.2 : ℤ) - s := Int.mul_ediv_cancel' hb_dvd
    have hub_uw : IsUnit (b : ZMod (u * w)) := (ZMod.isUnit_iff_coprime b (u * w)).mpr hcop_b_uw
    let r1 : ZMod (u * w) := (p.1 : ZMod (u * w)) * unitInv hub_uw
    have hr1_eq : (p.1 : ZMod (u * w)) = r1 * (b : ZMod (u * w)) := by
      dsimp only [r1]
      rw [mul_assoc, unitInv_mul hub_uw, mul_one]
    have hr1_sq : r1 ^ 2 = -1 := by
      have hp0 : (p.1 : ZMod (u * w)) ^ 2 + (b : ZMod (u * w)) ^ 2 = 0 := by
        have h := (ZMod.natCast_eq_zero_iff (p.1 ^ 2 + b ^ 2) (u * w)).mpr hdvd_p
        simpa only [Nat.cast_add, Nat.cast_pow] using h
      rw [hr1_eq] at hp0
      have hfac : (b : ZMod (u * w)) ^ 2 * (r1 ^ 2 + 1) = 0 := by linear_combination hp0
      have h0 := isUnit_mul_eq_zero (hub_uw.pow 2) hfac
      linear_combination h0
    have hud_v : IsUnit (p.2 : ZMod v) := by
      rw [ZMod.isUnit_iff_coprime]
      by_contra hnc
      have hgcd : 1 < Nat.gcd p.2 v := by
        have hpos : 0 < Nat.gcd p.2 v := Nat.gcd_pos_of_pos_right p.2 hv_pos
        have : Nat.gcd p.2 v ≠ 1 := hnc
        omega
      obtain ⟨ℓ, hℓP, hℓg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd p.2 v ≠ 1)
      have hℓd : ℓ ∣ p.2 := hℓg.trans (Nat.gcd_dvd_left p.2 v)
      have hℓv : ℓ ∣ v := hℓg.trans (Nat.gcd_dvd_right p.2 v)
      have hℓq : ℓ ∣ c.natAbs ^ 2 + p.2 ^ 2 :=
        (hℓv.trans (dvd_mul_right v w)).trans hdvd_q
      have hℓc2 : ℓ ∣ c.natAbs ^ 2 :=
        (Nat.dvd_add_left (dvd_pow hℓd (by norm_num))).mp hℓq
      have hℓc : ℓ ∣ c.natAbs := hℓP.dvd_of_dvd_pow hℓc2
      have hℓcZ : (ℓ : ℤ) ∣ c := Int.ofNat_dvd_left.mpr hℓc
      have hℓdZ : (ℓ : ℤ) ∣ (p.2 : ℤ) := Int.ofNat_dvd.mpr hℓd
      have hℓs : (ℓ : ℤ) ∣ s := by
        have heq : s = (p.1 : ℤ) * (p.2 : ℤ) - (b : ℤ) * c := by linarith
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hℓdZ _) (dvd_mul_of_dvd_right hℓcZ _)
      have hℓ1 : ℓ ∣ 1 := by
        rcases hs with rfl | rfl
        · exact Int.ofNat_dvd.mp hℓs
        · exact Int.ofNat_dvd.mp (dvd_neg.mp hℓs)
      have := hℓP.two_le
      have := Nat.le_of_dvd one_pos hℓ1
      omega
    let r2 : ZMod v := (c : ZMod v) * unitInv hud_v
    have hr2_eq : (c : ZMod v) = r2 * (p.2 : ZMod v) := by
      dsimp only [r2]
      rw [mul_assoc, unitInv_mul hud_v, mul_one]
    have hr2_sq : r2 ^ 2 = -1 := by
      have hq0 : (c : ZMod v) ^ 2 + (p.2 : ZMod v) ^ 2 = 0 :=
        (zmod_sq_add_sq_eq_zero_iff_dvd v c p.2).mp ((dvd_mul_right v w).trans hdvd_q)
      rw [hr2_eq] at hq0
      have hfac : (p.2 : ZMod v) ^ 2 * (r2 ^ 2 + 1) = 0 := by linear_combination hq0
      have h0 := isUnit_mul_eq_zero (hud_v.pow 2) hfac
      linear_combination h0
    let e := (ZMod.ringEquivCongr hm_eq.symm).trans (ZMod.chineseRemainder hcop_uw_v)
    have he_fst : ∀ x : ZMod m, (e x).1 = (x.val : ZMod (u * w)) := by
      intro x
      dsimp only [e]
      rw [RingEquiv.trans_apply]
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast, chineseRemainder_fst_nat]
    have he_snd : ∀ x : ZMod m, (e x).2 = (x.val : ZMod v) := by
      intro x
      dsimp only [e]
      rw [RingEquiv.trans_apply]
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast, chineseRemainder_snd_nat]
    let r0 : ZMod m := e.symm (r1, r2)
    have hr0_mem : r0 ∈ negOneRoots m := by
      simp only [negOneRoots, Finset.mem_filter, Finset.mem_univ, true_and]
      apply e.injective
      rw [map_pow, map_neg, map_one, e.apply_symm_apply]
      exact Prod.ext hr1_sq hr2_sq
    have hr0_uw : (r0.val : ZMod (u * w)) = r1 := by
      rw [← he_fst r0]; simp [r0]
    have hr0_v : (r0.val : ZMod v) = r2 := by
      rw [← he_snd r0]; simp [r0]
    refine ⟨⟨r0, hr0_mem⟩, ?_, ?_⟩
    · simp only [slice, rootSlice, Finset.mem_filter, Finset.mem_product]
      refine ⟨hpIJ, ?_, ?_, ?_⟩
      · apply (ZMod.natCast_eq_natCast_iff' p.1 (r0.val * b) (u * w)).mp
        rw [Nat.cast_mul, hr0_uw, hr1_eq]
      · rw [rootTargetD_iff]
        have hr0_w : (r0.val : ZMod w) ^ 2 = -1 := by
          have h := congrArg (ZMod.castHom (dvd_mul_left w u) (ZMod w)) hr1_sq
          have hv1 : ZMod.castHom (dvd_mul_left w u) (ZMod w) r1 = (r0.val : ZMod w) := by
            rw [← hr0_uw, map_natCast]
          simpa only [map_pow, map_neg, map_one, hv1] using h
        have ha_w : (p.1 : ZMod w) = (r0.val : ZMod w) * (b : ZMod w) := by
          have h := congrArg (ZMod.castHom (dvd_mul_left w u) (ZMod w)) hr1_eq
          have hv1 : ZMod.castHom (dvd_mul_left w u) (ZMod w) r1 = (r0.val : ZMod w) := by
            rw [← hr0_uw, map_natCast]
          simpa only [map_mul, map_natCast, hv1] using h
        have hbc_w : (b : ZMod w) * (c : ZMod w) = (p.1 : ZMod w) * (p.2 : ZMod w) - (s : ZMod w) := by
          have hc := congrArg (Int.cast (R := ZMod w)) hbc
          simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
        have hq0_w : (c : ZMod w) ^ 2 + (p.2 : ZMod w) ^ 2 = 0 :=
          (zmod_sq_add_sq_eq_zero_iff_dvd w c p.2).mp ((dvd_mul_left w v).trans hdvd_q)
        have hs_eq : (s : ZMod w) =
            (b : ZMod w) * ((r0.val : ZMod w) * (p.2 : ZMod w) - (c : ZMod w)) := by
          calc (s : ZMod w) = (p.1 : ZMod w) * (p.2 : ZMod w) - (b : ZMod w) * (c : ZMod w) := by
                linear_combination hbc_w
            _ = (r0.val : ZMod w) * (b : ZMod w) * (p.2 : ZMod w) - (b : ZMod w) * (c : ZMod w) := by
                rw [ha_w]
            _ = _ := by ring
        have hprod0 : (s : ZMod w) * ((r0.val : ZMod w) * (p.2 : ZMod w) + (c : ZMod w)) = 0 := by
          calc (s : ZMod w) * ((r0.val : ZMod w) * (p.2 : ZMod w) + (c : ZMod w))
              = (b : ZMod w) * ((r0.val : ZMod w) * (p.2 : ZMod w) - (c : ZMod w)) *
                  ((r0.val : ZMod w) * (p.2 : ZMod w) + (c : ZMod w)) := by rw [hs_eq]
            _ = (b : ZMod w) * ((r0.val : ZMod w) ^ 2 * (p.2 : ZMod w) ^ 2 - (c : ZMod w) ^ 2) := by
                  ring
            _ = (b : ZMod w) * (-((c : ZMod w) ^ 2 + (p.2 : ZMod w) ^ 2)) := by rw [hr0_w]; ring
            _ = 0 := by rw [hq0_w]; ring
        have hcw : (r0.val : ZMod w) * (p.2 : ZMod w) + (c : ZMod w) = 0 :=
          isUnit_mul_eq_zero (isUnit_sign_zmod w s hs) hprod0
        linear_combination -hs_eq + (b : ZMod w) * hcw
      · apply (ZMod.chineseRemainder hcop_b_v).injective
        have hrew : ((((p.1 : ℤ) - (r0.val : ℤ) * (b : ℤ)) * (p.2 : ℤ) : ZMod (b * v))) =
            ((((p.1 : ℤ) - (r0.val : ℤ) * (b : ℤ)) * (p.2 : ℤ) : ℤ) : ZMod (b * v)) := by
          push_cast; rfl
        rw [hrew]
        apply Prod.ext
        · rw [chineseRemainder_fst_int, chineseRemainder_fst_int]
          have hbc_b : (b : ZMod b) * (c : ZMod b) = (p.1 : ZMod b) * (p.2 : ZMod b) - (s : ZMod b) := by
            have hc := congrArg (Int.cast (R := ZMod b)) hbc
            simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
          push_cast
          simp only [ZMod.natCast_self, zero_mul, mul_zero, sub_zero] at hbc_b ⊢
          linear_combination -hbc_b
        · rw [chineseRemainder_snd_int, chineseRemainder_snd_int]
          have hbc_v : (b : ZMod v) * (c : ZMod v) = (p.1 : ZMod v) * (p.2 : ZMod v) - (s : ZMod v) := by
            have hc := congrArg (Int.cast (R := ZMod v)) hbc
            simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
          have hr2' : (r0.val : ZMod v) * (p.2 : ZMod v) = (c : ZMod v) := by
            rw [hr0_v, hr2_eq]
          push_cast
          linear_combination -hbc_v - (b : ZMod v) * hr2'
    · intro r hrp
      simp only [slice, rootSlice, Finset.mem_filter, Finset.mem_product] at hrp
      obtain ⟨_, hmod1, _, hbv⟩ := hrp
      apply Subtype.ext
      apply e.injective
      rw [e.apply_symm_apply]
      apply Prod.ext
      · rw [he_fst r.1]
        have ha_uw : (p.1 : ZMod (u * w)) = (r.1.val : ZMod (u * w)) * (b : ZMod (u * w)) := by
          have h := (ZMod.natCast_eq_natCast_iff' p.1 (r.1.val * b) (u * w)).mpr hmod1
          simpa only [Nat.cast_mul] using h
        have hdiff : (b : ZMod (u * w)) * ((r.1.val : ZMod (u * w)) - r1) = 0 := by
          linear_combination -ha_uw + hr1_eq
        exact sub_eq_zero.mp (isUnit_mul_eq_zero hub_uw hdiff)
      · rw [he_snd r.1]
        have hproj := congrArg (ZMod.castHom (dvd_mul_left v b) (ZMod v)) hbv
        simp only [map_mul, map_sub, map_intCast, map_natCast, Int.cast_natCast] at hproj
        have hbc_v : (b : ZMod v) * (c : ZMod v) = (p.1 : ZMod v) * (p.2 : ZMod v) - (s : ZMod v) := by
          have hc := congrArg (Int.cast (R := ZMod v)) hbc
          simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hc
        have hubv : IsUnit (b : ZMod v) := (ZMod.isUnit_iff_coprime b v).mpr hcop_b_v
        have hdiff : ((b : ZMod v) * (p.2 : ZMod v)) * ((r.1.val : ZMod v) - r2) = 0 := by
          linear_combination -hproj - hbc_v + (b : ZMod v) * hr2_eq
        exact sub_eq_zero.mp (isUnit_mul_eq_zero (hubv.mul hud_v) hdiff)
  have hLHS_eq : LHS = (negOneRoots m).attach.biUnion slice := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
    constructor
    · intro hp
      obtain ⟨r, hr, _⟩ := hLHS_exists_unique p hp
      exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩
      exact hmem_slice_to_LHS r p hr
  have hdisj : Set.PairwiseDisjoint ((negOneRoots m).attach : Set {x // x ∈ negOneRoots m}) slice := by
    intro r₁ _ r₂ _ hne
    change Disjoint (slice r₁) (slice r₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpL := hmem_slice_to_LHS r₁ p hp1
    obtain ⟨_, _, huniq⟩ := hLHS_exists_unique p hpL
    exact hne ((huniq r₁ hp1).trans (huniq r₂ hp2).symm)
  change LHS.card = _
  rw [hLHS_eq, Finset.card_biUnion hdisj]

/-- Reduce a single `rootSlice` to `hypCount` on shifted arithmetic progressions. -/
lemma card_rootSlice_eq_hypCount
    (A₁ L₁ A₂ L₂ b : ℕ) (hb : 0 < b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (u v w r d₀ : ℕ) (huw : 0 < u * w) (hv : 0 < v) (hw : 0 < w)
    (hd₀ : d₀ < w) (hcop_uw : (u * w).Coprime (b * v)) (hcop_w : w.Coprime (b * v)) :
    ∃ (γ₀ i₀ L₁' j₀ L₂' : ℕ),
      γ₀.Coprime (b * v) ∧
      |(L₁' : ℝ) - (L₁ : ℝ) / ((u * w : ℕ) : ℝ)| ≤ 1 ∧
      |(L₂' : ℝ) - (L₂ : ℝ) / (w : ℝ)| ≤ 1 ∧
      (rootSlice A₁ L₁ A₂ L₂ b s u v w r d₀).card = hypCount (b * v) γ₀ i₀ L₁' j₀ L₂' := by
  set n := b * v
  have hn : 0 < n := Nat.mul_pos hb hv
  have : NeZero n := ⟨hn.ne'⟩
  set M₁ := u * w
  set a₀ := (r * b) % M₁
  have ha₀ : a₀ < M₁ := Nat.mod_lt _ huw
  set i₀ := (A₁ + M₁ - 1 - a₀) / M₁
  set i₁ := (A₁ + L₁ + M₁ - 1 - a₀) / M₁
  have hi_le : i₀ ≤ i₁ := Nat.div_le_div_right (by omega)
  set L₁' := i₁ - i₀
  set j₀ := (A₂ + w - 1 - d₀) / w
  set j₁ := (A₂ + L₂ + w - 1 - d₀) / w
  have hj_le : j₀ ≤ j₁ := Nat.div_le_div_right (by omega)
  set L₂' := j₁ - j₀
  have hL₁_disc : |(L₁' : ℝ) - (L₁ : ℝ) / (M₁ : ℝ)| ≤ 1 := by
    have h := card_Ico_filter_mod_eq_discrepancy A₁ L₁ M₁ a₀ huw ha₀
    rw [card_Ico_filter_mod_eq A₁ L₁ M₁ a₀ huw ha₀] at h
    exact h
  have hL₂_disc : |(L₂' : ℝ) - (L₂ : ℝ) / (w : ℝ)| ≤ 1 := by
    have h := card_Ico_filter_mod_eq_discrepancy A₂ L₂ w d₀ hw hd₀
    rw [card_Ico_filter_mod_eq A₂ L₂ w d₀ hw hd₀] at h
    exact h
  have huM₁ : IsUnit (M₁ : ZMod n) := (ZMod.isUnit_iff_coprime M₁ n).mpr hcop_uw
  have huw_n : IsUnit (w : ZMod n) := (ZMod.isUnit_iff_coprime w n).mpr hcop_w
  let α : ZMod n := unitInv huM₁ * ((a₀ : ZMod n) - (r : ZMod n) * (b : ZMod n))
  let β : ZMod n := unitInv huw_n * (d₀ : ZMod n)
  let γ : ZMod n := unitInv huM₁ * unitInv huw_n * (s : ZMod n)
  have hγ_unit : IsUnit γ :=
    ((unitInv_isUnit huM₁).mul (unitInv_isUnit huw_n)).mul (isUnit_sign_zmod n s hs)
  have hγ_cop : γ.val.Coprime n := (ZMod.isUnit_iff_coprime γ.val n).mp (by simpa using hγ_unit)
  refine ⟨γ.val, i₀ + α.val, L₁', j₀ + β.val, L₂', hγ_cop, hL₁_disc, hL₂_disc, ?_⟩
  have hI1 : (Finset.Ico A₁ (A₁ + L₁)).filter (fun x => x % M₁ = a₀) =
      (Finset.Ico i₀ (i₀ + L₁')).image (fun i => a₀ + M₁ * i) := by
    have h := Ico_filter_mod_eq_image A₁ L₁ M₁ a₀ huw ha₀
    have heq : i₀ + L₁' = i₁ := Nat.add_sub_of_le hi_le
    rwa [heq]
  have hI2 : (Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y % w = d₀) =
      (Finset.Ico j₀ (j₀ + L₂')).image (fun j => d₀ + w * j) := by
    have h := Ico_filter_mod_eq_image A₂ L₂ w d₀ hw hd₀
    have heq : j₀ + L₂' = j₁ := Nat.add_sub_of_le hj_le
    rwa [heq]
  have hiff : ∀ i j : ℕ,
      (((((a₀ + M₁ * i : ℕ) : ℤ) - (r : ℤ) * (b : ℤ)) * ((d₀ + w * j : ℕ) : ℤ) : ZMod n) =
        (s : ZMod n)) ↔ ((i + α.val) * (j + β.val)) % n = γ.val % n := by
    intro i j
    have hmod_iff : ((i + α.val) * (j + β.val)) % n = γ.val % n ↔
        ((i : ZMod n) + α) * ((j : ZMod n) + β) = γ := by
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_add, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hmod_iff]
    have hM1inv : (M₁ : ZMod n) * unitInv huM₁ = 1 := mul_unitInv huM₁
    have hwinv : (w : ZMod n) * unitInv huw_n = 1 := mul_unitInv huw_n
    have hfac1 : ((((a₀ + M₁ * i : ℕ) : ℤ) - (r : ℤ) * (b : ℤ)) : ZMod n) =
        (M₁ : ZMod n) * ((i : ZMod n) + α) := by
      push_cast; dsimp only [α]
      calc (a₀ : ZMod n) + (M₁ : ZMod n) * (i : ZMod n) - (r : ZMod n) * (b : ZMod n)
          = (M₁ : ZMod n) * (i : ZMod n) +
              ((M₁ : ZMod n) * unitInv huM₁) * ((a₀ : ZMod n) - (r : ZMod n) * (b : ZMod n)) := by
              rw [hM1inv, one_mul]; ring
        _ = (M₁ : ZMod n) * ((i : ZMod n) + unitInv huM₁ *
              ((a₀ : ZMod n) - (r : ZMod n) * (b : ZMod n))) := by ring
    have hfac2 : (((d₀ + w * j : ℕ) : ℤ) : ZMod n) = (w : ZMod n) * ((j : ZMod n) + β) := by
      push_cast; dsimp only [β]
      calc (d₀ : ZMod n) + (w : ZMod n) * (j : ZMod n)
          = (w : ZMod n) * (j : ZMod n) + ((w : ZMod n) * unitInv huw_n) * (d₀ : ZMod n) := by
              rw [hwinv, one_mul]; ring
        _ = (w : ZMod n) * ((j : ZMod n) + unitInv huw_n * (d₀ : ZMod n)) := by ring
    have hfacS : (s : ZMod n) = (M₁ : ZMod n) * (w : ZMod n) * γ := by
      dsimp only [γ]
      calc (s : ZMod n) = ((M₁ : ZMod n) * unitInv huM₁) *
            ((w : ZMod n) * unitInv huw_n) * (s : ZMod n) := by
              rw [hM1inv, hwinv, one_mul, one_mul]
        _ = (M₁ : ZMod n) * (w : ZMod n) * (unitInv huM₁ * unitInv huw_n * (s : ZMod n)) := by ring
    have hcast_eq : ((((a₀ + M₁ * i : ℕ) : ℤ) - (r : ℤ) * (b : ℤ)) * ((d₀ + w * j : ℕ) : ℤ) : ZMod n) =
        ((M₁ : ZMod n) * (w : ZMod n)) * (((i : ZMod n) + α) * ((j : ZMod n) + β)) := by
      calc ((((a₀ + M₁ * i : ℕ) : ℤ) - (r : ℤ) * (b : ℤ)) * ((d₀ + w * j : ℕ) : ℤ) : ZMod n)
          = ((((a₀ + M₁ * i : ℕ) : ℤ) - (r : ℤ) * (b : ℤ)) : ZMod n) *
              (((d₀ + w * j : ℕ) : ℤ) : ZMod n) := by push_cast; rfl
        _ = ((M₁ : ZMod n) * ((i : ZMod n) + α)) * ((w : ZMod n) * ((j : ZMod n) + β)) := by
              rw [hfac1, hfac2]
        _ = _ := by ring
    rw [hcast_eq, hfacS]
    constructor
    · intro h
      have h0 : ((M₁ : ZMod n) * (w : ZMod n)) * ((((i : ZMod n) + α) * ((j : ZMod n) + β)) - γ) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp (isUnit_mul_eq_zero (huM₁.mul huw_n) h0)
    · intro h; rw [h]
  unfold rootSlice hypCount
  refine Finset.card_bij
    (fun p _ => ((p.1 - a₀) / M₁ + α.val, (p.2 - d₀) / w + β.val)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨hp1, hp2⟩, hm1, hm2, hbv⟩ := hp
    have h1mem : p.1 ∈ (Finset.Ico A₁ (A₁ + L₁)).filter (fun x => x % M₁ = a₀) :=
      Finset.mem_filter.mpr ⟨hp1, hm1⟩
    rw [hI1, Finset.mem_image] at h1mem
    obtain ⟨i, hi, hp1eq⟩ := h1mem
    have h2mem : p.2 ∈ (Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y % w = d₀) :=
      Finset.mem_filter.mpr ⟨hp2, hm2⟩
    rw [hI2, Finset.mem_image] at h2mem
    obtain ⟨j, hj, hp2eq⟩ := h2mem
    have hi_eq : (p.1 - a₀) / M₁ = i := by
      rw [← hp1eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left i huw]
    have hj_eq : (p.2 - d₀) / w = j := by
      rw [← hp2eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left j hw]
    rw [hi_eq, hj_eq]
    simp only [Finset.mem_Ico] at hi hj ⊢
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rw [← hiff i j, hp1eq, hp2eq]
    exact hbv
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have hq1 : (p₁.1 - a₀) / M₁ = (p₂.1 - a₀) / M₁ := by omega
    have hq2 : (p₁.2 - d₀) / w = (p₂.2 - d₀) / w := by omega
    have hr1 : p₁.1 ∈ (Finset.Ico A₁ (A₁ + L₁)).filter (fun x => x % M₁ = a₀) :=
      Finset.mem_filter.mpr ⟨hp₁.1.1, hp₁.2.1⟩
    have hr2 : p₂.1 ∈ (Finset.Ico A₁ (A₁ + L₁)).filter (fun x => x % M₁ = a₀) :=
      Finset.mem_filter.mpr ⟨hp₂.1.1, hp₂.2.1⟩
    rw [hI1, Finset.mem_image] at hr1 hr2
    obtain ⟨i₁, _, hp1eq⟩ := hr1
    obtain ⟨i₂, _, hp2eq⟩ := hr2
    have hi1 : (p₁.1 - a₀) / M₁ = i₁ := by
      rw [← hp1eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left i₁ huw]
    have hi2 : (p₂.1 - a₀) / M₁ = i₂ := by
      rw [← hp2eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left i₂ huw]
    have hfst : p₁.1 = p₂.1 := by rw [← hp1eq, ← hp2eq, ← hi1, ← hi2, hq1]
    have hs1 : p₁.2 ∈ (Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y % w = d₀) :=
      Finset.mem_filter.mpr ⟨hp₁.1.2, hp₁.2.2.1⟩
    have hs2 : p₂.2 ∈ (Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y % w = d₀) :=
      Finset.mem_filter.mpr ⟨hp₂.1.2, hp₂.2.2.1⟩
    rw [hI2, Finset.mem_image] at hs1 hs2
    obtain ⟨j₁, _, hq1eq⟩ := hs1
    obtain ⟨j₂, _, hq2eq⟩ := hs2
    have hj1 : (p₁.2 - d₀) / w = j₁ := by
      rw [← hq1eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left j₁ hw]
    have hj2 : (p₂.2 - d₀) / w = j₂ := by
      rw [← hq2eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left j₂ hw]
    have hsnd : p₁.2 = p₂.2 := by rw [← hq1eq, ← hq2eq, ← hj1, ← hj2, hq2]
    exact Prod.ext hfst hsnd
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
    obtain ⟨⟨⟨hq1a, hq1b⟩, ⟨hq2a, hq2b⟩⟩, hqmod⟩ := hq
    have hα_le : α.val ≤ q.1 := (Nat.le_add_left α.val i₀).trans hq1a
    have hβ_le : β.val ≤ q.2 := (Nat.le_add_left β.val j₀).trans hq2a
    have h1 : q.1 - α.val + α.val = q.1 := Nat.sub_add_cancel hα_le
    have h2 : q.2 - β.val + β.val = q.2 := Nat.sub_add_cancel hβ_le
    have hi_mem : q.1 - α.val ∈ Finset.Ico i₀ (i₀ + L₁') :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hj_mem : q.2 - β.val ∈ Finset.Ico j₀ (j₀ + L₂') :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have ha_mem : a₀ + M₁ * (q.1 - α.val) ∈
        (Finset.Ico A₁ (A₁ + L₁)).filter (fun x => x % M₁ = a₀) := by
      rw [hI1]; exact Finset.mem_image_of_mem _ hi_mem
    have hd_mem : d₀ + w * (q.2 - β.val) ∈
        (Finset.Ico A₂ (A₂ + L₂)).filter (fun y => y % w = d₀) := by
      rw [hI2]; exact Finset.mem_image_of_mem _ hj_mem
    refine ⟨(a₀ + M₁ * (q.1 - α.val), d₀ + w * (q.2 - β.val)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(Finset.mem_filter.mp ha_mem).1, (Finset.mem_filter.mp hd_mem).1⟩,
        (Finset.mem_filter.mp ha_mem).2, (Finset.mem_filter.mp hd_mem).2, ?_⟩
      apply (hiff (q.1 - α.val) (q.2 - β.val)).mpr
      rw [h1, h2]
      exact hqmod
    · dsimp only
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left (q.1 - α.val) huw,
        Nat.add_sub_cancel_left, Nat.mul_div_cancel_left (q.2 - β.val) hw]
      exact Prod.ext h1 h2

/-- Discrepancy bound for a single `rootSlice`. -/
lemma rootSlice_discrepancy {ε C_H C_τ : ℝ} (hε : 0 < ε) (hCH : 0 < C_H) (hCτ : 0 < C_τ)
    (hHyp : ∀ n c A₁ L₁ A₂ L₂ : ℕ, 0 < n → c.Coprime n →
      |(hypCount n c A₁ L₁ A₂ L₂ : ℝ) -
        (L₁ : ℝ) * (L₂ : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ 2| ≤
        (((L₁ / n : ℕ) : ℝ) + ((L₂ / n : ℕ) : ℝ)) * (n.divisors.card : ℝ) +
          4 * C_H * (n : ℝ) ^ ((1 / 2 : ℝ) + ε))
    (hDiv : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ ε)
    (A₁ L₁ A₂ L₂ b : ℕ) (hb : 0 < b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (m u v w r d₀ : ℕ) (hm : 0 < m) (hvm : v ∣ m)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd₀ : d₀ < w)
    (hcop_b_v : b.Coprime v) (hcop_uw_bv : (u * w).Coprime (b * v)) (hcop_w_bv : w.Coprime (b * v)) :
    |((rootSlice A₁ L₁ A₂ L₂ b s u v w r d₀).card : ℝ) -
      (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) *
        (1 / ((u : ℝ) * (w : ℝ) ^ 2)) * ((v.totient : ℝ) / (v : ℝ) ^ 2)| ≤
      (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * (2 * C_τ) * ((b * m : ℕ) : ℝ) ^ ε +
        4 * C_H * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  have huw_pos : 0 < u * w := Nat.mul_pos hu hw
  have hbv_pos : 0 < b * v := Nat.mul_pos hb hv
  obtain ⟨γ₀, i₀, L₁', j₀, L₂', hγ, hL₁d, hL₂d, hcard_eq⟩ :=
    card_rootSlice_eq_hypCount A₁ L₁ A₂ L₂ b hb s hs u v w r d₀
      huw_pos hv hw hd₀ hcop_uw_bv hcop_w_bv
  rw [hcard_eq]
  have hH := hHyp (b * v) γ₀ i₀ L₁' j₀ L₂' hbv_pos hγ
  have hbv_le : (b * v : ℕ) ≤ b * m := Nat.mul_le_mul_left b (Nat.le_of_dvd hm hvm)
  have hbv_leR : ((b * v : ℕ) : ℝ) ≤ ((b * m : ℕ) : ℝ) := by exact_mod_cast hbv_le
  set target := (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) *
    (1 / ((u : ℝ) * (w : ℝ) ^ 2)) * ((v.totient : ℝ) / (v : ℝ) ^ 2)
  set x₁ := (L₁ : ℝ) / ((u * w : ℕ) : ℝ)
  set x₂ := (L₂ : ℝ) / (w : ℝ)
  have htot_eq : ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 =
      ((b.totient : ℝ) / (b : ℝ) ^ 2) * ((v.totient : ℝ) / (v : ℝ) ^ 2) := by
    rw [Nat.totient_mul hcop_b_v]; push_cast; ring
  have htarget_eq : target = x₁ * x₂ * (((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2) := by
    dsimp only [target, x₁, x₂]; rw [htot_eq]; push_cast; ring
  have htot_le : ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 ≤ 1 / (b : ℝ) := by
    have h1 : ((b * v).totient : ℝ) ≤ ((b * v : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (b * v)
    have h2 : (b : ℝ) ≤ ((b * v : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right b hv
    have hbvR : (0 : ℝ) < ((b * v : ℕ) : ℝ) := by exact_mod_cast hbv_pos
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    calc ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2
        ≤ ((b * v : ℕ) : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 := by gcongr
      _ = 1 / ((b * v : ℕ) : ℝ) := by field_simp
      _ ≤ 1 / (b : ℝ) := one_div_le_one_div_of_le hbR h2
  have hx1_nn : 0 ≤ x₁ := by positivity
  have hx2_nn : 0 ≤ x₂ := by positivity
  have hL1'_le : (L₁' : ℝ) ≤ x₁ + 1 := by linarith [(abs_le.mp hL₁d).2]
  have hL2'_le : (L₂' : ℝ) ≤ x₂ + 1 := by linarith [(abs_le.mp hL₂d).2]
  have hprod_diff : |(L₁' : ℝ) * (L₂' : ℝ) - x₁ * x₂| ≤ x₁ + x₂ + 1 := by
    have hid : (L₁' : ℝ) * (L₂' : ℝ) - x₁ * x₂ =
        ((L₁' : ℝ) - x₁) * ((L₂' : ℝ) - x₂) + x₁ * ((L₂' : ℝ) - x₂) +
          x₂ * ((L₁' : ℝ) - x₁) := by ring
    rw [hid]
    have h1 := abs_add_le (((L₁' : ℝ) - x₁) * ((L₂' : ℝ) - x₂) + x₁ * ((L₂' : ℝ) - x₂))
      (x₂ * ((L₁' : ℝ) - x₁))
    have h2 := abs_add_le (((L₁' : ℝ) - x₁) * ((L₂' : ℝ) - x₂)) (x₁ * ((L₂' : ℝ) - x₂))
    have ha1 : |((L₁' : ℝ) - x₁) * ((L₂' : ℝ) - x₂)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hL₁d hL₂d (abs_nonneg _) zero_le_one).trans (by norm_num)
    have ha2 : |x₁ * ((L₂' : ℝ) - x₂)| ≤ x₁ := by
      rw [abs_mul, abs_of_nonneg hx1_nn]
      exact (mul_le_mul_of_nonneg_left hL₂d hx1_nn).trans (by linarith)
    have ha3 : |x₂ * ((L₁' : ℝ) - x₁)| ≤ x₂ := by
      rw [abs_mul, abs_of_nonneg hx2_nn]
      exact (mul_le_mul_of_nonneg_left hL₁d hx2_nn).trans (by linarith)
    linarith
  have hx1_le : x₁ ≤ (L₁ : ℝ) := div_le_self (Nat.cast_nonneg L₁) (by exact_mod_cast huw_pos)
  have hx2_le : x₂ ≤ (L₂ : ℝ) := div_le_self (Nat.cast_nonneg L₂) (by exact_mod_cast hw)
  have hmid_diff :
      |(L₁' : ℝ) * (L₂' : ℝ) * ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 - target| ≤
        ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ) := by
    rw [htarget_eq, mul_div_assoc, ← sub_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2)]
    calc |(L₁' : ℝ) * (L₂' : ℝ) - x₁ * x₂| * (((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2)
        ≤ (x₁ + x₂ + 1) * (1 / (b : ℝ)) :=
          mul_le_mul hprod_diff htot_le (by positivity) (by linarith)
      _ ≤ ((L₁ : ℝ) + (L₂ : ℝ) + 1) * (1 / (b : ℝ)) := by gcongr
      _ = ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ) := by ring
  have h1b : (1 : ℝ) / (b : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hb)]; exact_mod_cast hb
  have hq1_le : ((L₁' / (b * v) : ℕ) : ℝ) ≤ (L₁ : ℝ) / (b : ℝ) + 1 := by
    have h1 : ((L₁' / (b * v) : ℕ) : ℝ) ≤ (L₁' : ℝ) / ((b * v : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : (L₁' : ℝ) / ((b * v : ℕ) : ℝ) ≤ (L₁' : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L₁') (by exact_mod_cast hb)
        (by exact_mod_cast Nat.le_mul_of_pos_right b hv)
    have h3 : (L₁' : ℝ) / (b : ℝ) ≤ ((L₁ : ℝ) + 1) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b)
    calc ((L₁' / (b * v) : ℕ) : ℝ) ≤ ((L₁ : ℝ) + 1) / (b : ℝ) := (h1.trans h2).trans h3
      _ = (L₁ : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
      _ ≤ (L₁ : ℝ) / (b : ℝ) + 1 := by linarith
  have hq2_le : ((L₂' / (b * v) : ℕ) : ℝ) ≤ (L₂ : ℝ) / (b : ℝ) + 1 := by
    have h1 : ((L₂' / (b * v) : ℕ) : ℝ) ≤ (L₂' : ℝ) / ((b * v : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : (L₂' : ℝ) / ((b * v : ℕ) : ℝ) ≤ (L₂' : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L₂') (by exact_mod_cast hb)
        (by exact_mod_cast Nat.le_mul_of_pos_right b hv)
    have h3 : (L₂' : ℝ) / (b : ℝ) ≤ ((L₂ : ℝ) + 1) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b)
    calc ((L₂' / (b * v) : ℕ) : ℝ) ≤ ((L₂ : ℝ) + 1) / (b : ℝ) := (h1.trans h2).trans h3
      _ = (L₂ : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
      _ ≤ (L₂ : ℝ) / (b : ℝ) + 1 := by linarith
  have htau_ge : (1 : ℝ) ≤ ((b * v).divisors.card : ℝ) := by
    have hmem : 1 ∈ (b * v).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hbv_pos.ne'⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
  have htau_le : ((b * v).divisors.card : ℝ) ≤ C_τ * ((b * m : ℕ) : ℝ) ^ ε :=
    (hDiv (b * v) hbv_pos.ne').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbv_leR hε.le) hCτ.le)
  have hH_le : 4 * C_H * ((b * v : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤
      4 * C_H * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbv_leR (by linarith)) (by positivity)
  have htri : |(hypCount (b * v) γ₀ i₀ L₁' j₀ L₂' : ℝ) - target| ≤
      |(hypCount (b * v) γ₀ i₀ L₁' j₀ L₂' : ℝ) -
        (L₁' : ℝ) * (L₂' : ℝ) * ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2| +
      |(L₁' : ℝ) * (L₂' : ℝ) * ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 - target| := by
    have hid : (hypCount (b * v) γ₀ i₀ L₁' j₀ L₂' : ℝ) - target =
        ((hypCount (b * v) γ₀ i₀ L₁' j₀ L₂' : ℝ) -
          (L₁' : ℝ) * (L₂' : ℝ) * ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2) +
        ((L₁' : ℝ) * (L₂' : ℝ) * ((b * v).totient : ℝ) / ((b * v : ℕ) : ℝ) ^ 2 - target) := by ring
    rw [hid]
    exact abs_add_le _ _
  have hmid_le : ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ) ≤
      (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1) * ((b * v).divisors.card : ℝ) := by
    have hnn : 0 ≤ ((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1 := by positivity
    calc ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ)
        = ((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1 / (b : ℝ) := by ring
      _ ≤ ((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1 := by linarith
      _ = (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1) * 1 := by ring
      _ ≤ (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1) * ((b * v).divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left htau_ge hnn
  have hcomb : ((L₁' / (b * v) : ℕ) : ℝ) + ((L₂' / (b * v) : ℕ) : ℝ) +
      (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1) ≤
      2 * (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) := by
    have hadd : (L₁ : ℝ) / (b : ℝ) + (L₂ : ℝ) / (b : ℝ) = ((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) := by ring
    have hnn : 0 ≤ ((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) := by positivity
    linarith
  have hstrip : (((L₁' / (b * v) : ℕ) : ℝ) + ((L₂' / (b * v) : ℕ) : ℝ)) *
      ((b * v).divisors.card : ℝ) + ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ) ≤
      (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * (2 * C_τ) * ((b * m : ℕ) : ℝ) ^ ε := by
    calc (((L₁' / (b * v) : ℕ) : ℝ) + ((L₂' / (b * v) : ℕ) : ℝ)) *
            ((b * v).divisors.card : ℝ) + ((L₁ : ℝ) + (L₂ : ℝ) + 1) / (b : ℝ)
        ≤ (((L₁' / (b * v) : ℕ) : ℝ) + ((L₂' / (b * v) : ℕ) : ℝ)) *
            ((b * v).divisors.card : ℝ) +
          (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1) * ((b * v).divisors.card : ℝ) := by
            linarith
      _ = (((L₁' / (b * v) : ℕ) : ℝ) + ((L₂' / (b * v) : ℕ) : ℝ) +
            (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 1)) * ((b * v).divisors.card : ℝ) := by ring
      _ ≤ (2 * (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4)) * (C_τ * ((b * m : ℕ) : ℝ) ^ ε) :=
            mul_le_mul hcomb htau_le (Nat.cast_nonneg _) (by positivity)
      _ = (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * (2 * C_τ) * ((b * m : ℕ) : ℝ) ^ ε := by ring
  linarith

/-- Main congruence remainder bound for `quadFiber` filtered by `m ∣ quadVal b s p`. -/
theorem quadFiber_multSum_discrepancy {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (m : ℕ),
        0 < b → (s = 1 ∨ s = -1) → Squarefree m →
        (∀ p ∈ m.primeFactors, p % 4 = 1) → m.Coprime b →
        |((((quadFiber A₁ L₁ A₂ L₂ b s).filter (fun p => m ∣ quadVal b s p)).card : ℕ) : ℝ) -
          (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) * quadDensity m| ≤
          (6 : ℝ) ^ m.primeFactors.card *
            ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * C₁ * ((b * m : ℕ) : ℝ) ^ ε +
              C₂ * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε)) := by
  obtain ⟨C_H, hCH, hHyp⟩ := hypCount_discrepancy hε
  obtain ⟨C_τ, hCτ, hDiv⟩ := card_divisors_le_rpow hε
  refine ⟨2 * C_τ, 4 * C_H, by positivity, by positivity, ?_⟩
  intro A₁ L₁ A₂ L₂ b s m hb hs hm hm4 hbm
  have : NeZero m := ⟨hm.ne_zero⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hP : ∀ ℓ ∈ m.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hmprod : ∏ ℓ ∈ m.primeFactors, ℓ = m := Nat.prod_primeFactors_of_squarefree hm
  have hIE : ((((quadFiber A₁ L₁ A₂ L₂ b s).filter (fun p => m ∣ quadVal b s p)).card : ℕ) : ℝ) =
      ∑ ab ∈ triPairs m.primeFactors,
        (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
          ((((quadFiber A₁ L₁ A₂ L₂ b s).filter fun p =>
            (∏ ℓ ∈ ab.1, ℓ) ∣ (p.1 ^ 2 + b ^ 2) ∧
            (∏ ℓ ∈ ab.2, ℓ) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc (∑ p ∈ quadFiber A₁ L₁ A₂ L₂ b s, ((if m ∣ quadVal b s p then 1 else 0 : ℕ) : ℝ))
        = ∑ p ∈ quadFiber A₁ L₁ A₂ L₂ b s, (if m ∣ quadVal b s p then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
      _ = ∑ p ∈ quadFiber A₁ L₁ A₂ L₂ b s, ∑ ab ∈ triPairs m.primeFactors,
            (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
              (if (∏ ℓ ∈ ab.1, ℓ) ∣ (p.1 ^ 2 + b ^ 2) ∧
                  (∏ ℓ ∈ ab.2, ℓ) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)
                then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro p _
            exact dvd_mul_indicator_triPairs hm _ _
      _ = ∑ ab ∈ triPairs m.primeFactors, ∑ p ∈ quadFiber A₁ L₁ A₂ L₂ b s,
            (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
              (if (∏ ℓ ∈ ab.1, ℓ) ∣ (p.1 ^ 2 + b ^ 2) ∧
                  (∏ ℓ ∈ ab.2, ℓ) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)
                then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl; intro ab _
            rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hMain : (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) * quadDensity m =
      ∑ ab ∈ triPairs m.primeFactors,
        (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
          ((2 : ℝ) ^ m.primeFactors.card *
            ((L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) *
              (1 / (((∏ ℓ ∈ ab.1 \ ab.2, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ ab.1 ∩ ab.2, ℓ : ℕ) : ℝ) ^ 2)) *
              (((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ).totient : ℝ) /
                ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ) : ℝ) ^ 2))) := by
    rw [← sum_triPairs_density hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ab _
    ring
  rw [hIE, hMain, ← Finset.sum_sub_distrib]
  set E := (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * (2 * C_τ) * ((b * m : ℕ) : ℝ) ^ ε +
    4 * C_H * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε)
  have hterm : ∀ ab ∈ triPairs m.primeFactors,
      |(-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
          ((((quadFiber A₁ L₁ A₂ L₂ b s).filter fun p =>
            (∏ ℓ ∈ ab.1, ℓ) ∣ (p.1 ^ 2 + b ^ 2) ∧
            (∏ ℓ ∈ ab.2, ℓ) ∣ ((((p.1 : ℤ) * (p.2 : ℤ) - s) / (b : ℤ)).natAbs ^ 2 + p.2 ^ 2)).card : ℕ) : ℝ) -
        (-1 : ℝ) ^ (ab.1 ∩ ab.2).card *
          ((2 : ℝ) ^ m.primeFactors.card *
            ((L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) *
              (1 / (((∏ ℓ ∈ ab.1 \ ab.2, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ ab.1 ∩ ab.2, ℓ : ℕ) : ℝ) ^ 2)) *
              (((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ).totient : ℝ) /
                ((∏ ℓ ∈ ab.2 \ ab.1, ℓ : ℕ) : ℝ) ^ 2)))| ≤
      (2 : ℝ) ^ m.primeFactors.card * E := by
    intro ab hab
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    set u := ∏ ℓ ∈ ab.1 \ ab.2, ℓ
    set v := ∏ ℓ ∈ ab.2 \ ab.1, ℓ
    set w := ∏ ℓ ∈ ab.1 ∩ ab.2, ℓ
    have hA : ab.1 ⊆ m.primeFactors := (mem_triPairs.mp hab).1
    have hB : ab.2 ⊆ m.primeFactors := (mem_triPairs.mp hab).2.1
    have hU : ab.1 ∪ ab.2 = m.primeFactors := (mem_triPairs.mp hab).2.2
    have huw_eq : u * w = ∏ ℓ ∈ ab.1, ℓ := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter ab.1 ab.2), Finset.sdiff_union_inter]
    have hvw_eq : v * w = ∏ ℓ ∈ ab.2, ℓ := by
      have hw_comm : w = ∏ ℓ ∈ ab.2 ∩ ab.1, ℓ := by dsimp only [w]; rw [Finset.inter_comm]
      rw [hw_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter ab.2 ab.1),
        Finset.sdiff_union_inter]
    have hm_eq : (u * w) * v = m := by
      rw [huw_eq, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union, hU,
        hmprod]
    have hwm : w ∣ m := by rw [← hm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left w u) v
    have huwm : u * w ∣ m := ⟨v, hm_eq.symm⟩
    have hvm : v ∣ m := ⟨u * w, by rw [mul_comm, hm_eq]⟩
    have hu_pos : 0 < u := Finset.prod_pos fun ℓ hℓ => (hP ℓ (hA (Finset.mem_sdiff.mp hℓ).1)).pos
    have hv_pos : 0 < v := Finset.prod_pos fun ℓ hℓ => (hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1)).pos
    have hw_pos : 0 < w := Finset.prod_pos fun ℓ hℓ => (hP ℓ (hA (Finset.mem_inter.mp hℓ).1)).pos
    have : NeZero w := ⟨hw_pos.ne'⟩
    have hcop_uw_v : (u * w).Coprime v := by
      rw [huw_eq]
      exact prod_coprime_of_disjoint (fun ℓ hℓ => hP ℓ (hA hℓ))
        (fun ℓ hℓ => hP ℓ (hB (Finset.mem_sdiff.mp hℓ).1)) Finset.disjoint_sdiff
    have hcop_uw_b : (u * w).Coprime b := hbm.coprime_dvd_left huwm
    have hcop_uw_bv : (u * w).Coprime (b * v) := hcop_uw_b.mul_right hcop_uw_v
    have hcop_w_bv : w.Coprime (b * v) := hcop_uw_bv.coprime_dvd_left (dvd_mul_left w u)
    have hcop_b_v : b.Coprime v := hbm.symm.coprime_dvd_right hvm
    have hdecomp := card_filter_triPair_eq_sum_roots A₁ L₁ A₂ L₂ b hb s hs hm hm4 hbm ab hab
    dsimp only at hdecomp
    rw [← huw_eq, ← hvw_eq, hdecomp, Nat.cast_sum]
    set target := (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) *
      (1 / ((u : ℝ) * (w : ℝ) ^ 2)) * ((v.totient : ℝ) / (v : ℝ) ^ 2)
    have hcardR : ((negOneRoots m).attach.card : ℝ) = (2 : ℝ) ^ m.primeFactors.card := by
      rw [Finset.card_attach, card_negOneRoots hm hm4]; push_cast; rfl
    have htarget_sum : (2 : ℝ) ^ m.primeFactors.card * target =
        ∑ _r ∈ (negOneRoots m).attach, target := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardR]
    rw [htarget_sum, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ (negOneRoots m).attach,
            ((((rootSlice A₁ L₁ A₂ L₂ b s u v w r.1.val
                (rootTargetD w b r.1.val s (isUnit_two_r_b hwm hm4 hbm r.2))).card : ℕ) : ℝ) - target)|
        ≤ ∑ r ∈ (negOneRoots m).attach,
            |(((rootSlice A₁ L₁ A₂ L₂ b s u v w r.1.val
                (rootTargetD w b r.1.val s (isUnit_two_r_b hwm hm4 hbm r.2))).card : ℕ) : ℝ) - target| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ (negOneRoots m).attach, E := by
          apply Finset.sum_le_sum
          intro r _
          exact rootSlice_discrepancy hε hCH hCτ hHyp hDiv A₁ L₁ A₂ L₂ b hb s hs
            m u v w r.1.val _ hm_pos hvm hu_pos hv_pos hw_pos
            (rootTargetD_lt s _) hcop_b_v hcop_uw_bv hcop_w_bv
      _ = (2 : ℝ) ^ m.primeFactors.card * E := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  calc |∑ ab ∈ triPairs m.primeFactors, _|
      ≤ ∑ ab ∈ triPairs m.primeFactors, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ab ∈ triPairs m.primeFactors, (2 : ℝ) ^ m.primeFactors.card * E :=
        Finset.sum_le_sum hterm
    _ = ((triPairs m.primeFactors).card : ℝ) * ((2 : ℝ) ^ m.primeFactors.card * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (6 : ℝ) ^ m.primeFactors.card * E := by
        rw [card_triPairs]
        push_cast
        rw [← mul_assoc, ← mul_pow]
        norm_num

/-! ### Section 4: Selberg sieve construction, denominator lower bound, and b-weighted sum -/

section SelbergSection

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux

def splitPrimesCoprime (y b : ℕ) : Finset ℕ :=
  (splitPrimes y).filter (fun q => ¬ q ∣ b)

def wheelCoprime (y b : ℕ) : ℕ :=
  ∏ q ∈ splitPrimesCoprime y b, q

lemma mem_splitPrimesCoprime {q y b : ℕ} (hq : q ∈ splitPrimesCoprime y b) :
    q.Prime ∧ q ≤ y ∧ q % 4 = 1 ∧ ¬ q ∣ b := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp, hle, h4⟩ := mem_split h1
  exact ⟨hp, hle, h4, h2⟩

lemma wheelCoprime_dvd_wheel (y b : ℕ) : wheelCoprime y b ∣ wheel y := by
  unfold wheelCoprime wheel
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma wheelCoprime_sq (y b : ℕ) : Squarefree (wheelCoprime y b) :=
  (wheel_sq y).squarefree_of_dvd (wheelCoprime_dvd_wheel y b)

lemma wheelCoprime_primeFactors (y b : ℕ) :
    (wheelCoprime y b).primeFactors = splitPrimesCoprime y b :=
  Nat.primeFactors_prod fun _q hq => (mem_splitPrimesCoprime hq).1

lemma wheelCoprime_coprime_b (y b : ℕ) : (wheelCoprime y b).Coprime b := by
  unfold wheelCoprime
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨hp, _, _, hnd⟩ := mem_splitPrimesCoprime hq
  exact hp.coprime_iff_not_dvd.mpr hnd

lemma mem_primeFactors_wheelCoprime_mod_four {y b m p : ℕ}
    (hm : m ∣ wheelCoprime y b) (hp : p ∈ m.primeFactors) : p % 4 = 1 := by
  have hsub := Nat.primeFactors_mono hm (wheelCoprime_sq y b).ne_zero
  rw [wheelCoprime_primeFactors] at hsub
  exact (mem_splitPrimesCoprime (hsub hp)).2.2.1

def pairFiberWeight (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (n : ℕ) : ℝ :=
  ((S.filter (fun p => f p = n)).card : ℝ)

lemma sum_pairFiberWeight_indicator (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ S.image f, if P n then pairFiberWeight S f n else 0) =
      ((S.filter (fun p => P (f p))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold pairFiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, _, hP⟩ => ⟨hp, hP⟩, fun ⟨hp, hP⟩ => ⟨hp, Finset.mem_image_of_mem f hp, hP⟩⟩

def rectSieve (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (y : ℕ) : BoundingSieve where
  support := (quadFiber A₁ L₁ A₂ L₂ b s).image (quadVal b s)
  prodPrimes := wheelCoprime y b
  prodPrimes_squarefree := wheelCoprime_sq y b
  weights := pairFiberWeight (quadFiber A₁ L₁ A₂ L₂ b s) (quadVal b s)
  weights_nonneg := fun _ => Nat.cast_nonneg _
  totalMass := (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2)
  nu := quadDensity
  nu_mult := quadDensity_isMultiplicative
  nu_pos_of_prime := fun p hp hd => by
    have hmem : p ∈ (wheelCoprime y b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, (wheelCoprime_sq y b).ne_zero⟩
    rw [wheelCoprime_primeFactors] at hmem
    exact quadDensity_prime_pos hp (mem_splitPrimesCoprime hmem).2.2.1
  nu_lt_one_of_prime := fun p hp hd => by
    have hmem : p ∈ (wheelCoprime y b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, (wheelCoprime_sq y b).ne_zero⟩
    rw [wheelCoprime_primeFactors] at hmem
    exact quadDensity_prime_lt_one hp (mem_splitPrimesCoprime hmem).2.2.1

lemma rectSieve_siftedSum (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (y : ℕ) :
    (rectSieve A₁ L₁ A₂ L₂ b s y).siftedSum =
      (((quadFiber A₁ L₁ A₂ L₂ b s).filter
        (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℝ) := by
  have h := sum_pairFiberWeight_indicator (quadFiber A₁ L₁ A₂ L₂ b s) (quadVal b s)
    (fun n => (wheelCoprime y b).Coprime n)
  simpa only [BoundingSieve.siftedSum, rectSieve, Nat.coprime_comm] using h

lemma rectSieve_multSum (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (y d : ℕ) :
    (rectSieve A₁ L₁ A₂ L₂ b s y).multSum d =
      (((quadFiber A₁ L₁ A₂ L₂ b s).filter (fun p => d ∣ quadVal b s p)).card : ℝ) :=
  sum_pairFiberWeight_indicator (quadFiber A₁ L₁ A₂ L₂ b s) (quadVal b s) (fun n => d ∣ n)

def quadWgt (p : ℕ) : ℝ := quadDensity p * (1 - quadDensity p)⁻¹

def quadTerm (d : ℕ) : ℝ := quadDensity d * ∏ p ∈ d.primeFactors, (1 - quadDensity p)⁻¹

def quadDenom (P z : ℕ) : ℝ := ∑ d ∈ P.divisors, if d ≤ z then quadTerm d else 0

lemma rectSieve_normalizer (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (y z : ℕ) :
    OAI.Problem337.SelbergOptimal.normalizer (rectSieve A₁ L₁ A₂ L₂ b s y) z =
      quadDenom (wheelCoprime y b) z := by
  unfold OAI.Problem337.SelbergOptimal.normalizer quadDenom quadTerm
  apply Finset.sum_congr rfl
  intro d _
  rw [BoundingSieve.selbergTerms_apply]
  rfl

lemma quadWgt_pos {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : 0 < quadWgt p := by
  unfold quadWgt
  have h1 := quadDensity_prime_pos hp hp4
  have h2 := quadDensity_prime_lt_one hp hp4
  exact mul_pos h1 (inv_pos.mpr (by linarith))

lemma quadWgt_ratio {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    quadWgt p / (1 + quadWgt p) = quadDensity p := by
  have h2 := quadDensity_prime_lt_one hp hp4
  have h1m : 1 - quadDensity p ≠ 0 := by linarith
  have hpos := quadWgt_pos hp hp4
  unfold quadWgt at *
  field_simp [h1m]
  ring

lemma one_add_quadWgt_eq_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    1 + quadWgt p = (1 + CentralSelberg.wgt 2 p) ^ 2 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hpne2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hrho : CentralSelberg.rho 2 p = 2 / (p : ℝ) := by
    unfold CentralSelberg.rho
    rw [OAI.Problem337.goldbachSieveDensity_prime 2 p hp, ite_eq_right hpne2]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
  have h1m2 : 1 - 2 / (p : ℝ) ≠ 0 := by
    have hlt : 2 / (p : ℝ) < 1 := (div_lt_one hpR).mpr (by linarith)
    linarith
  have hq : quadDensity p = 4 / (p : ℝ) - 4 / (p : ℝ) ^ 2 := quadDensity_prime hp
  have h1mq : 1 - quadDensity p = (1 - 2 / (p : ℝ)) ^ 2 := by rw [hq]; ring
  unfold quadWgt CentralSelberg.wgt
  rw [hrho, h1mq, hq]
  field_simp [hpR.ne', hp2_ne, h1m2]
  ring

lemma quadWgt_le_ten_div {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    quadWgt p ≤ 10 / (p : ℝ) := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
    have : 5 ≤ p := by have := hp.two_le; omega
    exact_mod_cast this
  have hq : quadDensity p = 4 / (p : ℝ) - 4 / (p : ℝ) ^ 2 := quadDensity_prime hp
  have h1mq : 1 - quadDensity p = ((p : ℝ) - 2) ^ 2 / (p : ℝ) ^ 2 := by
    rw [hq]; field_simp; ring
  have hw : quadWgt p = (4 * (p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2 := by
    unfold quadWgt
    rw [h1mq, hq]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hp0, hp2]
  rw [hw, div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 2)) (by linarith)]
  nlinarith

lemma quadTerm_eq_prod_quadWgt {d : ℕ} (hd : Squarefree d) :
    quadTerm d = ∏ p ∈ d.primeFactors, quadWgt p := by
  unfold quadTerm quadWgt
  rw [quadDensity_apply, quadDensityFun, ite_eq_right hd.ne_zero, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [quadDensity_prime (Nat.prime_of_mem_primeFactors hp)]

lemma quadTerm_pos_of_dvd_wheel {y d : ℕ} (hd : d ∣ wheel y) : 0 < quadTerm d := by
  have hsq : Squarefree d := (wheel_sq y).squarefree_of_dvd hd
  rw [quadTerm_eq_prod_quadWgt hsq]
  apply Finset.prod_pos
  intro p hp
  have hsub := Nat.primeFactors_mono hd (wheel_sq y).ne_zero
  rw [wheel_factors] at hsub
  have hsp := mem_split (hsub hp)
  exact quadWgt_pos hsp.1 hsp.2.2

lemma quadTerm_mul_coprime {d₁ d₂ : ℕ} (h1 : Squarefree d₁) (h2 : Squarefree d₂)
    (hcop : d₁.Coprime d₂) :
    quadTerm (d₁ * d₂) = quadTerm d₁ * quadTerm d₂ := by
  have h12 : Squarefree (d₁ * d₂) := (Nat.squarefree_mul hcop).mpr ⟨h1, h2⟩
  rw [quadTerm_eq_prod_quadWgt h12, quadTerm_eq_prod_quadWgt h1, quadTerm_eq_prod_quadWgt h2,
    hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

lemma quadDenom_wheel_eq_powerset (y z : ℕ) :
    quadDenom (wheel y) z =
      ∑ t ∈ (splitPrimes y).powerset,
        if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, quadWgt p else 0 := by
  classical
  let P := wheel y
  have hprime (t : Finset ℕ) (ht : t ∈ (splitPrimes y).powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_split (Finset.mem_powerset.mp ht hp)).1
  have hfac (t : Finset ℕ) (ht : t ∈ (splitPrimes y).powerset) :
      (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod (hprime t ht)
  have hmap : P.divisors = (splitPrimes y).powerset.image (fun t => ∏ p ∈ t, p) := by
    ext d
    constructor
    · intro hd
      have hsq := (wheel_sq y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (wheel_sq y).ne_zero
      rw [wheel_factors] at hmono
      exact Finset.mem_image.mpr
        ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), (wheel_sq y).ne_zero⟩
  unfold quadDenom
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs
  · have hsq : Squarefree (∏ p ∈ t, p) := (wheel_sq y).squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht))
    rw [quadTerm_eq_prod_quadWgt hsq, hfac t ht]
  · rfl

/-- Dimension-2 Selberg denominator lower bound for `quadDenom (wheel y) (y ^ 16)`. -/
theorem quadDenom_wheel_lower (y : ℕ) (hy : 2 ≤ y) :
    ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2 ≤
      2 * eulerConstant ^ 2 * quadDenom (wheel y) (y ^ 16) := by
  let T := (splitPrimes y).powerset
  let W (t : Finset ℕ) : ℝ := ∏ p ∈ t, quadWgt p
  let M : ℝ := ∏ p ∈ splitPrimes y, (1 + quadWgt p)
  let D : ℝ := quadDenom (wheel y) (y ^ 16)
  have hwp : ∀ t ∈ T, 0 ≤ W t := fun t ht =>
    Finset.prod_nonneg fun p hp =>
      (quadWgt_pos (mem_split (Finset.mem_powerset.mp ht hp)).1
        (mem_split (Finset.mem_powerset.mp ht hp)).2.2).le
  have htotal : (∑ t ∈ T, W t) = M := (Finset.prod_one_add _).symm
  have hM_nn : 0 ≤ M := Finset.prod_nonneg fun p hp =>
    by linarith [quadWgt_pos (mem_split hp).1 (mem_split hp).2.2]
  have hheavy : ∀ t ∈ T,
      (if y ^ 16 < ∏ p ∈ t, p then W t else 0) * (16 * Real.log (y : ℝ)) ≤
        W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    intro t ht
    have hpos : 0 < ∏ p ∈ t, p :=
      Finset.prod_pos fun p hp => (mem_split (Finset.mem_powerset.mp ht hp)).1.pos
    split_ifs with hl
    · apply mul_le_mul_of_nonneg_left _ (hwp t ht)
      have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 16 : ℕ) : ℝ) by positivity)
        (show ((y ^ 16 : ℕ) : ℝ) ≤ ((∏ p ∈ t, p : ℕ) : ℝ) by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (hwp t ht) (Real.log_nonneg (by exact_mod_cast hpos))
  have hmean := CentralSelberg.powerset_moment (splitPrimes y) quadWgt (fun p => Real.log (p : ℝ))
    (fun p hp => (quadWgt_pos (mem_split hp).1 (mem_split hp).2.2).le)
  have hsumlog : ∀ t ∈ T, Real.log ((∏ p ∈ t, p : ℕ) : ℝ) = ∑ p ∈ t, Real.log (p : ℝ) := by
    intro t ht
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (mem_split (Finset.mem_powerset.mp ht hp)).1.ne_zero
  have hbound : (∑ p ∈ splitPrimes y, quadWgt p / (1 + quadWgt p) * Real.log (p : ℝ)) ≤
      8 * Real.log (y : ℝ) := by
    calc (∑ p ∈ splitPrimes y, quadWgt p / (1 + quadWgt p) * Real.log (p : ℝ))
        ≤ ∑ p ∈ splitPrimes y, 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hsp := mem_split hp
          rw [quadWgt_ratio hsp.1 hsp.2.2, quadDensity_prime hsp.1]
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hsp.1.one_le)
          have hsub : 4 / (p : ℝ) - 4 / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) := by
            have : (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 := by positivity
            linarith
          calc (4 / (p : ℝ) - 4 / (p : ℝ) ^ 2) * Real.log (p : ℝ)
              ≤ (4 / (p : ℝ)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hsub hlog
            _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ ≤ ∑ p ∈ y.primesLE, 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact mul_nonneg (by norm_num) (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      _ = 4 * ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 * Real.log (y : ℝ)) :=
          mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic y (by omega)) (by norm_num)
      _ = 8 * Real.log (y : ℝ) := by ring
  have hmoment : (∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ M * (8 * Real.log (y : ℝ)) := by
    calc (∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ))
        = ∑ t ∈ T, W t * (∑ p ∈ t, Real.log (p : ℝ)) :=
            Finset.sum_congr rfl fun t ht => by rw [hsumlog t ht]
      _ = M * (∑ p ∈ splitPrimes y, quadWgt p / (1 + quadWgt p) * Real.log (p : ℝ)) := hmean
      _ ≤ M * (8 * Real.log (y : ℝ)) := mul_le_mul_of_nonneg_left hbound hM_nn
  have hdiff : (∑ t ∈ T, if y ^ 16 < ∏ p ∈ t, p then W t else 0) = M - D := by
    rw [← htotal, show D = _ from quadDenom_wheel_eq_powerset y (y ^ 16), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : (∏ p ∈ t, p) ≤ y ^ 16 <;> simp [h, not_lt.mpr, lt_of_not_ge, W]
  have hh := (Finset.sum_le_sum hheavy).trans hmoment
  rw [← Finset.sum_mul, hdiff] at hh
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hM_le_2D : M ≤ 2 * D := by
    apply le_of_mul_le_mul_right _ hlogy
    linarith only [hh]
  have hM_sq : M = (∏ p ∈ splitPrimes y, (1 + CentralSelberg.wgt 2 p)) ^ 2 := by
    dsimp only [M]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    exact one_add_quadWgt_eq_sq (mem_split hp).1 (mem_split hp).2.2
  have heul := euler_lower y
  have hlog1_nn : 0 ≤ (2 / 3 : ℝ) * Real.log ((y : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (y : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ y by positivity]
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have hsq : ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2 ≤ eulerConstant ^ 2 * M := by
    rw [hM_sq, ← mul_pow]
    exact pow_le_pow_left₀ hlog1_nn heul 2
  calc ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2
      ≤ eulerConstant ^ 2 * M := hsq
    _ ≤ eulerConstant ^ 2 * (2 * D) := mul_le_mul_of_nonneg_left hM_le_2D (sq_nonneg _)
    _ = 2 * eulerConstant ^ 2 * D := by ring

def badFactor (b : ℕ) : ℝ :=
  ∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (1 + quadWgt p)

lemma badFactor_pos (b : ℕ) : 0 < badFactor b := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨hpF, hp4⟩ := Finset.mem_filter.mp hp
  linarith [quadWgt_pos (Nat.prime_of_mem_primeFactors hpF) hp4]

lemma prod_le_prod_of_subset_real {s t : Finset ℕ} (f : ℕ → ℝ) (hst : s ⊆ t)
    (h1 : ∀ p ∈ t, 1 ≤ f p) : (∏ p ∈ s, f p) ≤ ∏ p ∈ t, f p := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hge1 : (1 : ℝ) ≤ ∏ p ∈ t \ s, f p := by
    calc (1 : ℝ) = ∏ _p ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ t \ s, f p :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1)
  have hnn : 0 ≤ ∏ p ∈ s, f p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (h1 p (hst hp))
  calc (∏ p ∈ s, f p) = 1 * (∏ p ∈ s, f p) := (one_mul _).symm
    _ ≤ (∏ p ∈ t \ s, f p) * (∏ p ∈ s, f p) := mul_le_mul_of_nonneg_right hge1 hnn

lemma quadDenom_wheel_le_mul_badFactor (y b z : ℕ) (hb : 0 < b) :
    quadDenom (wheel y) z ≤ quadDenom (wheelCoprime y b) z * badFactor b := by
  let S₁ := splitPrimesCoprime y b
  let S₂ := (splitPrimes y).filter (fun q => q ∣ b)
  let P₁ := wheelCoprime y b
  let P₂ := ∏ q ∈ S₂, q
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : S₁ ∪ S₂ = splitPrimes y := by
    ext q
    simp only [S₁, S₂, splitPrimesCoprime, Finset.mem_union, Finset.mem_filter]
    by_cases h : q ∣ b <;> tauto
  have hPeq : wheel y = P₁ * P₂ := by
    unfold wheel P₁ P₂ wheelCoprime
    rw [← hunion, Finset.prod_union hdisj]
  have hcop : P₁.Coprime P₂ :=
    Nat.coprime_of_squarefree_mul (hPeq ▸ wheel_sq y)
  have hP1sq : Squarefree P₁ := wheelCoprime_sq y b
  have hP2sq : Squarefree P₂ := (wheel_sq y).squarefree_of_dvd ⟨P₁, by rw [mul_comm, hPeq]⟩
  have hP2fac : P₂.primeFactors = S₂ :=
    Nat.primeFactors_prod fun q hq => (mem_split (Finset.mem_filter.mp hq).1).1
  have hdecomp : quadDenom (wheel y) z =
      ∑ d₁ ∈ P₁.divisors, ∑ d₂ ∈ P₂.divisors,
        if d₁ * d₂ ≤ z then quadTerm d₁ * quadTerm d₂ else 0 := by
    unfold quadDenom
    rw [hPeq, OAI.Problem337.SelbergOptimal.sum_coprime_divisors hcop]
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    have h1 := hP1sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁)
    have h2 := hP2sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂)
    have hc := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd₂)
    rw [quadTerm_mul_coprime h1 h2 hc]
  have hsumP2 : (∑ d₂ ∈ P₂.divisors, quadTerm d₂) = ∏ q ∈ S₂, (1 + quadWgt q) := by
    have hmap : P₂.divisors = S₂.powerset.image (fun t => ∏ q ∈ t, q) := by
      ext d
      constructor
      · intro hd
        have hsq := hP2sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP2sq.ne_zero
        rw [hP2fac] at hmono
        exact Finset.mem_image.mpr
          ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
      · intro hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), hP2sq.ne_zero⟩
    have hprime (t : Finset ℕ) (ht : t ∈ S₂.powerset) : ∀ q ∈ t, q.Prime :=
      fun q hq => (mem_split (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hq)).1).1
    have hfac (t : Finset ℕ) (ht : t ∈ S₂.powerset) : (∏ q ∈ t, q).primeFactors = t :=
      Nat.primeFactors_prod (hprime t ht)
    rw [hmap, Finset.sum_image (fun a ha b hb hh =>
      (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb))),
      Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro t ht
    have hsq := hP2sq.squarefree_of_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht))
    rw [quadTerm_eq_prod_quadWgt hsq, hfac t ht]
  have hS2_sub : S₂ ⊆ b.primeFactors.filter (fun p => p % 4 = 1) := by
    intro q hq
    obtain ⟨hqsp, hqb⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqP, _, hq4⟩ := mem_split hqsp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqP, hqb, hb.ne'⟩, hq4⟩
  have hprod_le : (∏ q ∈ S₂, (1 + quadWgt q)) ≤ badFactor b := by
    unfold badFactor
    refine prod_le_prod_of_subset_real _ hS2_sub fun p hp => ?_
    obtain ⟨hpF, hp4⟩ := Finset.mem_filter.mp hp
    linarith [quadWgt_pos (Nat.prime_of_mem_primeFactors hpF) hp4]
  have hD1_nn : 0 ≤ quadDenom P₁ z := by
    apply Finset.sum_nonneg
    intro d hd
    split_ifs
    · exact (quadTerm_pos_of_dvd_wheel ((Nat.dvd_of_mem_divisors hd).trans (wheelCoprime_dvd_wheel y b))).le
    · exact le_rfl
  rw [hdecomp]
  calc (∑ d₁ ∈ P₁.divisors, ∑ d₂ ∈ P₂.divisors,
          if d₁ * d₂ ≤ z then quadTerm d₁ * quadTerm d₂ else 0)
      ≤ ∑ d₁ ∈ P₁.divisors, ∑ d₂ ∈ P₂.divisors,
          (if d₁ ≤ z then quadTerm d₁ else 0) * quadTerm d₂ := by
        apply Finset.sum_le_sum; intro d₁ hd₁
        apply Finset.sum_le_sum; intro d₂ hd₂
        have hd1w : d₁ ∣ wheel y := (Nat.dvd_of_mem_divisors hd₁).trans (wheelCoprime_dvd_wheel y b)
        have hd2w : d₂ ∣ wheel y := (Nat.dvd_of_mem_divisors hd₂).trans ⟨P₁, by rw [mul_comm, hPeq]⟩
        have ht1 := (quadTerm_pos_of_dvd_wheel hd1w).le
        have ht2 := (quadTerm_pos_of_dvd_wheel hd2w).le
        have hd2pos : 1 ≤ d₂ := Nat.pos_of_mem_divisors hd₂
        by_cases hmul : d₁ * d₂ ≤ z
        · have hd1z : d₁ ≤ z := (Nat.le_mul_of_pos_right d₁ hd2pos).trans hmul
          simp [hmul, hd1z]
        · rw [ite_eq_right hmul]
          split_ifs <;> positivity
    _ = quadDenom P₁ z * (∑ d₂ ∈ P₂.divisors, quadTerm d₂) := by
        unfold quadDenom
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d₁ _
        rw [Finset.mul_sum]
    _ = quadDenom P₁ z * ∏ q ∈ S₂, (1 + quadWgt q) := by rw [hsumP2]
    _ ≤ quadDenom P₁ z * badFactor b := mul_le_mul_of_nonneg_left hprod_le hD1_nn

def badConst : ℝ := Real.exp (10 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)

lemma badConst_pos : 0 < badConst := Real.exp_pos _

lemma badFactor_le_sum_squarefree_divisors {b : ℕ} (hb : 0 < b) :
    badFactor b ≤ ∑ k ∈ b.divisors.filter Squarefree,
      (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) := by
  classical
  have h1 : badFactor b ≤ ∏ p ∈ b.primeFactors, (1 + 10 / (p : ℝ)) := by
    unfold badFactor
    calc (∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (1 + quadWgt p))
        ≤ ∏ p ∈ b.primeFactors.filter (fun p => p % 4 = 1), (1 + 10 / (p : ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            obtain ⟨hpF, hp4⟩ := Finset.mem_filter.mp hp
            linarith [quadWgt_pos (Nat.prime_of_mem_primeFactors hpF) hp4]
          · intro p hp
            obtain ⟨hpF, hp4⟩ := Finset.mem_filter.mp hp
            linarith [quadWgt_le_ten_div (Nat.prime_of_mem_primeFactors hpF) hp4]
      _ ≤ ∏ p ∈ b.primeFactors, (1 + 10 / (p : ℝ)) := by
          refine prod_le_prod_of_subset_real _ (Finset.filter_subset _ _) fun p _ => ?_
          have : (0 : ℝ) ≤ 10 / (p : ℝ) := by positivity
          linarith
  have hmap : b.divisors.filter Squarefree = b.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hkb, _⟩, hksq⟩
      refine ⟨k.primeFactors, Nat.primeFactors_mono hkb hb.ne',
        Nat.prod_primeFactors_of_squarefree hksq⟩
    · rintro ⟨s, hs, rfl⟩
      have hP : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hdv : (∏ p ∈ s, p) ∣ b := by
        rw [prod_prime_dvd_iff hP]
        intro p hp; exact Nat.dvd_of_mem_primeFactors (hs hp)
      have hsq : Squarefree (∏ p ∈ s, p) := by
        have hrad : (∏ p ∈ b.primeFactors, p) = ∏ p ∈ b.primeFactors, p := rfl
        have hrad_sq : Squarefree (∏ p ∈ b.primeFactors, p) := by
          apply (squarefree_primorial b).squarefree_of_dvd
          rw [primorial_eq_prod_primesLE]
          apply Finset.prod_dvd_prod_of_subset
          intro p hp
          exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors hp),
            Nat.prime_of_mem_primeFactors hp⟩
        exact hrad_sq.squarefree_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hs)
      exact ⟨⟨hdv, hb.ne'⟩, hsq⟩
  have hfac (s : Finset ℕ) (hs : s ∈ b.primeFactors.powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  have h2 : (∏ p ∈ b.primeFactors, (1 + 10 / (p : ℝ))) =
      ∑ k ∈ b.divisors.filter Squarefree, (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) := by
    rw [hmap, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ hh =>
      (hfac s₁ hs₁).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac s₂ hs₂))),
      Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hfac s hs, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  exact h1.trans_eq h2

lemma sum_badFactor_le (M : ℕ) :
    (∑ b ∈ Finset.Icc 1 M, badFactor b) ≤ badConst * (M : ℝ) := by
  classical
  have h1 : (∑ b ∈ Finset.Icc 1 M, badFactor b) ≤
      ∑ b ∈ Finset.Icc 1 M, ∑ k ∈ b.divisors.filter Squarefree,
        (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) := by
    apply Finset.sum_le_sum
    intro b hb
    exact badFactor_le_sum_squarefree_divisors (Finset.mem_Icc.mp hb).1
  have hswap : (∑ b ∈ Finset.Icc 1 M, ∑ k ∈ b.divisors.filter Squarefree,
        (10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) =
      ∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
        ((10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) *
          ((((Finset.Icc 1 M).filter (fun b => k ∣ b)).card : ℕ) : ℝ) := by
    have hinner : ∀ b ∈ Finset.Icc 1 M,
        (∑ k ∈ b.divisors.filter Squarefree, (10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) =
        ∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
          if k ∣ b then (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) else 0 := by
      intro b hb
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hb
      constructor
      · rintro ⟨⟨hkb, _⟩, hksq⟩
        exact ⟨⟨⟨Nat.pos_of_ne_zero hksq.ne_zero, (Nat.le_of_dvd hb1 hkb).trans hbM⟩, hksq⟩, hkb⟩
      · rintro ⟨⟨_, hksq⟩, hkb⟩
        exact ⟨⟨hkb, by omega⟩, hksq⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmult_card : ∀ k ∈ (Finset.Icc 1 M).filter Squarefree,
      ((((Finset.Icc 1 M).filter (fun b => k ∣ b)).card : ℕ) : ℝ) ≤ (M : ℝ) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hcard : ((Finset.Icc 1 M).filter (fun b => k ∣ b)).card ≤ M / k := by
      have hsub : (Finset.Icc 1 M).filter (fun b => k ∣ b) ⊆
          (Finset.Icc 1 (M / k)).image (fun m => k * m) := by
        intro b hb
        obtain ⟨hbI, hkb⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hbI
        refine Finset.mem_image.mpr ⟨b / k, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hbM⟩,
          Nat.mul_div_cancel' hkb⟩
        exact Nat.div_pos (Nat.le_of_dvd hb1 hkb) hk1
      calc ((Finset.Icc 1 M).filter (fun b => k ∣ b)).card
          ≤ ((Finset.Icc 1 (M / k)).image (fun m => k * m)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (M / k)).card := Finset.card_image_le
        _ = M / k := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
  have h2 : (∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
        ((10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) *
          ((((Finset.Icc 1 M).filter (fun b => k ∣ b)).card : ℕ) : ℝ)) ≤
      (M : ℝ) * ∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
        (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hc := hmult_card k hk
    calc ((10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) *
            ((((Finset.Icc 1 M).filter (fun b => k ∣ b)).card : ℕ) : ℝ)
        ≤ ((10 : ℝ) ^ k.primeFactors.card / (k : ℝ)) * ((M : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (M : ℝ) * ((10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2) := by ring
  have heul : (∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
        (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2) ≤ badConst := by
    have hsub : (Finset.Icc 1 M).filter Squarefree ⊆
        M.primesLE.powerset.image (fun s => ∏ p ∈ s, p) := by
      intro k hk
      obtain ⟨hkI, hksq⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hkI
      refine Finset.mem_image.mpr ⟨k.primeFactors, Finset.mem_powerset.mpr ?_,
        Nat.prod_primeFactors_of_squarefree hksq⟩
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hk1 (Nat.dvd_of_mem_primeFactors hp)).trans hkM,
        Nat.prime_of_mem_primeFactors hp⟩
    have hfac (s : Finset ℕ) (hs : s ∈ M.primesLE.powerset) : (∏ p ∈ s, p).primeFactors = s :=
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hs hp)
    have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    calc (∑ k ∈ (Finset.Icc 1 M).filter Squarefree, (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2)
        ≤ ∑ k ∈ M.primesLE.powerset.image (fun s => ∏ p ∈ s, p),
            (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ s ∈ M.primesLE.powerset, (10 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ hh =>
            (hfac s₁ hs₁).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac s₂ hs₂)))]
          apply Finset.sum_congr rfl; intro s hs; rw [hfac s hs]
      _ = ∏ p ∈ M.primesLE, (1 + 10 / (p : ℝ) ^ 2) := by
          rw [Finset.prod_one_add]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, Nat.cast_prod]
      _ ≤ ∏ p ∈ M.primesLE, Real.exp (10 / (p : ℝ) ^ 2) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro p _; linarith [Real.add_one_le_exp (10 / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ M.primesLE, 10 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ badConst := by
          unfold badConst
          apply Real.exp_le_exp.mpr
          have h10 : (∑ p ∈ M.primesLE, 10 / (p : ℝ) ^ 2) =
              10 * ∑ p ∈ M.primesLE, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          rw [h10]
          exact mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum M.primesLE (fun _ _ => by positivity))
            (by norm_num)
  calc (∑ b ∈ Finset.Icc 1 M, badFactor b)
      ≤ (M : ℝ) * ∑ k ∈ (Finset.Icc 1 M).filter Squarefree,
          (10 : ℝ) ^ k.primeFactors.card / (k : ℝ) ^ 2 := (h1.trans_eq hswap).trans h2
    _ ≤ (M : ℝ) * badConst := mul_le_mul_of_nonneg_left heul (Nat.cast_nonneg M)
    _ = badConst * (M : ℝ) := mul_comm _ _

theorem sum_weighted_badFactor_le (A : ℕ) (hA : 1 ≤ A) :
    (∑ b ∈ Finset.Icc 1 A, (1 + ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ)) * badFactor b) ≤
      8 * badConst * (A : ℝ) := by
  classical
  set K := Nat.log 2 A
  have hpart : (∑ b ∈ Finset.Icc 1 A, (1 + ((K - Nat.log 2 b : ℕ) : ℝ)) * badFactor b) =
      ∑ t ∈ Finset.range (K + 1),
        ((t : ℝ) + 1) * ∑ b ∈ (Finset.Icc 1 A).filter (fun b => K - Nat.log 2 b = t), badFactor b := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 A) (t := Finset.range (K + 1)) (g := fun b => K - Nat.log 2 b)
      (f := fun b => (1 + ((K - Nat.log 2 b : ℕ) : ℝ)) * badFactor b)
      (fun b _ => Finset.mem_range.mpr (by omega))
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
    ring
  rw [hpart]
  calc (∑ t ∈ Finset.range (K + 1),
          ((t : ℝ) + 1) * ∑ b ∈ (Finset.Icc 1 A).filter (fun b => K - Nat.log 2 b = t), badFactor b)
      ≤ ∑ t ∈ Finset.range (K + 1),
          ((t : ℝ) + 1) * (badConst * (2 * (A : ℝ) / (2 : ℝ) ^ t)) := by
        apply Finset.sum_le_sum
        intro t ht
        have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsub : (Finset.Icc 1 A).filter (fun b => K - Nat.log 2 b = t) ⊆
            Finset.Icc 1 ((2 * A) / 2 ^ t) := by
          intro b hb
          obtain ⟨hbI, hbt⟩ := Finset.mem_filter.mp hb
          obtain ⟨hb1, hbA⟩ := Finset.mem_Icc.mp hbI
          have hlog_le : Nat.log 2 b ≤ K := Nat.log_mono_right hbA
          have hlog_eq : t + Nat.log 2 b = K := by omega
          have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
          have h2K : 2 ^ K ≤ A := Nat.pow_log_le_self 2 (by omega)
          have hmul : b * 2 ^ t ≤ 2 * A := by
            calc b * 2 ^ t ≤ 2 ^ (Nat.log 2 b + 1) * 2 ^ t :=
                  Nat.mul_le_mul_right _ hb_lt.le
              _ = 2 ^ (Nat.log 2 b + 1 + t) := (pow_add 2 _ _).symm
              _ = 2 ^ (K + 1) := by congr 1; omega
              _ = 2 * 2 ^ K := by rw [pow_succ']
              _ ≤ 2 * A := Nat.mul_le_mul_left 2 h2K
          exact Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (pow_pos (by norm_num) t)).mpr hmul⟩
        have hsum_le : (∑ b ∈ (Finset.Icc 1 A).filter (fun b => K - Nat.log 2 b = t), badFactor b) ≤
            badConst * (2 * (A : ℝ) / (2 : ℝ) ^ t) := by
          calc (∑ b ∈ (Finset.Icc 1 A).filter (fun b => K - Nat.log 2 b = t), badFactor b)
              ≤ ∑ b ∈ Finset.Icc 1 ((2 * A) / 2 ^ t), badFactor b :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => (badFactor_pos b).le)
            _ ≤ badConst * (((2 * A) / 2 ^ t : ℕ) : ℝ) := sum_badFactor_le _
            _ ≤ badConst * (((2 * A : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left Nat.cast_div_le badConst_pos.le
            _ = badConst * (2 * (A : ℝ) / (2 : ℝ) ^ t) := by push_cast; rfl
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * badConst * (A : ℝ) * ∑ t ∈ Finset.range (K + 1), ((t : ℝ) + 1) / (2 : ℝ) ^ t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    _ ≤ 2 * badConst * (A : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left (sum_div_two_pow_le_four K) (by have := badConst_pos; positivity)
    _ = 8 * badConst * (A : ℝ) := by ring

/-- Optimal Selberg upper bound on a single rectangle `(A₁, L₁) × (A₂, L₂)` for fixed `(b, s)`. -/
theorem rect_sifted_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ (A₁ L₁ A₂ L₂ b : ℕ) (s : ℤ) (y z : ℕ),
        0 < b → (s = 1 ∨ s = -1) → 1 ≤ z →
        ((((quadFiber A₁ L₁ A₂ L₂ b s).filter
          (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℕ) : ℝ) ≤
          (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) / quadDenom (wheelCoprime y b) z +
            C_err * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * ε) *
              ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε +
                ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hDisc⟩ := quadFiber_multSum_discrepancy hε
  obtain ⟨C_τ, hCτ, hDiv⟩ := card_divisors_le_rpow hε
  refine ⟨C_τ ^ 3 * max C₁ C₂, by positivity, ?_⟩
  intro A₁ L₁ A₂ L₂ b s y z hb hs hz
  let sv := rectSieve A₁ L₁ A₂ L₂ b s y
  have hsel := OAI.Problem337.SelbergOptimal.siftedSum_le sv hz
  rw [rectSieve_siftedSum, rectSieve_normalizer] at hsel
  have herr1 := OAI.Problem337.SelbergError.errSum_lambdaSquared_le sv
    (OAI.Problem337.SelbergOptimal.optimalWeight sv z)
  set E_uni := C_τ ^ 3 * max C₁ C₂ * ((z : ℝ) ^ 2) ^ (3 * ε) *
    ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε +
      ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε))
  have hrem_uni : ∀ d₁ ∈ sv.prodPrimes.divisors, ∀ d₂ ∈ sv.prodPrimes.divisors,
      |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁| *
        |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂| *
        |sv.rem (Nat.lcm d₁ d₂)| ≤
        if d₁ ≤ z ∧ d₂ ≤ z then E_uni else 0 := by
    intro d₁ hd₁ d₂ hd₂
    by_cases hle : d₁ ≤ z ∧ d₂ ≤ z
    · rw [ite_eq_left hle]
      have hw1 : |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁| ≤ 1 := by
        rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula sv z d₁ (Nat.dvd_of_mem_divisors hd₁)]
        convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one sv hz
          (Nat.dvd_of_mem_divisors hd₁) using 1
        unfold OAI.Problem337.SelbergOptimal.complementNormalizer
        congr 1; ring
      have hw2 : |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂| ≤ 1 := by
        rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula sv z d₂ (Nat.dvd_of_mem_divisors hd₂)]
        convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one sv hz
          (Nat.dvd_of_mem_divisors hd₂) using 1
        unfold OAI.Problem337.SelbergOptimal.complementNormalizer
        congr 1; ring
      have hw12 : |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁| *
          |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂| ≤ 1 :=
        (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      set m := Nat.lcm d₁ d₂
      have hm_dvd : m ∣ wheelCoprime y b :=
        Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂)
      have hm_sq : Squarefree m := (wheelCoprime_sq y b).squarefree_of_dvd hm_dvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
      have hm_4 : ∀ p ∈ m.primeFactors, p % 4 = 1 :=
        fun p hp => mem_primeFactors_wheelCoprime_mod_four hm_dvd hp
      have hm_cop : m.Coprime b := (wheelCoprime_coprime_b y b).coprime_dvd_left hm_dvd
      have hm_le : m ≤ z ^ 2 := by
        have h1 : m ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
        have h2 : m ≤ d₁ * d₂ :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂)) h1
        exact h2.trans (by rw [sq]; exact Nat.mul_le_mul hle.1 hle.2)
      have hm_leR : (m : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hm_le
      have h6_le : (6 : ℝ) ^ m.primeFactors.card ≤ C_τ ^ 3 * ((z : ℝ) ^ 2) ^ (3 * ε) := by
        calc (6 : ℝ) ^ m.primeFactors.card
            ≤ (m.divisors.card : ℝ) ^ 3 := six_pow_primeFactors_le hm_sq.ne_zero
          _ ≤ (C_τ * (m : ℝ) ^ ε) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv m hm_sq.ne_zero) 3
          _ = C_τ ^ 3 * ((m : ℝ) ^ ε) ^ 3 := mul_pow _ _ 3
          _ = C_τ ^ 3 * (m : ℝ) ^ (3 * ε) := by
              rw [← Real.rpow_natCast ((m : ℝ) ^ ε) 3, ← Real.rpow_mul (Nat.cast_nonneg m),
                Nat.cast_ofNat, mul_comm ε 3]
          _ ≤ C_τ ^ 3 * ((z : ℝ) ^ 2) ^ (3 * ε) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_leR (by positivity)
      have hbm_leR : ((b * m : ℕ) : ℝ) ≤ (b : ℝ) * (z : ℝ) ^ 2 := by
        push_cast; exact mul_le_mul_of_nonneg_left hm_leR (Nat.cast_nonneg b)
      have hrem_m : |sv.rem m| ≤ E_uni := by
        have hd := hDisc A₁ L₁ A₂ L₂ b s m hb hs hm_sq hm_4 hm_cop
        have hrem_eq : sv.rem m =
            ((((quadFiber A₁ L₁ A₂ L₂ b s).filter (fun p => m ∣ quadVal b s p)).card : ℕ) : ℝ) -
              (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) * quadDensity m := by
          unfold BoundingSieve.rem
          rw [rectSieve_multSum]
          dsimp only [sv, rectSieve]
          ring
        rw [hrem_eq]
        have hinner : (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * C₁ * ((b * m : ℕ) : ℝ) ^ ε +
            C₂ * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤
            max C₁ C₂ * ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε +
              ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε)) := by
          have hp1 : ((b * m : ℕ) : ℝ) ^ ε ≤ ((b : ℝ) * (z : ℝ) ^ 2) ^ ε :=
            Real.rpow_le_rpow (by positivity) hbm_leR hε.le
          have hp2 : ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤
              ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε) :=
            Real.rpow_le_rpow (by positivity) hbm_leR (by linarith)
          have hC1m : C₁ ≤ max C₁ C₂ := le_max_left _ _
          have hC2m : C₂ ≤ max C₁ C₂ := le_max_right _ _
          have hA1 : (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * C₁ * ((b * m : ℕ) : ℝ) ^ ε ≤
              max C₁ C₂ * ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε) := by
            calc (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * C₁ * ((b * m : ℕ) : ℝ) ^ ε
                ≤ (((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * max C₁ C₂ * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε := by
                  gcongr
              _ = _ := by ring
          have hA2 : C₂ * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤
              max C₁ C₂ * ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε) := by gcongr
          linarith
        calc |((((quadFiber A₁ L₁ A₂ L₂ b s).filter (fun p => m ∣ quadVal b s p)).card : ℕ) : ℝ) -
                (L₁ : ℝ) * (L₂ : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) * quadDensity m|
            ≤ (6 : ℝ) ^ m.primeFactors.card *
                ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * C₁ * ((b * m : ℕ) : ℝ) ^ ε +
                  C₂ * ((b * m : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε)) := hd
          _ ≤ (C_τ ^ 3 * ((z : ℝ) ^ 2) ^ (3 * ε)) *
                (max C₁ C₂ * ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε +
                  ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε))) :=
              mul_le_mul h6_le hinner (by positivity) (by positivity)
          _ = E_uni := by dsimp only [E_uni]; ring
      calc |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁| *
              |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂| * |sv.rem m|
          ≤ 1 * E_uni := mul_le_mul hw12 hrem_m (abs_nonneg _) zero_le_one
        _ = E_uni := one_mul _
    · rw [ite_eq_right hle]
      have h0 : OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁ = 0 ∨
          OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂ = 0 := by
        by_cases h1 : d₁ ≤ z
        · have h2 : z < d₂ := by omega
          exact Or.inr (OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt sv h2)
        · exact Or.inl (OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt sv (by omega))
      rcases h0 with h | h <;> simp [h]
  have hcard_le_z : (sv.prodPrimes.divisors.filter (fun d => d ≤ z)).card ≤ z := by
    have hsub : sv.prodPrimes.divisors.filter (fun d => d ≤ z) ⊆ Finset.Icc 1 z := by
      intro d hd
      obtain ⟨hdP, hdz⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have herr_bound : sv.errSum (BoundingSieve.lambdaSquared
      (OAI.Problem337.SelbergOptimal.optimalWeight sv z)) ≤ (z : ℝ) ^ 2 * E_uni := by
    calc sv.errSum (BoundingSieve.lambdaSquared (OAI.Problem337.SelbergOptimal.optimalWeight sv z))
        ≤ ∑ d₁ ∈ sv.prodPrimes.divisors, ∑ d₂ ∈ sv.prodPrimes.divisors,
            |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₁| *
              |OAI.Problem337.SelbergOptimal.optimalWeight sv z d₂| *
              |sv.rem (Nat.lcm d₁ d₂)| := herr1
      _ ≤ ∑ d₁ ∈ sv.prodPrimes.divisors, ∑ d₂ ∈ sv.prodPrimes.divisors,
            if d₁ ≤ z ∧ d₂ ≤ z then E_uni else 0 := by
          apply Finset.sum_le_sum; intro d₁ hd₁
          apply Finset.sum_le_sum; intro d₂ hd₂
          exact hrem_uni d₁ hd₁ d₂ hd₂
      _ = ((sv.prodPrimes.divisors.filter (fun d => d ≤ z)).card : ℝ) ^ 2 * E_uni := by
          have h1 : ∀ d₁ ∈ sv.prodPrimes.divisors,
              (∑ d₂ ∈ sv.prodPrimes.divisors, if d₁ ≤ z ∧ d₂ ≤ z then E_uni else 0) =
                if d₁ ≤ z then ((sv.prodPrimes.divisors.filter (fun d => d ≤ z)).card : ℝ) * E_uni
                else 0 := by
            intro d₁ _
            by_cases h1 : d₁ ≤ z
            · simp only [h1, true_and, ite_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            · simp [h1]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (z : ℝ) ^ 2 * E_uni := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp only [E_uni]; positivity)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le_z) 2
  have hfin : (z : ℝ) ^ 2 * E_uni =
      C_τ ^ 3 * max C₁ C₂ * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * ε) *
        ((((L₁ : ℝ) + (L₂ : ℝ)) / (b : ℝ) + 4) * ((b : ℝ) * (z : ℝ) ^ 2) ^ ε +
          ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + ε)) := by
    dsimp only [E_uni]; ring
  rw [hfin] at herr_bound
  exact hsel.trans (add_le_add le_rfl herr_bound)

/-! ### Section 5: Gaussian reduction, dyadic covering, asymptotic bound, and final theorem -/

lemma gaussian_sign_norm {a0 b0 c0 d0 : ℤ} {k p q : ℕ}
    (hp_eq : a0 ^ 2 + b0 ^ 2 = (p : ℤ)) (ha0_pos : 0 < a0) (hb0_ne : b0 ≠ 0) (hd0_ne : d0 ≠ 0)
    (h2k_eq : (2 * k : ℤ) = a0 * c0 - b0 * d0) (hdet_eq : 1 = a0 * d0 + b0 * c0)
    (hq_div : c0 ^ 2 + d0 ^ 2 = (q : ℤ)) :
    ∃ (s : ℤ) (a b d : ℕ) (c2 : ℤ),
      (s = 1 ∨ s = -1) ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
      a ^ 2 + b ^ 2 = p ∧ c2.natAbs ^ 2 + d ^ 2 = q ∧
      (a : ℤ) * (d : ℤ) - s = (b : ℤ) * c2 ∧
      2 * k = ((a : ℤ) * c2 + (b : ℤ) * (d : ℤ)).natAbs := by
  have haZ : (a0.natAbs : ℤ) = a0 := Int.natAbs_of_nonneg ha0_pos.le
  obtain ⟨b, c1, hb_pos, hbc1, hc1_sq, hb_sq, h2k_c1⟩ :
      ∃ (b : ℕ) (c1 : ℤ), 0 < b ∧ (b : ℤ) * c1 = b0 * c0 ∧ c1 ^ 2 = c0 ^ 2 ∧
        (b : ℤ) ^ 2 = b0 ^ 2 ∧ ((a0.natAbs : ℤ) * c1 - (b : ℤ) * d0).natAbs = 2 * k := by
    by_cases hb0 : 0 < b0
    · refine ⟨b0.natAbs, c0, Int.natAbs_pos.mpr hb0_ne, ?_, rfl, ?_, ?_⟩
      · rw [Int.natAbs_of_nonneg hb0.le]
      · rw [Int.natAbs_of_nonneg hb0.le]
      · rw [haZ, Int.natAbs_of_nonneg hb0.le, ← h2k_eq]
        exact_mod_cast Int.natAbs_natCast (2 * k)
    · have hle : b0 ≤ 0 := by omega
      have hbZ : (b0.natAbs : ℤ) = -b0 := Int.ofNat_natAbs_of_nonpos hle
      refine ⟨b0.natAbs, -c0, Int.natAbs_pos.mpr hb0_ne, ?_, by ring, ?_, ?_⟩
      · rw [hbZ]; ring
      · rw [hbZ]; ring
      · rw [haZ, hbZ, show a0 * -c0 - -b0 * d0 = -(a0 * c0 - b0 * d0) by ring,
          Int.natAbs_neg, ← h2k_eq]
        exact_mod_cast Int.natAbs_natCast (2 * k)
  obtain ⟨s, d, c2, hs_cases, hd_pos, hc2_sq, hd_sq, hrel, h2k_c2⟩ :
      ∃ (s : ℤ) (d : ℕ) (c2 : ℤ), (s = 1 ∨ s = -1) ∧ 0 < d ∧ c2 ^ 2 = c0 ^ 2 ∧
        (d : ℤ) ^ 2 = d0 ^ 2 ∧ (a0.natAbs : ℤ) * (d : ℤ) - s = (b : ℤ) * c2 ∧
        2 * k = ((a0.natAbs : ℤ) * c2 + (b : ℤ) * (d : ℤ)).natAbs := by
    by_cases hd0 : 0 < d0
    · have hdZ : (d0.natAbs : ℤ) = d0 := Int.natAbs_of_nonneg hd0.le
      refine ⟨1, d0.natAbs, -c1, Or.inl rfl, Int.natAbs_pos.mpr hd0_ne, ?_, ?_, ?_, ?_⟩
      · rw [neg_sq]; exact hc1_sq
      · rw [hdZ]
      · rw [haZ, hdZ]; linear_combination -hdet_eq + hbc1
      · rw [hdZ, show (a0.natAbs : ℤ) * -c1 + (b : ℤ) * d0 = -((a0.natAbs : ℤ) * c1 - (b : ℤ) * d0) by ring,
          Int.natAbs_neg, h2k_c1]
    · have hle : d0 ≤ 0 := by omega
      have hdZ : (d0.natAbs : ℤ) = -d0 := Int.ofNat_natAbs_of_nonpos hle
      refine ⟨-1, d0.natAbs, c1, Or.inr rfl, Int.natAbs_pos.mpr hd0_ne, hc1_sq, ?_, ?_, ?_⟩
      · rw [hdZ]; ring
      · rw [haZ, hdZ]; linear_combination hdet_eq - hbc1
      · rw [hdZ, show (a0.natAbs : ℤ) * c1 + (b : ℤ) * -d0 = (a0.natAbs : ℤ) * c1 - (b : ℤ) * d0 by ring,
          h2k_c1]
  have hap : a0.natAbs ^ 2 + b ^ 2 = p := by
    have hZ : ((a0.natAbs ^ 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast; rw [sq_abs, hb_sq]; exact hp_eq
    exact_mod_cast hZ
  have hcq : c2.natAbs ^ 2 + d ^ 2 = q := by
    have hZ : ((c2.natAbs ^ 2 + d ^ 2 : ℕ) : ℤ) = (q : ℤ) := by
      push_cast; rw [sq_abs, hc2_sq, hd_sq]; exact hq_div
    exact_mod_cast hZ
  exact ⟨s, a0.natAbs, b, d, c2, hs_cases, Int.natAbs_pos.mpr ha0_pos.ne', hb_pos, hd_pos,
    hap, hcq, hrel, h2k_c2⟩

lemma exists_gaussian_normalized {x y k p q : ℕ} (hx : 12 ≤ x) (hy : 6 * y ≤ x)
    (hk : k ∈ Finset.Ioc (x / 2) x) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hprod : 4 * k ^ 2 + 1 = p * q) (hpx : x < 6 * p) (hqx : q ≤ 6 * x) :
    ∃ (s : ℤ) (a b d : ℕ),
      (s = 1 ∨ s = -1) ∧
      a ∈ Finset.Icc 1 (Nat.sqrt (2 * x)) ∧
      b ∈ Finset.Icc 1 (Nat.sqrt (2 * x)) ∧
      d ∈ Finset.Icc 1 (Nat.sqrt (6 * x)) ∧
      a * d ≤ b * Nat.sqrt (6 * x) + 1 ∧
      (b : ℤ) ∣ ((a : ℤ) * (d : ℤ) - s) ∧
      (wheelCoprime y b).Coprime (quadVal b s (a, d)) ∧
      2 * k = ((a : ℤ) * (((a : ℤ) * (d : ℤ) - s) / (b : ℤ)) + (b : ℤ) * (d : ℤ)).natAbs := by
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ioc.mp hk
  have hk_pos : 0 < k := by omega
  have h2k_pos : 0 < 2 * k := by omega
  have hp2 : 2 < p := by omega
  have h2k_sq : (2 * k) ^ 2 + 1 = p * q := by linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
  have hp_dvd : p ∣ (2 * k) ^ 2 + 1 := ⟨q, h2k_sq⟩
  obtain ⟨a0, b0, c0, d0, hp_eq, ha0_pos, hb0_ne, h2k_eq, hdet_eq, hq_div⟩ :=
    Conjectures.QuadraticPrimes.SieveTerminalGaussian (2 * k) p h2k_pos hp hp2 hp_dvd
  have hq_quot : ((2 * k) ^ 2 + 1) / p = q := by
    rw [h2k_sq, Nat.mul_div_cancel_left q hp.pos]
  rw [hq_quot] at hq_div
  have hd0_ne : d0 ≠ 0 := by
    intro hd0
    rw [hd0, zero_pow (by norm_num), add_zero] at hq_div
    have hq_sq : c0.natAbs ^ 2 = q := by
      have hc : ((c0.natAbs ^ 2 : ℕ) : ℤ) = (q : ℤ) := by
        push_cast; rw [sq_abs]; exact hq_div
      exact_mod_cast hc
    have hcdvd : c0.natAbs ∣ q := ⟨c0.natAbs, by rw [← hq_sq, sq]⟩
    rcases hq.eq_one_or_self_of_dvd c0.natAbs hcdvd with h1 | hself
    · rw [h1] at hq_sq; have := hq.two_le; omega
    · rw [hself] at hq_sq
      have h1 : q * q = q * 1 := by rw [← sq, hq_sq, mul_one]
      have h2 := Nat.mul_left_cancel hq.pos h1
      have := hq.two_le
      omega
  have hp_le_2x : p ≤ 2 * x := by
    have h1 : p * p < p * q := Nat.mul_lt_mul_of_pos_left hpq hp.pos
    have h2 : 4 * k ^ 2 + 1 ≤ 4 * x ^ 2 + 1 := by
      have := Nat.pow_le_pow_left hk_hi 2
      omega
    by_contra hgt
    have hge : 2 * x + 1 ≤ p := by omega
    have h3 : (2 * x + 1) * (2 * x + 1) ≤ p * p := Nat.mul_le_mul hge hge
    nlinarith only [h1, h2, h3, hprod]
  obtain ⟨s, a, b, d, c2, hs_cases, ha_pos, hb_pos, hd_pos, hap, hcq, hrel, h2k_c2⟩ :=
    gaussian_sign_norm hp_eq ha0_pos hb0_ne hd0_ne (by push_cast at h2k_eq; exact h2k_eq) hdet_eq hq_div
  have hbdvd : (b : ℤ) ∣ ((a : ℤ) * (d : ℤ) - s) := ⟨c2, hrel⟩
  have hc2_eq : ((a : ℤ) * (d : ℤ) - s) / (b : ℤ) = c2 := by
    rw [hrel, Int.mul_ediv_cancel_left c2 (by exact_mod_cast hb_pos.ne')]
  have ha_le : a ≤ Nat.sqrt (2 * x) :=
    Nat.le_sqrt'.mpr ((Nat.le_add_right _ _).trans (hap.le.trans hp_le_2x))
  have hb_le : b ≤ Nat.sqrt (2 * x) :=
    Nat.le_sqrt'.mpr ((Nat.le_add_left _ _).trans (hap.le.trans hp_le_2x))
  have hd_le : d ≤ Nat.sqrt (6 * x) :=
    Nat.le_sqrt'.mpr ((Nat.le_add_left _ _).trans (hcq.le.trans hqx))
  have hc2_le : c2.natAbs ≤ Nat.sqrt (6 * x) :=
    Nat.le_sqrt'.mpr ((Nat.le_add_right _ _).trans (hcq.le.trans hqx))
  have had_le : a * d ≤ b * Nat.sqrt (6 * x) + 1 := by
    have hc2_ub : c2 ≤ (Nat.sqrt (6 * x) : ℤ) :=
      (le_abs_self c2).trans (by rw [← Int.natCast_natAbs]; exact_mod_cast hc2_le)
    have hs_ub : s ≤ 1 := by rcases hs_cases with h | h <;> omega
    have hZ : ((a * d : ℕ) : ℤ) ≤ ((b * Nat.sqrt (6 * x) + 1 : ℕ) : ℤ) := by
      push_cast
      have hmul : (b : ℤ) * c2 ≤ (b : ℤ) * (Nat.sqrt (6 * x) : ℤ) :=
        mul_le_mul_of_nonneg_left hc2_ub (by positivity)
      linarith
    exact_mod_cast hZ
  have hval_eq : quadVal b s (a, d) = p * q := by
    unfold quadVal
    dsimp only
    rw [hc2_eq, hap, hcq]
  have hcop : (wheelCoprime y b).Coprime (quadVal b s (a, d)) := by
    rw [hval_eq]
    unfold wheelCoprime
    apply Nat.coprime_prod_left_iff.mpr
    intro ℓ hℓ
    obtain ⟨hℓP, hℓy, _, _⟩ := mem_splitPrimesCoprime hℓ
    have hℓ_lt_p : ℓ < p := by omega
    have hℓ_lt_q : ℓ < q := by omega
    exact ((Nat.coprime_primes hℓP hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes hℓP hq).mpr (by omega))
  have h2k_fin : 2 * k = ((a : ℤ) * (((a : ℤ) * (d : ℤ) - s) / (b : ℤ)) + (b : ℤ) * (d : ℤ)).natAbs := by
    rw [hc2_eq]; exact h2k_c2
  exact ⟨s, a, b, d, hs_cases, Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩,
    Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, had_le, hbdvd, hcop, h2k_fin⟩

def dyadL1 (A j : ℕ) : ℕ := min (2 ^ (j + 1)) (A + 1) - 2 ^ j

def dyadL2 (B b j : ℕ) : ℕ := min B ((b * B + 1) / 2 ^ j)

lemma card_T_le_dyadic_sum {x y : ℕ} (hx : 12 ≤ x) (hy : 6 * y ≤ x)
    (T : Finset ℕ) (hTK : T ⊆ Finset.Ioc (x / 2) x)
    (hT : ∀ k ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 4 * k ^ 2 + 1 = p * q ∧
      x < 6 * p ∧ q ≤ 6 * x) :
    let A := Nat.sqrt (2 * x)
    let B := Nat.sqrt (6 * x)
    (T.card : ℝ) ≤
      ∑ s ∈ ({(1 : ℤ), -1} : Finset ℤ),
        ∑ b ∈ Finset.Icc 1 A,
          ∑ j ∈ Finset.range (Nat.log 2 A + 1),
            ((((quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
              (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℕ) : ℝ) := by
  classical
  dsimp only
  set A := Nat.sqrt (2 * x)
  set B := Nat.sqrt (6 * x)
  let signs : Finset ℤ := {(1 : ℤ), -1}
  let targetFinset :=
    signs.sigma fun s =>
      (Finset.Icc 1 A).sigma fun b =>
        (Finset.range (Nat.log 2 A + 1)).sigma fun j =>
          (quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
            (fun p => (wheelCoprime y b).Coprime (quadVal b s p))
  have hcard_target : targetFinset.card =
      ∑ s ∈ signs, ∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
        ((quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
          (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card := by
    simp [targetFinset, Finset.card_sigma]
  suffices hnat : T.card ≤ targetFinset.card by
    have hR : (T.card : ℝ) ≤ (targetFinset.card : ℝ) := by exact_mod_cast hnat
    rw [hcard_target] at hR
    simpa only [Nat.cast_sum] using hR
  have hex : ∀ k : ℕ, k ∈ T →
      ∃ (s : ℤ) (a b d : ℕ),
        (s = 1 ∨ s = -1) ∧
        a ∈ Finset.Icc 1 A ∧ b ∈ Finset.Icc 1 A ∧ d ∈ Finset.Icc 1 B ∧
        a * d ≤ b * B + 1 ∧
        (b : ℤ) ∣ ((a : ℤ) * (d : ℤ) - s) ∧
        (wheelCoprime y b).Coprime (quadVal b s (a, d)) ∧
        2 * k = ((a : ℤ) * (((a : ℤ) * (d : ℤ) - s) / (b : ℤ)) + (b : ℤ) * (d : ℤ)).natAbs := by
    intro k hk
    obtain ⟨p, q, hp, hq, hpq, hprod, hpx, hqx⟩ := hT k hk
    exact exists_gaussian_normalized hx hy (hTK hk) hp hq hpq hprod hpx hqx
  let enc (k : ℕ) : Σ _ : ℤ, Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ :=
    if hk : k ∈ T then
      let s := Classical.choose (hex k hk)
      let ha := Classical.choose_spec (hex k hk)
      let a := Classical.choose ha
      let hb := Classical.choose_spec ha
      let b := Classical.choose hb
      let hd := Classical.choose_spec hb
      let d := Classical.choose hd
      ⟨s, b, Nat.log 2 a, (a, d)⟩
    else ⟨1, 1, 0, (1, 1)⟩
  apply Finset.card_le_card_of_injOn enc
  · intro k hk
    have hk' : k ∈ T := Finset.mem_coe.mp hk
    dsimp only [enc]
    simp only [hk', dite_true]
    set s := Classical.choose (hex k hk')
    set ha := Classical.choose_spec (hex k hk')
    set a := Classical.choose ha
    set hb := Classical.choose_spec ha
    set b := Classical.choose hb
    set hd := Classical.choose_spec hb
    set d := Classical.choose hd
    obtain ⟨hs, haI, hbI, hdI, had_le, hbdvd, hcop, _⟩ := Classical.choose_spec hd
    obtain ⟨ha1, haA⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hd1, hdB⟩ := Finset.mem_Icc.mp hdI
    set j := Nat.log 2 a
    have hj_le : j ≤ Nat.log 2 A := Nat.log_mono_right haA
    have h2j_le : 2 ^ j ≤ a := Nat.pow_log_le_self 2 (by omega)
    have ha_lt : a < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hL1_eq : 2 ^ j + dyadL1 A j = min (2 ^ (j + 1)) (A + 1) := by
      unfold dyadL1
      have hmin : 2 ^ j ≤ min (2 ^ (j + 1)) (A + 1) :=
        le_min (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
      exact Nat.add_sub_of_le hmin
    have hd_div : d ≤ (b * B + 1) / 2 ^ j := by
      apply (Nat.le_div_iff_mul_le (pow_pos (by norm_num) j)).mpr
      calc d * 2 ^ j = 2 ^ j * d := mul_comm _ _
        _ ≤ a * d := Nat.mul_le_mul_right d h2j_le
        _ ≤ b * B + 1 := had_le
    have hd_L2 : d ≤ dyadL2 B b j := le_min hdB hd_div
    apply Finset.mem_coe.mpr
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · dsimp only
      simp only [signs, Finset.mem_insert, Finset.mem_singleton]
      exact hs
    · dsimp only
      refine Finset.mem_sigma.mpr ⟨hbI, ?_⟩
      dsimp only
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only; exact Finset.mem_range.mpr (by omega)
      · dsimp only
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hbdvd⟩, hcop⟩
        · dsimp only; rw [hL1_eq]; exact Finset.mem_Ico.mpr ⟨h2j_le, lt_min ha_lt (by omega)⟩
        · dsimp only; exact Finset.mem_Ico.mpr ⟨hd1, by change d < 1 + dyadL2 B b j; omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ T := Finset.mem_coe.mp hk₁
    have hk₂' : k₂ ∈ T := Finset.mem_coe.mp hk₂
    dsimp only [enc] at heq
    simp only [hk₁', hk₂', dite_true] at heq
    set s₁ := Classical.choose (hex k₁ hk₁')
    set ha₁ := Classical.choose_spec (hex k₁ hk₁')
    set a₁ := Classical.choose ha₁
    set hb₁ := Classical.choose_spec ha₁
    set b₁ := Classical.choose hb₁
    set hd₁ := Classical.choose_spec hb₁
    set d₁ := Classical.choose hd₁
    have h2k₁ := (Classical.choose_spec hd₁).2.2.2.2.2.2.2
    set s₂ := Classical.choose (hex k₂ hk₂')
    set ha₂ := Classical.choose_spec (hex k₂ hk₂')
    set a₂ := Classical.choose ha₂
    set hb₂ := Classical.choose_spec ha₂
    set b₂ := Classical.choose hb₂
    set hd₂ := Classical.choose_spec hb₂
    set d₂ := Classical.choose hd₂
    have h2k₂ := (Classical.choose_spec hd₂).2.2.2.2.2.2.2
    have hs_eq : s₁ = s₂ := congrArg Sigma.fst heq
    have htail1 : (⟨b₁, Nat.log 2 a₁, (a₁, d₁)⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ) =
        ⟨b₂, Nat.log 2 a₂, (a₂, d₂)⟩ := by
      have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact this
    have hb_eq : b₁ = b₂ := congrArg Sigma.fst htail1
    have htail2 : (⟨Nat.log 2 a₁, (a₁, d₁)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨Nat.log 2 a₂, (a₂, d₂)⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp htail1).2
    have hpair : (a₁, d₁) = (a₂, d₂) := eq_of_heq (Sigma.mk.inj_iff.mp htail2).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hpair
    have hd_eq : d₁ = d₂ := congrArg Prod.snd hpair
    have h2k_eq : 2 * k₁ = 2 * k₂ := by
      rw [h2k₁, h2k₂]
      change ((a₁ : ℤ) * (((a₁ : ℤ) * (d₁ : ℤ) - s₁) / (b₁ : ℤ)) + (b₁ : ℤ) * (d₁ : ℤ)).natAbs =
        ((a₂ : ℤ) * (((a₂ : ℤ) * (d₂ : ℤ) - s₂) / (b₂ : ℤ)) + (b₂ : ℤ) * (d₂ : ℤ)).natAbs
      rw [ha_eq, hb_eq, hd_eq, hs_eq]
    omega

lemma sum_dyad_main_for_b (A B b : ℕ) (_hA : 1 ≤ A) (hB : 1 ≤ B) (hb : b ∈ Finset.Icc 1 A) :
    (∑ j ∈ Finset.range (Nat.log 2 A + 1),
      (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2)) ≤
      2 * (B : ℝ) * (1 + ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ)) := by
  obtain ⟨hb1, hbA⟩ := Finset.mem_Icc.mp hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hphi : (b.totient : ℝ) / (b : ℝ) ^ 2 ≤ 1 / (b : ℝ) := by
    have h1 : (b.totient : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.totient_le b
    calc (b.totient : ℝ) / (b : ℝ) ^ 2 ≤ (b : ℝ) / (b : ℝ) ^ 2 := by gcongr
      _ = 1 / (b : ℝ) := by field_simp
  have hstep : ∀ j ∈ Finset.range (Nat.log 2 A + 1),
      (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) ≤
        if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ) := by
    intro j _
    have hL1 : (dyadL1 A j : ℝ) ≤ (2 : ℝ) ^ j := by
      have hnat : dyadL1 A j ≤ 2 ^ j := by
        unfold dyadL1
        apply Nat.sub_le_of_le_add
        calc min (2 ^ (j + 1)) (A + 1) ≤ 2 ^ (j + 1) := min_le_left _ _
          _ = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      exact_mod_cast hnat
    have hL2B : (dyadL2 B b j : ℝ) ≤ (B : ℝ) := by exact_mod_cast min_le_left B _
    have hL2div : (dyadL2 B b j : ℝ) ≤ ((b : ℝ) * (B : ℝ) + 1) / (2 : ℝ) ^ j := by
      have h1 : (dyadL2 B b j : ℝ) ≤ (((b * B + 1) / 2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast min_le_right B _
      have h2 : (((b * B + 1) / 2 ^ j : ℕ) : ℝ) ≤ ((b * B + 1 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
        Nat.cast_div_le
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
        h1.trans h2
    split_ifs
    · calc (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ j * (B : ℝ) * (1 / (b : ℝ)) := by gcongr
        _ = (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j := by ring
    · have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h1b : (1 : ℝ) / (b : ℝ) ≤ (B : ℝ) := by
        have h1 : (1 : ℝ) / (b : ℝ) ≤ 1 := by rw [div_le_one hbR]; exact_mod_cast hb1
        have h2 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        linarith
      calc (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ j * (((b : ℝ) * (B : ℝ) + 1) / (2 : ℝ) ^ j) * (1 / (b : ℝ)) := by gcongr
        _ = (B : ℝ) + 1 / (b : ℝ) := by field_simp [h2jpos.ne', hbR.ne']
        _ ≤ 2 * (B : ℝ) := by linarith
  have hlog_le : Nat.log 2 b ≤ Nat.log 2 A := Nat.log_mono_right hbA
  have hsplit : Finset.range (Nat.log 2 A + 1) =
      Finset.range (Nat.log 2 b + 1) ∪ Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (Nat.log 2 b + 1))
      (Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hgeom : (∑ j ∈ Finset.range (Nat.log 2 b + 1), (2 : ℝ) ^ j) ≤ 2 * (b : ℝ) := by
    have hsum : (∑ j ∈ Finset.range (Nat.log 2 b + 1), (2 : ℝ) ^ j) =
        (2 : ℝ) ^ (Nat.log 2 b + 1) - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (Nat.log 2 b + 1)
      linarith
    have hpow : (2 : ℝ) ^ (Nat.log 2 b + 1) ≤ 2 * (b : ℝ) := by
      have hnat : 2 ^ (Nat.log 2 b + 1) ≤ 2 * b := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast hnat
    linarith
  calc (∑ j ∈ Finset.range (Nat.log 2 A + 1),
          (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2))
      ≤ ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ) :=
        Finset.sum_le_sum hstep
    _ = (∑ j ∈ Finset.range (Nat.log 2 b + 1),
          if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ)) +
        (∑ j ∈ Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1),
          if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ)) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ = ((B : ℝ) / (b : ℝ)) * (∑ j ∈ Finset.range (Nat.log 2 b + 1), (2 : ℝ) ^ j) +
        ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ) * (2 * (B : ℝ)) := by
        have h1 : (∑ j ∈ Finset.range (Nat.log 2 b + 1),
            if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ)) =
            ((B : ℝ) / (b : ℝ)) * (∑ j ∈ Finset.range (Nat.log 2 b + 1), (2 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        have h2 : (∑ j ∈ Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1),
            if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ)) =
            ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ) * (2 * (B : ℝ)) := by
          have hcongr : (∑ j ∈ Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1),
              if j ≤ Nat.log 2 b then (B : ℝ) / (b : ℝ) * (2 : ℝ) ^ j else 2 * (B : ℝ)) =
              ∑ _j ∈ Finset.Ico (Nat.log 2 b + 1) (Nat.log 2 A + 1), (2 * (B : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j hj
            have : ¬ j ≤ Nat.log 2 b := by have := (Finset.mem_Ico.mp hj).1; omega
            rw [ite_eq_right this]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          have hsub : Nat.log 2 A + 1 - (Nat.log 2 b + 1) = Nat.log 2 A - Nat.log 2 b := by omega
          rw [hsub]
        rw [h1, h2]
    _ ≤ ((B : ℝ) / (b : ℝ)) * (2 * (b : ℝ)) +
        ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ) * (2 * (B : ℝ)) := by gcongr
    _ = 2 * (B : ℝ) * (1 + ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ)) := by
        field_simp [hbR.ne']

lemma dyad_main_sum_le {x y A B : ℕ} (hx12 : 12 ≤ x) (hy2 : 2 ≤ y)
    (hx_lt_succ : x < (y + 1) ^ 320) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hAB : (A : ℝ) * (B : ℝ) ≤ 4 * (x : ℝ)) :
    (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
      (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) /
        quadDenom (wheelCoprime y b) (y ^ 16)) ≤
      (64 * badConst * 2 * eulerConstant ^ 2 * 480 ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
  have hxR_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hD_pos : 0 < quadDenom (wheel y) (y ^ 16) := by
    have hlow := quadDenom_wheel_lower y hy2
    have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    have hlog1 : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
    have hpos_lhs : 0 < ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2 := by positivity
    have heul_pos : 0 < 2 * eulerConstant ^ 2 := by have := eulerConstant_pos; positivity
    exact pos_of_mul_pos_right (hpos_lhs.trans_le hlow) heul_pos.le
  have hlogx_le_y : Real.log (x : ℝ) ≤ 320 * Real.log ((y : ℝ) + 1) := by
    have hlt : (x : ℝ) ≤ ((y : ℝ) + 1) ^ (320 : ℕ) := by exact_mod_cast hx_lt_succ.le
    have h := Real.log_le_log hxR_pos hlt
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hD_lower : (Real.log (x : ℝ)) ^ 2 / (2 * eulerConstant ^ 2 * 480 ^ 2) ≤
      quadDenom (wheel y) (y ^ 16) := by
    have hlow := quadDenom_wheel_lower y hy2
    have h1 : Real.log (x : ℝ) / 480 ≤ (2 / 3 : ℝ) * Real.log ((y : ℝ) + 1) := by linarith
    have h2 : (Real.log (x : ℝ) / 480) ^ 2 ≤ ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have heul_pos : 0 < 2 * eulerConstant ^ 2 * 480 ^ 2 := by
      have := eulerConstant_pos; positivity
    rw [div_le_iff₀ heul_pos]
    calc (Real.log (x : ℝ)) ^ 2
        = (Real.log (x : ℝ) / 480) ^ 2 * 480 ^ 2 := by ring
      _ ≤ ((2 / 3 : ℝ) * Real.log ((y : ℝ) + 1)) ^ 2 * 480 ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by norm_num)
      _ ≤ (2 * eulerConstant ^ 2 * quadDenom (wheel y) (y ^ 16)) * 480 ^ 2 :=
          mul_le_mul_of_nonneg_right hlow (by norm_num)
      _ = quadDenom (wheel y) (y ^ 16) * (2 * eulerConstant ^ 2 * 480 ^ 2) := by ring
  calc (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) /
            quadDenom (wheelCoprime y b) (y ^ 16))
      = ∑ b ∈ Finset.Icc 1 A,
          (∑ j ∈ Finset.range (Nat.log 2 A + 1),
            (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2)) /
            quadDenom (wheelCoprime y b) (y ^ 16) := by
        apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_div]
    _ ≤ ∑ b ∈ Finset.Icc 1 A,
          (2 * (B : ℝ) * (1 + ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ))) *
            (badFactor b / quadDenom (wheel y) (y ^ 16)) := by
        apply Finset.sum_le_sum
        intro b hb
        have hb1 : 0 < b := (Finset.mem_Icc.mp hb).1
        have hDb_pos : 0 < quadDenom (wheelCoprime y b) (y ^ 16) := by
          have h := quadDenom_wheel_le_mul_badFactor y b (y ^ 16) hb1
          have hbf := badFactor_pos b
          exact pos_of_mul_pos_left (hD_pos.trans_le h) hbf.le
        have hinv : 1 / quadDenom (wheelCoprime y b) (y ^ 16) ≤
            badFactor b / quadDenom (wheel y) (y ^ 16) := by
          rw [div_le_div_iff₀ hDb_pos hD_pos, one_mul, mul_comm (badFactor b)]
          exact quadDenom_wheel_le_mul_badFactor y b (y ^ 16) hb1
        have hsum_j := sum_dyad_main_for_b A B b hA1 hB1 hb
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul hsum_j hinv (by positivity) (by positivity)
    _ = (2 * (B : ℝ) / quadDenom (wheel y) (y ^ 16)) *
          ∑ b ∈ Finset.Icc 1 A, (1 + ((Nat.log 2 A - Nat.log 2 b : ℕ) : ℝ)) * badFactor b := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ (2 * (B : ℝ) / quadDenom (wheel y) (y ^ 16)) * (8 * badConst * (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_weighted_badFactor_le A hA1) (by positivity)
    _ = 16 * badConst * ((A : ℝ) * (B : ℝ)) / quadDenom (wheel y) (y ^ 16) := by ring
    _ ≤ 16 * badConst * (4 * (x : ℝ)) / quadDenom (wheel y) (y ^ 16) := by
        have := badConst_pos; gcongr
    _ = 64 * badConst * (x : ℝ) / quadDenom (wheel y) (y ^ 16) := by ring
    _ ≤ 64 * badConst * (x : ℝ) / ((Real.log (x : ℝ)) ^ 2 / (2 * eulerConstant ^ 2 * 480 ^ 2)) := by
        apply div_le_div_of_nonneg_left (by have := badConst_pos; positivity)
          (by have := eulerConstant_pos; positivity) hD_lower
    _ = (64 * badConst * 2 * eulerConstant ^ 2 * 480 ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
        have h1 : 2 * eulerConstant ^ 2 * 480 ^ 2 ≠ 0 := by
          have := eulerConstant_pos; positivity
        field_simp [h1, hlogx_pos.ne']

lemma dyad_err_sum_le {C_err : ℝ} (hCerr : 0 < C_err) {x z A B : ℕ}
    (hx12 : 12 ≤ x) (hA1 : 1 ≤ A) (hA_le_x : A ≤ x)
    (hA_rpow : (A : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ))
    (hB_rpow : (B : ℝ) ≤ 3 * (x : ℝ) ^ (1 / 2 : ℝ))
    (hz_rpow : (z : ℝ) ≤ (x : ℝ) ^ (1 / 20 : ℝ))
    (hev : (2 * C_err * 30 * 4) * (1 + Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) ^ (9 / 100 : ℝ)) :
    (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
      C_err * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ)) *
        ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
            ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
          ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) ≤
      (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
  have hxR_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxR_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogA_le : ((Nat.log 2 A + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (x : ℝ)) := by
    have hnat := Real.natLog_le_logb A 2
    simp only [Nat.cast_ofNat, Real.logb] at hnat
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogA_le_x : Real.log (A : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hA1) (by exact_mod_cast hA_le_x)
    have h1 : (Nat.log 2 A : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      calc (Nat.log 2 A : ℝ) ≤ Real.log (A : ℝ) / Real.log 2 := hnat
        _ ≤ Real.log (x : ℝ) / Real.log 2 := div_le_div_of_nonneg_right hlogA_le_x hlog2_pos.le
        _ ≤ 2 * Real.log (x : ℝ) := by
            rw [div_le_iff₀ hlog2_pos]; nlinarith
    push_cast; linarith
  have hz2_le : (z : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
    calc (z : ℝ) ^ 2 ≤ ((x : ℝ) ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_rpow 2
      _ = (x : ℝ) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul hxR_pos.le]
          norm_num
  have hz_pref : (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ)) ≤ (x : ℝ) ^ (103 / 1000 : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 100 : ℝ) = 3 / 100 := by norm_num
    rw [h3]
    have h1 : ((z : ℝ) ^ 2) ^ (3 / 100 : ℝ) ≤ ((x : ℝ) ^ (1 / 10 : ℝ)) ^ (3 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hz2_le (by norm_num)
    calc (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 / 100 : ℝ)
        ≤ (x : ℝ) ^ (1 / 10 : ℝ) * ((x : ℝ) ^ (1 / 10 : ℝ)) ^ (3 / 100 : ℝ) :=
          mul_le_mul hz2_le h1 (by positivity) (by positivity)
      _ = (x : ℝ) ^ (1 / 10 : ℝ) * (x : ℝ) ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_mul hxR_pos.le]; norm_num
      _ = (x : ℝ) ^ (103 / 1000 : ℝ) := by
          rw [← Real.rpow_add hxR_pos]; norm_num
  have hbz_le : ∀ b ∈ Finset.Icc 1 A, (b : ℝ) * (z : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ (6 / 10 : ℝ) := by
    intro b hb
    have hbA : (b : ℝ) ≤ (A : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).2
    calc (b : ℝ) * (z : ℝ) ^ 2 ≤ (A : ℝ) * (x : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul hbA hz2_le (by positivity) (by positivity)
      _ ≤ (2 * (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right hA_rpow (by positivity)
      _ = 2 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = 2 * (x : ℝ) ^ (6 / 10 : ℝ) := by rw [← Real.rpow_add hxR_pos]; norm_num
  have hbz_eps : ∀ b ∈ Finset.Icc 1 A,
      ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) ≤ 2 * (x : ℝ) ^ (6 / 1000 : ℝ) := by
    intro b hb
    have h1 := Real.rpow_le_rpow (by positivity) (hbz_le b hb) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ)
        ≤ (2 * (x : ℝ) ^ (6 / 10 : ℝ)) ^ (1 / 100 : ℝ) := h1
      _ = (2 : ℝ) ^ (1 / 100 : ℝ) * ((x : ℝ) ^ (6 / 10 : ℝ)) ^ (1 / 100 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (x : ℝ) ^ (6 / 1000 : ℝ) := by
          rw [← Real.rpow_mul hxR_pos.le, show (6 / 10 : ℝ) * (1 / 100 : ℝ) = 6 / 1000 by norm_num]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hbz_half : ∀ b ∈ Finset.Icc 1 A,
      ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) ≤ 2 * (x : ℝ) ^ (306 / 1000 : ℝ) := by
    intro b hb
    have h1 := Real.rpow_le_rpow (by positivity) (hbz_le b hb)
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 100 : ℝ))
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ))
        ≤ (2 * (x : ℝ) ^ (6 / 10 : ℝ)) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) := h1
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) *
            ((x : ℝ) ^ (6 / 10 : ℝ)) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (x : ℝ) ^ (306 / 1000 : ℝ) := by
          rw [← Real.rpow_mul hxR_pos.le,
            show (6 / 10 : ℝ) * ((1 / 2 : ℝ) + (1 / 100 : ℝ)) = 306 / 1000 by norm_num]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hinner_sum : ∀ b ∈ Finset.Icc 1 A,
      (∑ j ∈ Finset.range (Nat.log 2 A + 1),
        ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
            ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
          ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) ≤
      2 * (1 + Real.log (x : ℝ)) *
        ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
          2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := by
    intro b hb
    have hterm_j : ∀ j ∈ Finset.range (Nat.log 2 A + 1),
        ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
            ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
          ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ))) ≤
        (5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
          2 * (x : ℝ) ^ (306 / 1000 : ℝ) := by
      intro j _
      have hL1A : (dyadL1 A j : ℝ) ≤ (A : ℝ) := by
        have hnat : dyadL1 A j ≤ A := by
          unfold dyadL1
          have h1 : min (2 ^ (j + 1)) (A + 1) ≤ A + 1 := min_le_right _ _
          have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          omega
        exact_mod_cast hnat
      have hL2B : (dyadL2 B b j : ℝ) ≤ (B : ℝ) := by exact_mod_cast min_le_left B _
      have hsum_L : (dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ) ≤ 5 * (x : ℝ) ^ (1 / 2 : ℝ) := by
        linarith
      have h1 : (((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) ≤
          5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4 := by
        gcongr
      have h2 := hbz_eps b hb
      have h3 := hbz_half b hb
      have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    calc (∑ j ∈ Finset.range (Nat.log 2 A + 1), _)
        ≤ ∑ _j ∈ Finset.range (Nat.log 2 A + 1),
            ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
              2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := Finset.sum_le_sum hterm_j
      _ = ((Nat.log 2 A + 1 : ℕ) : ℝ) *
            ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
              2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlogA_le (by positivity)
  have hsum_b : (∑ b ∈ Finset.Icc 1 A,
      ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
        2 * (x : ℝ) ^ (306 / 1000 : ℝ))) ≤
      30 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ)) := by
    have hlogAx : Real.log (A : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hA1) (by exact_mod_cast hA_le_x)
    have hharm : (∑ b ∈ Finset.Icc 1 A, (1 : ℝ) / (b : ℝ)) ≤ 1 + Real.log (x : ℝ) :=
      (harmonic_sum_le A hA1).trans (by linarith)
    have hcardA : ((Finset.Icc 1 A).card : ℝ) = (A : ℝ) := by
      rw [Nat.card_Icc]
      have hsub : A + 1 - 1 = A := by omega
      rw [hsub]
    have hsplit_sum : (∑ b ∈ Finset.Icc 1 A,
        ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
          2 * (x : ℝ) ^ (306 / 1000 : ℝ))) =
        (10 * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (6 / 1000 : ℝ)) *
          (∑ b ∈ Finset.Icc 1 A, (1 : ℝ) / (b : ℝ)) +
        (A : ℝ) * (8 * (x : ℝ) ^ (6 / 1000 : ℝ) + 2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := by
      have h1 : ∀ b ∈ Finset.Icc 1 A,
          ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
            2 * (x : ℝ) ^ (306 / 1000 : ℝ)) =
          (10 * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (6 / 1000 : ℝ)) * (1 / (b : ℝ)) +
            (8 * (x : ℝ) ^ (6 / 1000 : ℝ) + 2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := by
        intro b _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, hcardA]
    rw [hsplit_sum]
    have hx_p1 : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (6 / 1000 : ℝ) ≤ (x : ℝ) ^ (806 / 1000 : ℝ) := by
      rw [← Real.rpow_add hxR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hxR_ge1 (by norm_num)
    have hx_p2 : (x : ℝ) ^ (6 / 1000 : ℝ) ≤ (x : ℝ) ^ (306 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hxR_ge1 (by norm_num)
    have hx_p3 : (A : ℝ) * (x : ℝ) ^ (306 / 1000 : ℝ) ≤ 2 * (x : ℝ) ^ (806 / 1000 : ℝ) := by
      calc (A : ℝ) * (x : ℝ) ^ (306 / 1000 : ℝ)
          ≤ (2 * (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) ^ (306 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right hA_rpow (by positivity)
        _ = 2 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (306 / 1000 : ℝ)) := by ring
        _ = 2 * (x : ℝ) ^ (806 / 1000 : ℝ) := by rw [← Real.rpow_add hxR_pos]; norm_num
    have h1log : (1 : ℝ) ≤ 1 + Real.log (x : ℝ) := by linarith
    have hT1 : (10 * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (6 / 1000 : ℝ)) *
        (∑ b ∈ Finset.Icc 1 A, (1 : ℝ) / (b : ℝ)) ≤
        10 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ)) := by
      have h1 : 10 * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (6 / 1000 : ℝ) ≤
          10 * (x : ℝ) ^ (806 / 1000 : ℝ) := by linarith
      exact mul_le_mul h1 hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hT2 : (A : ℝ) * (8 * (x : ℝ) ^ (6 / 1000 : ℝ) + 2 * (x : ℝ) ^ (306 / 1000 : ℝ)) ≤
        20 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ)) := by
      have h1 : 8 * (x : ℝ) ^ (6 / 1000 : ℝ) + 2 * (x : ℝ) ^ (306 / 1000 : ℝ) ≤
          10 * (x : ℝ) ^ (306 / 1000 : ℝ) := by linarith
      calc (A : ℝ) * (8 * (x : ℝ) ^ (6 / 1000 : ℝ) + 2 * (x : ℝ) ^ (306 / 1000 : ℝ))
          ≤ (A : ℝ) * (10 * (x : ℝ) ^ (306 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg A)
        _ = 10 * ((A : ℝ) * (x : ℝ) ^ (306 / 1000 : ℝ)) := by ring
        _ ≤ 10 * (2 * (x : ℝ) ^ (806 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left hx_p3 (by norm_num)
        _ = 20 * (x : ℝ) ^ (806 / 1000 : ℝ) * 1 := by ring
        _ ≤ 20 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left h1log (by positivity)
    linarith
  have hfac_out : (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
        C_err * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ)) *
          ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
              ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
            ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) =
      C_err * ((z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ))) *
        ∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
              ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
            ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hfac_out]
  have htot_err : C_err * ((z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ))) *
      (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
        ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
            ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
          ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) ≤
      (60 * C_err) * (x : ℝ) ^ (91 / 100 : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 := by
    have h1 : (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
              ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
            ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) ≤
        2 * (1 + Real.log (x : ℝ)) * (30 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ))) := by
      calc _ ≤ ∑ b ∈ Finset.Icc 1 A,
              2 * (1 + Real.log (x : ℝ)) *
                ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
                  2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := Finset.sum_le_sum hinner_sum
        _ = 2 * (1 + Real.log (x : ℝ)) *
              ∑ b ∈ Finset.Icc 1 A,
                ((5 * (x : ℝ) ^ (1 / 2 : ℝ) / (b : ℝ) + 4) * (2 * (x : ℝ) ^ (6 / 1000 : ℝ)) +
                  2 * (x : ℝ) ^ (306 / 1000 : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_b (by positivity)
    have hx_exp : (x : ℝ) ^ (103 / 1000 : ℝ) * (x : ℝ) ^ (806 / 1000 : ℝ) ≤
        (x : ℝ) ^ (91 / 100 : ℝ) := by
      rw [← Real.rpow_add hxR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hxR_ge1 (by norm_num)
    calc C_err * ((z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ))) * _
        ≤ (C_err * (x : ℝ) ^ (103 / 1000 : ℝ)) *
            (2 * (1 + Real.log (x : ℝ)) * (30 * (x : ℝ) ^ (806 / 1000 : ℝ) * (1 + Real.log (x : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_pref hCerr.le) h1
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (60 * C_err) * ((x : ℝ) ^ (103 / 1000 : ℝ) * (x : ℝ) ^ (806 / 1000 : ℝ)) *
            (1 + Real.log (x : ℝ)) ^ 2 := by ring
      _ ≤ (60 * C_err) * (x : ℝ) ^ (91 / 100 : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 := by gcongr
  have hfin_err : (60 * C_err) * (x : ℝ) ^ (91 / 100 : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 ≤
      (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hlog_le : (Real.log (x : ℝ)) ^ 2 ≤ (1 + Real.log (x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogx_pos.le (by linarith) 2
    have hxp_eq : (x : ℝ) ^ (91 / 100 : ℝ) * (x : ℝ) ^ (9 / 100 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxR_pos]; norm_num
    calc (60 * C_err) * (x : ℝ) ^ (91 / 100 : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 2
        ≤ (60 * C_err) * (x : ℝ) ^ (91 / 100 : ℝ) * (1 + Real.log (x : ℝ)) ^ 2 *
            (1 + Real.log (x : ℝ)) ^ 2 := by gcongr
      _ = (1 / 4 : ℝ) * ((x : ℝ) ^ (91 / 100 : ℝ) * ((2 * C_err * 30 * 4) * (1 + Real.log (x : ℝ)) ^ 4)) := by ring
      _ ≤ (1 / 4 : ℝ) * ((x : ℝ) ^ (91 / 100 : ℝ) * (x : ℝ) ^ (9 / 100 : ℝ)) := by gcongr
      _ = (1 / 4 : ℝ) * (x : ℝ) := by rw [hxp_eq]
      _ ≤ (1 / 2 : ℝ) * (x : ℝ) := by linarith
  exact htot_err.trans hfin_err

/-- Final `O(x / (log x) ^ 2)` upper bound on balanced semiprimes `4 k ^ 2 + 1 = p * q`. -/
theorem balanced_card_le_inv_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ∀ T : Finset ℕ, T ⊆ Finset.Ioc (x / 2) x →
        (∀ k ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 4 * k ^ 2 + 1 = p * q ∧
          x < 6 * p ∧ q ≤ 6 * x) →
        (T.card : ℝ) ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
  obtain ⟨C_err, hCerr, hRect⟩ := rect_sifted_upper (show (0 : ℝ) < 1 / 100 by norm_num)
  set C_M : ℝ := 128 * badConst * 2 * eulerConstant ^ 2 * 480 ^ 2
  set C_E : ℝ := 2 * C_err * 30 * 4
  have hCM_pos : 0 < C_M := by have := badConst_pos; have := eulerConstant_pos; positivity
  have hCE_pos : 0 < C_E := by positivity
  have hev_log : ∀ᶠ x : ℕ in atTop,
      C_E * (1 + Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) ^ (9 / 100 : ℝ) := by
    have hlim : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (4 : ℝ) / (x : ℝ) ^ (9 / 100 : ℝ))
        atTop (𝓝 0) :=
      ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 9 / 100)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlog1 : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ Real.log (x : ℝ) :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
    have hlt := (tendsto_order.mp hlim).2 (1 / (16 * C_E)) (by positivity)
    filter_upwards [hlt, hlog1, eventually_ge_atTop 2] with x hx h1 hx2
    have hxp : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hrp : (0 : ℝ) < (x : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_pos_of_pos hxp _
    have hle : (Real.log (x : ℝ)) ^ (4 : ℝ) ≤ (1 / (16 * C_E)) * (x : ℝ) ^ (9 / 100 : ℝ) :=
      (div_le_iff₀ hrp).mp hx.le
    have h4 : (Real.log (x : ℝ)) ^ (4 : ℝ) = (Real.log (x : ℝ)) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4] at hle
    have h1l : (1 + Real.log (x : ℝ)) ^ 4 ≤ 16 * (Real.log (x : ℝ)) ^ 4 := by
      have : 1 + Real.log (x : ℝ) ≤ 2 * Real.log (x : ℝ) := by linarith
      calc (1 + Real.log (x : ℝ)) ^ 4 ≤ (2 * Real.log (x : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by linarith) this 4
        _ = 16 * (Real.log (x : ℝ)) ^ 4 := by ring
    calc C_E * (1 + Real.log (x : ℝ)) ^ 4
        ≤ C_E * (16 * (Real.log (x : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left h1l hCE_pos.le
      _ ≤ C_E * (16 * ((1 / (16 * C_E)) * (x : ℝ) ^ (9 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) hCE_pos.le
      _ = (x : ℝ) ^ (9 / 100 : ℝ) := by field_simp [hCE_pos.ne']
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev_log
  refine ⟨C_M + 1, by positivity, max X₀ (2 ^ 320), ?_⟩
  intro x hx T hTK hT
  have hx0 : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx2320 : 2 ^ 320 ≤ x := (le_max_right _ _).trans hx
  have hx12 : 12 ≤ x :=
    ((show 12 ≤ 2 ^ 4 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))).trans hx2320
  have hy2 : 2 ≤ Nat.nthRoot 320 x :=
    (Nat.le_nthRoot_iff (by decide : 320 ≠ 0)).mpr hx2320
  clear hx hx2320
  set y := Nat.nthRoot 320 x
  set z := y ^ 16
  have hxR_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hy320_le : y ^ 320 ≤ x := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have hx_lt_succ : x < (y + 1) ^ 320 := Nat.lt_pow_nthRoot_add_one (by decide : 320 ≠ 0) x
  have h6y_le : 6 * y ≤ x := by
    have h1 : 6 ≤ y ^ 3 := by
      have := Nat.pow_le_pow_left hy2 3
      norm_num at this; omega
    have h2 : y ^ 4 ≤ y ^ 320 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : 6 * y ≤ y ^ 4 := by
      calc 6 * y ≤ y ^ 3 * y := Nat.mul_le_mul_right y h1
        _ = y ^ 4 := by ring
    exact (h3.trans h2).trans hy320_le
  have hz1 : 1 ≤ z := Nat.one_le_pow 16 y (by omega)
  set A := Nat.sqrt (2 * x)
  set B := Nat.sqrt (6 * x)
  have hA1 : 1 ≤ A := Nat.le_sqrt'.mpr (by omega)
  have hB1 : 1 ≤ B := Nat.le_sqrt'.mpr (by omega)
  have hA_sq : A * A ≤ 2 * x := Nat.sqrt_le (2 * x)
  have hB_sq : B * B ≤ 6 * x := Nat.sqrt_le (6 * x)
  have hA_le_x : A ≤ x := by
    by_contra hgt
    have hge : x + 1 ≤ A := by omega
    have hsq : (x + 1) * (x + 1) ≤ A * A := Nat.mul_le_mul hge hge
    nlinarith only [hA_sq, hsq, hx12]
  have hAB : (A : ℝ) * (B : ℝ) ≤ 4 * (x : ℝ) := by
    have hsq : (A * B) * (A * B) ≤ (4 * x) * (4 * x) := by
      calc (A * B) * (A * B) = (A * A) * (B * B) := by ring
        _ ≤ (2 * x) * (6 * x) := Nat.mul_le_mul hA_sq hB_sq
        _ ≤ (4 * x) * (4 * x) := by nlinarith only [hx12]
    have hnat : A * B ≤ 4 * x := by
      by_contra hgt
      have hge : 4 * x + 1 ≤ A * B := by omega
      have h2 := Nat.mul_le_mul hge hge
      nlinarith only [hsq, h2]
    exact_mod_cast hnat
  have hA_rpow : (A : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
    have hA2 : (A : ℝ) ^ 2 ≤ 2 * (x : ℝ) := by rw [sq]; exact_mod_cast hA_sq
    have hr2 : (2 * (x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (x : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxR_pos.le]
      norm_num
    nlinarith only [hA2, hr2, hxR_pos,
      show (0 : ℝ) ≤ A by positivity, show (0 : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hB_rpow : (B : ℝ) ≤ 3 * (x : ℝ) ^ (1 / 2 : ℝ) := by
    have hB2 : (B : ℝ) ^ 2 ≤ 6 * (x : ℝ) := by rw [sq]; exact_mod_cast hB_sq
    have hr2 : (3 * (x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 9 * (x : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxR_pos.le]
      norm_num
    nlinarith only [hB2, hr2, hxR_pos,
      show (0 : ℝ) ≤ B by positivity, show (0 : ℝ) ≤ 3 * (x : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hz_rpow : (z : ℝ) ≤ (x : ℝ) ^ (1 / 20 : ℝ) := by
    have hz20 : (z : ℝ) ^ (20 : ℕ) ≤ (x : ℝ) := by
      have : z ^ 20 = y ^ 320 := by dsimp only [z]; rw [← pow_mul]
      rw [← Nat.cast_pow, this]
      exact_mod_cast hy320_le
    have h1 := Real.rpow_le_rpow (by positivity) hz20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rwa [← Real.rpow_natCast (z : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg z),
      show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hcov := card_T_le_dyadic_sum hx12 h6y_le T hTK hT
  dsimp only at hcov
  have hmain := dyad_main_sum_le hx12 hy2 hx_lt_succ hA1 hB1 hAB
  have herr := dyad_err_sum_le hCerr hx12 hA1 hA_le_x hA_rpow hB_rpow hz_rpow (hX₀ x hx0)
  have hper_s : ∀ s ∈ ({(1 : ℤ), -1} : Finset ℤ),
      (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
        ((((quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
          (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℕ) : ℝ)) ≤
      (C_M / 2 + 1 / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    intro s hs_mem
    have hs : s = 1 ∨ s = -1 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs_mem
    have hsplit_s : (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          ((((quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
            (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℕ) : ℝ)) ≤
        (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          (dyadL1 A j : ℝ) * (dyadL2 B b j : ℝ) * ((b.totient : ℝ) / (b : ℝ) ^ 2) /
            quadDenom (wheelCoprime y b) z) +
        (∑ b ∈ Finset.Icc 1 A, ∑ j ∈ Finset.range (Nat.log 2 A + 1),
          C_err * (z : ℝ) ^ 2 * ((z : ℝ) ^ 2) ^ (3 * (1 / 100 : ℝ)) *
            ((((dyadL1 A j : ℝ) + (dyadL2 B b j : ℝ)) / (b : ℝ) + 4) *
                ((b : ℝ) * (z : ℝ) ^ 2) ^ (1 / 100 : ℝ) +
              ((b : ℝ) * (z : ℝ) ^ 2) ^ ((1 / 2 : ℝ) + (1 / 100 : ℝ)))) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b hb
      apply Finset.sum_le_sum; intro j _
      exact hRect (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s y z (Finset.mem_Icc.mp hb).1 hs hz1
    have hCM_half : (64 * badConst * 2 * eulerConstant ^ 2 * 480 ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 +
        (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 =
        (C_M / 2 + 1 / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      dsimp only [C_M]; ring
    linarith
  have hsigns_card : (({(1 : ℤ), -1} : Finset ℤ).card : ℝ) = 2 := by
    rw [Finset.card_pair (by decide : (1 : ℤ) ≠ -1)]; norm_num
  calc (T.card : ℝ)
      ≤ ∑ s ∈ ({(1 : ℤ), -1} : Finset ℤ), ∑ b ∈ Finset.Icc 1 A,
          ∑ j ∈ Finset.range (Nat.log 2 A + 1),
            ((((quadFiber (2 ^ j) (dyadL1 A j) 1 (dyadL2 B b j) b s).filter
              (fun p => (wheelCoprime y b).Coprime (quadVal b s p))).card : ℕ) : ℝ) := hcov
    _ ≤ ∑ _s ∈ ({(1 : ℤ), -1} : Finset ℤ),
          (C_M / 2 + 1 / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := Finset.sum_le_sum hper_s
    _ = 2 * ((C_M / 2 + 1 / 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hsigns_card]
    _ = (C_M + 1) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by ring

end SelbergSection

end
end Conjectures.Cuts.Task72eb96a673899806799c5c5f_aux

theorem Conjectures.Cuts.Task72eb96a673899806799c5c5f :
    ∀ ε : ℝ, 0<ε → ∃ X : ℕ, ∀ x ≥ X,
      let F (k : ℕ) := 4*k^2+1
      let K := Finset.Ioc (x/2) x
      let R := (K.filter fun k => Nat.nthRoot 5 (x^2) < (F k).minFac).card
      let H := x / (Nat.log 2 (2+x))^2
      ∀ T : Finset ℕ, T ⊆ K → (∀ k ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ F k=p*q ∧
          x<6*p ∧ q≤6*x ∧ p+q≤4*k+2*x ∧ H^2<10*x*(p+q-4*k)) → (T.card : ℝ) ≤ ε*R := by
  intro ε hε
  obtain ⟨c, hc, X₀, hR⟩ := Conjectures.Cuts.Task265b2a5865d8b2cdaff35858
  obtain ⟨C, hC, X₁, hTbound⟩ :=
    Conjectures.Cuts.Task72eb96a673899806799c5c5f_aux.balanced_card_le_inv_log_sq
  have hev : ∀ᶠ x : ℕ in Filter.atTop, C / (ε * c) ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (C / (ε * c))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max X₀ X₁) (max X₂ 2), ?_⟩
  intro x hx F K R H T hTK hT
  have hx0 : X₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx1 : X₁ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx2 : X₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_ge2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hlog_pos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hT_up : (T.card : ℝ) ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    refine hTbound x hx1 T hTK fun k hk => ?_
    obtain ⟨p, q, hp, hq, hpq, hprod, hpx, hqx, _, _⟩ := hT k hk
    exact ⟨p, q, hp, hq, hpq, hprod, hpx, hqx⟩
  have hR_lo : c * (x : ℝ) / Real.log (x : ℝ) ≤ (R : ℝ) := hR x hx0
  have hlog_big : C / (ε * c) ≤ Real.log (x : ℝ) := hX₂ x hx2
  have hC_le : C ≤ ε * c * Real.log (x : ℝ) := by
    linarith [(div_le_iff₀ (mul_pos hε hc)).mp hlog_big]
  have hmid : C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ε * (c * (x : ℝ) / Real.log (x : ℝ)) := by
    have hxp : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have hmul : C * (x : ℝ) ≤ (ε * c * Real.log (x : ℝ)) * (x : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le hxp
    calc C * (x : ℝ) / (Real.log (x : ℝ)) ^ 2
        ≤ (ε * c * Real.log (x : ℝ)) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = ε * (c * (x : ℝ) / Real.log (x : ℝ)) := by
          field_simp [hlog_pos.ne']
  exact (hT_up.trans hmid).trans (mul_le_mul_of_nonneg_left hR_lo hε.le)
