import Mathlib

open scoped BigOperators

/-!
# Square-modulus shifted mass with a proper prime power

The total mass of the shifted pair sum at the square modulus `q = p ^ 2`, over shifts that are
positive multiples of `q`, is bounded by `X ^ (1 + ε) / 2` for large `X`.  The pairs whose two
entries are both prime are deleted by the weight, so every remaining nonzero term has at least
one entry which is a proper prime power.  Such entries are few: there are at most
`log 2 X * (√X + 1)` of them below `X`, and for each of them at most `X / q ≤ 4 √X` shifts
occur, while each term is at most `(log X) ^ 2`.  All logarithms are absorbed by `X ^ ε`.
-/

namespace Conjectures.Cuts.Task49b3e892f39f28b7db4f96d1_aux

/-- Indicator of a proper prime power: a prime power which is not itself prime. -/
def ppp (n : ℕ) : ℝ := if IsPrimePow n ∧ ¬ Nat.Prime n then 1 else 0

lemma ppp_nonneg (n : ℕ) : 0 ≤ ppp n := by
  unfold ppp; split_ifs <;> norm_num

lemma ppp_eq_one {n : ℕ} (h : IsPrimePow n ∧ ¬ Nat.Prime n) : ppp n = 1 := by
  unfold ppp; rw [if_pos h]

lemma ppp_eq_zero_of_prime {n : ℕ} (h : Nat.Prime n) : ppp n = 0 := by
  unfold ppp; rw [if_neg (fun h' => h'.2 h)]

/-- The exponent of a prime power, as a function of the number. -/
noncomputable def pexp (n : ℕ) : ℕ :=
  if h : IsPrimePow n then Classical.choose ((isPrimePow_nat_iff_bounded_log_minFac n).mp h) else 0

lemma pexp_spec {n : ℕ} (h : IsPrimePow n) :
    pexp n ≤ Nat.log 2 n ∧ 0 < pexp n ∧ n = n.minFac ^ pexp n := by
  unfold pexp
  rw [dif_pos h]
  exact Classical.choose_spec ((isPrimePow_nat_iff_bounded_log_minFac n).mp h)

/-- Counting proper prime powers below `N` by their exponent and their base. -/
lemma card_ppp_le (N : ℕ) :
    ((Finset.range N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card ≤
      Nat.log 2 N * (Nat.sqrt N + 1) := by
  have hcard : ((Finset.range N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card ≤
      (Finset.Icc 2 (Nat.log 2 N) ×ˢ Finset.Icc 0 (Nat.sqrt N)).card :=
    Finset.card_le_card_of_injOn (fun n => (pexp n, n.minFac)) ?_ ?_
  · calc ((Finset.range N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card
        ≤ (Finset.Icc 2 (Nat.log 2 N) ×ˢ Finset.Icc 0 (Nat.sqrt N)).card := hcard
      _ = (Nat.log 2 N - 1) * (Nat.sqrt N + 1) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
          congr 1 <;> omega
      _ ≤ Nat.log 2 N * (Nat.sqrt N + 1) := Nat.mul_le_mul_right _ (by omega)
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hlt : n < N := Finset.mem_range.mp hn'.1
    have hpp : IsPrimePow n := hn'.2.1
    have hnp : ¬ Nat.Prime n := hn'.2.2
    have hspec := pexp_spec hpp
    have hk := hspec.1
    have hk0 := hspec.2.1
    have heq := hspec.2.2
    have hn1 : n ≠ 1 := hpp.ne_one
    have hkne : pexp n ≠ 1 := by
      intro h1
      have h2 : n.minFac ^ pexp n = n.minFac := by rw [h1, pow_one]
      have hmeq : n = n.minFac := heq.trans h2
      have hpr : Nat.Prime n := by rw [hmeq]; exact Nat.minFac_prime hn1
      exact hnp hpr
    have hk2 : 2 ≤ pexp n := by omega
    have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hk2, le_trans hk (Nat.log_mono_right hlt.le)⟩
    · have hsq0 : n.minFac ^ 2 ≤ n.minFac ^ pexp n :=
        Nat.pow_le_pow_right (by omega) hk2
      have hsq : n.minFac ^ 2 ≤ n := hsq0.trans (le_of_eq heq.symm)
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sqrt'.mpr (le_trans hsq hlt.le)⟩
  · intro a ha b hb hab
    have h1 : pexp a = pexp b := congr_arg Prod.fst hab
    have h2 : a.minFac = b.minFac := congr_arg Prod.snd hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have heqa := (pexp_spec ha'.2.1).2.2
    have heqb := (pexp_spec hb'.2.1).2.2
    rw [heqa, heqb, h1, h2]

lemma sum_ppp_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ppp n ≤ ((Nat.log 2 N : ℕ) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Finset.range N, ppp n =
      ∑ n ∈ Finset.range N, (if IsPrimePow n ∧ ¬ Nat.Prime n then (1 : ℝ) else 0) := rfl
  rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
  exact_mod_cast card_ppp_le N

lemma mangoldt_le_log_of_le {n N : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := by
      rw [ArithmeticFunction.vonMangoldt_apply]
      simp [not_isPrimePow_zero]
    rw [h0]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hn))

/-- A term of the shifted sum is either deleted (two primes) or bounded by `(log N) ^ 2` times
the indicator that one of its two entries is a proper prime power. -/
lemma term_le {N n m' : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (hm' : m' ≤ N) :
    (if Nat.Prime n ∧ Nat.Prime m' then (0 : ℝ)
      else ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m')
      ≤ (Real.log (N : ℝ)) ^ 2 * (ppp n + ppp m') := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hΛn : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := mangoldt_le_log_of_le hN hn
  have hΛm : ArithmeticFunction.vonMangoldt m' ≤ Real.log (N : ℝ) := mangoldt_le_log_of_le hN hm'
  have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hmm : 0 ≤ ArithmeticFunction.vonMangoldt m' := ArithmeticFunction.vonMangoldt_nonneg
  have hRHS : 0 ≤ (Real.log (N : ℝ)) ^ 2 * (ppp n + ppp m') := by
    have := ppp_nonneg n
    have := ppp_nonneg m'
    positivity
  split_ifs with h
  · rw [ppp_eq_zero_of_prime h.1, ppp_eq_zero_of_prime h.2]
    norm_num
  · by_cases hn1 : IsPrimePow n ∧ ¬ Nat.Prime n
    · have h1 : ppp n = 1 := ppp_eq_one hn1
      calc ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m'
          ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul hΛn hΛm hmm hL
        _ = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
        _ ≤ (Real.log (N : ℝ)) ^ 2 * (ppp n + ppp m') := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left (by linarith [ppp_nonneg m']) (by positivity)
    · by_cases hm1 : IsPrimePow m' ∧ ¬ Nat.Prime m'
      · have h1 : ppp m' = 1 := ppp_eq_one hm1
        calc ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m'
            ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul hΛn hΛm hmm hL
          _ = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (N : ℝ)) ^ 2 * (ppp n + ppp m') := by
              rw [h1]
              exact mul_le_mul_of_nonneg_left (by linarith [ppp_nonneg n]) (by positivity)
      · have hzero : ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m' = 0 := by
          rcases not_and_or.mp h with hnp | hmp
          · have : ¬ IsPrimePow n := fun hp => hn1 ⟨hp, hnp⟩
            rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this, zero_mul]
          · have : ¬ IsPrimePow m' := fun hp => hm1 ⟨hp, hmp⟩
            rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this, mul_zero]
        rw [hzero]
        exact hRHS

lemma log_two_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

lemma natlog_le (N : ℕ) (hN : 1 ≤ N) : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowr : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    calc ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ Nat.log 2 N) := by rw [Real.log_pow]
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hpowr
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhalf := log_two_half
  nlinarith

/-- The shifted pair sum at modulus `q` below `m ≤ N`, with `q ^ 2 ≤ N ≤ 4 q ^ 2`. -/
lemma shifted_sum_le (N q m : ℕ) (hN : 2 ≤ N) (hm : m ≤ N) (hq1 : 1 ≤ q)
    (hqlo : q ^ 2 ≤ N) (hqhi : N ≤ 4 * q ^ 2) :
    ∑ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q), ∑ n ∈ Finset.range (m - q * d),
      (if Nat.Prime n ∧ Nat.Prime (n + q * d) then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + q * d))
      ≤ 32 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hC : ∑ n ∈ Finset.range N, ppp n ≤
      2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.sqrt (N : ℝ) := by
    calc ∑ n ∈ Finset.range N, ppp n
        ≤ ((Nat.log 2 N : ℕ) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) := sum_ppp_le N
      _ ≤ ((Nat.log 2 N : ℕ) : ℝ) * (2 * Real.sqrt (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsqrt : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
            have h : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
              have := Nat.sqrt_le' N
              exact_mod_cast this
            exact (Real.le_sqrt (by positivity) (by positivity)).mpr h
          have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            have h : (1 : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN1
            exact (Real.le_sqrt (by norm_num) (by positivity)).mpr h
          push_cast
          linarith
      _ = 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.sqrt (N : ℝ) := by ring
  have hcard0 : (Finset.Icc (1 : ℕ) ((m - 1) / q)).card = (m - 1) / q := by
    rw [Nat.card_Icc]; exact Nat.add_sub_cancel_right _ 1
  have hdiv : ((m - 1) / q) * q ≤ N := by
    calc ((m - 1) / q) * q ≤ m - 1 := Nat.div_mul_le_self _ _
      _ ≤ N := by omega
  have hdivr : (((m - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqhi' : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hqhi
  have hcard : (((m - 1) / q : ℕ) : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
    have h4q : (((m - 1) / q : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by nlinarith
    have hq2 : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h : (q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hqlo
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr h
    linarith
  have hinner : ∀ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q),
      (∑ n ∈ Finset.range (m - q * d), ppp n) +
        (∑ n ∈ Finset.range (m - q * d), ppp (n + q * d)) ≤
        2 * ∑ n ∈ Finset.range N, ppp n := by
    intro d hd
    have hsub : Finset.range (m - q * d) ⊆ Finset.range N := by
      intro n hn
      rw [Finset.mem_range] at hn ⊢
      omega
    have hA : ∑ n ∈ Finset.range (m - q * d), ppp n ≤ ∑ n ∈ Finset.range N, ppp n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ppp_nonneg n)
    have hB : ∑ n ∈ Finset.range (m - q * d), ppp (n + q * d) ≤
        ∑ n ∈ Finset.range N, ppp n := by
      have hinj : Set.InjOn (fun n : ℕ => n + q * d) ↑(Finset.range (m - q * d)) := by
        intro a _ b _ h
        have h' : a + q * d = b + q * d := by simpa using h
        omega
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ppp_nonneg n)
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨a, ha, rfl⟩ := hn
      rw [Finset.mem_range] at ha ⊢
      omega
    linarith
  calc ∑ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q), ∑ n ∈ Finset.range (m - q * d),
        (if Nat.Prime n ∧ Nat.Prime (n + q * d) then (0 : ℝ)
          else ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + q * d))
      ≤ ∑ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q), ∑ n ∈ Finset.range (m - q * d),
          (Real.log (N : ℝ)) ^ 2 * (ppp n + ppp (n + q * d)) := by
        refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun n hn => ?_
        have hn' : n < m - q * d := Finset.mem_range.mp hn
        exact term_le hN1 (by omega) (by omega)
    _ = (Real.log (N : ℝ)) ^ 2 * ∑ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q),
          ((∑ n ∈ Finset.range (m - q * d), ppp n) +
            (∑ n ∈ Finset.range (m - q * d), ppp (n + q * d))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (Real.log (N : ℝ)) ^ 2 * ∑ d ∈ Finset.Icc (1 : ℕ) ((m - 1) / q),
          (2 * ∑ n ∈ Finset.range N, ppp n) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => hinner d hd)
          (by positivity)
    _ = (Real.log (N : ℝ)) ^ 2 * ((Finset.Icc 1 ((m - 1) / q)).card : ℝ) *
          (2 * ∑ n ∈ Finset.range N, ppp n) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Real.log (N : ℝ)) ^ 2 * (4 * Real.sqrt (N : ℝ)) *
          (2 * (2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.sqrt (N : ℝ))) := by
        have h1 : ((Finset.Icc (1 : ℕ) ((m - 1) / q)).card : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
          rw [hcard0]; exact hcard
        have h2 : 2 * ∑ n ∈ Finset.range N, ppp n ≤
            2 * (2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.sqrt (N : ℝ)) := by linarith [hC]
        have hC0 : 0 ≤ 2 * ∑ n ∈ Finset.range N, ppp n := by
          have h := Finset.sum_nonneg (s := Finset.range N) (fun n _ => ppp_nonneg n)
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 hC0 (by positivity)
    _ = 16 * (Real.log (N : ℝ)) ^ 2 * ((Nat.log 2 N : ℕ) : ℝ) *
          (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    _ = 16 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((Nat.log 2 N : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ 16 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 * Real.log (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (natlog_le N hN1) (by positivity)
    _ = 32 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring

/-- Cubes of logarithms are eventually absorbed by any positive power. -/
lemma cube_log_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 64 * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ ε := by
  have hδ : (0 : ℝ) < ε / 4 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop_atTop.mp htend (4096 / ε ^ 3)
  refine ⟨max N1 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN1'' : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1''
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hrpow : 4096 / ε ^ 3 ≤ (N : ℝ) ^ (ε / 4) := hN1 N hN1'
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ (ε / 4) / (ε / 4) := Real.log_le_rpow_div hN0 hδ
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1'')
  have hε4 : ε / 4 ≠ 0 := by linarith
  have hcube : (Real.log (N : ℝ)) ^ 3 ≤ ((N : ℝ) ^ (ε / 4) / (ε / 4)) ^ 3 := by
    gcongr
  have hmid : ((N : ℝ) ^ (ε / 4) / (ε / 4)) ^ 3 = ((N : ℝ) ^ (ε / 4)) ^ 3 / (ε / 4) ^ 3 := by
    field_simp
  have hcube2 : ((N : ℝ) ^ (ε / 4)) ^ 3 = (N : ℝ) ^ (3 * ε / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1; ring
  have hA : 64 * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ (3 * ε / 4) * (4096 / ε ^ 3) := by
    calc 64 * (Real.log (N : ℝ)) ^ 3 ≤ 64 * (((N : ℝ) ^ (ε / 4) / (ε / 4)) ^ 3) := by gcongr
      _ = 64 * ((N : ℝ) ^ (3 * ε / 4) / (ε / 4) ^ 3) := by rw [hmid, hcube2]
      _ = (N : ℝ) ^ (3 * ε / 4) * (4096 / ε ^ 3) := by field_simp; ring
  have hB : (N : ℝ) ^ (3 * ε / 4) * (4096 / ε ^ 3) ≤ (N : ℝ) ^ (3 * ε / 4) * (N : ℝ) ^ (ε / 4) :=
    mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hN0 _)
  have hC : (N : ℝ) ^ (3 * ε / 4) * (N : ℝ) ^ (ε / 4) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  linarith

end Conjectures.Cuts.Task49b3e892f39f28b7db4f96d1_aux

open Conjectures.Cuts.Task49b3e892f39f28b7db4f96d1_aux

theorem Conjectures.Cuts.Task49b3e892f39f28b7db4f96d1 :
    have x1 : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => ArithmeticFunction.vonMangoldt x2 * ArithmeticFunction.vonMangoldt x3; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => if Nat.Prime x3 ∧ Nat.Prime x4 then (0 : ℝ) else x2 x3 x4; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → (2 : ℕ) ≤ x7 → Nat.Prime x8 → (x8 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x7 → x7 ≤ (4 : ℕ) * (x8 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x14 ≤ x7, x1 x3 x14 (x8 ^ (2 : ℕ)) ≤ ↑x7 ^ ((1 : ℝ) + x4) / (2 : ℝ) := by
  intro x1 x2 x3 ε hε
  obtain ⟨N0, hN0⟩ := cube_log_le_rpow ε hε
  refine ⟨max N0 2, ?_⟩
  intro N p hN hN2 hp hlo hhi m hm
  have hq1 : 1 ≤ p ^ 2 := by
    have : 1 ≤ p := by have := hp.two_le; omega
    simpa using Nat.pow_le_pow_left this 2
  have hS : x1 x3 m (p ^ 2) =
      ∑ d ∈ Finset.Icc 1 ((m - 1) / p ^ 2), ∑ n ∈ Finset.range (m - p ^ 2 * d),
        (if Nat.Prime n ∧ Nat.Prime (n + p ^ 2 * d) then (0 : ℝ)
          else ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + p ^ 2 * d)) :=
    rfl
  rw [hS]
  calc ∑ d ∈ Finset.Icc 1 ((m - 1) / p ^ 2), ∑ n ∈ Finset.range (m - p ^ 2 * d),
        (if Nat.Prime n ∧ Nat.Prime (n + p ^ 2 * d) then (0 : ℝ)
          else ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + p ^ 2 * d))
      ≤ 32 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
        shifted_sum_le N (p ^ 2) m hN2 hm hq1 hlo hhi
    _ ≤ 32 * (N : ℝ) * ((N : ℝ) ^ ε / 64) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := hN0 N (le_trans (le_max_left _ _) hN)
        linarith
    _ = (N : ℝ) * (N : ℝ) ^ ε / 2 := by ring
    _ = (N : ℝ) ^ ((1 : ℝ) + ε) / 2 := by
        rw [Real.rpow_add (by positivity) 1 ε, Real.rpow_one]
