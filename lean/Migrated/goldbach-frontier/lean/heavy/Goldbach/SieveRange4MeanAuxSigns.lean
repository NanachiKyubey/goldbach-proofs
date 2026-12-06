import Goldbach.SieveRange4MeanAuxBasic

/-! Pointwise sign, size and support of the stage-4 physical weight.

Besides the stage-3 facts (cells, at most six prime factors) this file proves the new
eligibility bookkeeping: for a sublist `l` of the sorted distinct primes of a rough composite `n`,
the contribution `[∏ l ^ 1001 ≤ n ^ 572] · sr4Num` is bounded by `sr4MarkValue` of the label list
(`mark_le`), so that the three-status certificate `sr4_sign_certificate` applies. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange4Mean

open SieveRangeMean (phi_eq_one_iff)

lemma z_ge (X : ℕ) : x X ^ sr4Theta ≤ (sr2Z X sr4Theta : ℝ) := Nat.le_ceil _

lemma z_pos {X : ℕ} (hX : 0 < X) : 0 < sr2Z X sr4Theta :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _)

lemma real_lt_of_mem_I {X n : ℕ} (hn : n ∈ srI X) (hX : 0 < X) : (n : ℝ) < x X := by
  have h := (mem_Ioc.mp hn).2
  have : n < X := lt_of_le_of_lt h (Nat.div_lt_self hX (by norm_num))
  unfold x
  exact_mod_cast this

lemma real_gt_of_mem_I {X n : ℕ} (hn : n ∈ srI X) : x X / 4 < n := by
  have h := (mem_Ioc.mp hn).1
  have : X < 4 * n := by omega
  have hr : (X : ℝ) < 4 * n := by exact_mod_cast this
  unfold x
  linarith

lemma z_le_of_mem_I {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X) : sr2Z X sr4Theta ≤ n := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx₁ : 1 ≤ x X := by linarith
  have hx₀ : 0 ≤ x X := by linarith
  have hpow : x X ^ sr4Theta ≤ (n : ℝ) := calc
    _ ≤ Real.sqrt (x X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [sr4Theta])
    _ ≤ x X / 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]⟩
    _ ≤ _ := (real_gt_of_mem_I hn).le
  exact Nat.ceil_le.mpr hpow

lemma rough_prime_ge {z n p : ℕ} (hrough : srPhi z n = 1) (hp : p ∈ n.primeFactors) : z ≤ p :=
  (phi_eq_one_iff.mp hrough).2 p hp

lemma cell_mono (n : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hn : 1 < n) :
    sr4Cell n p ≤ sr4Cell n q := by
  unfold sr4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  apply div_le_div_of_nonneg_right _ hlogn.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)

lemma cell_ge {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) < x X) (hp : sr2Z X sr4Theta ≤ p) :
    143 ≤ sr4Cell n p := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 1 < x X := hn1.trans hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlognx : Real.log n < Real.log (x X) := Real.log_lt_log (by linarith) hnx
  have hpz : x X ^ sr4Theta ≤ (p : ℝ) := (z_ge X).trans (by exact_mod_cast hp)
  have hlogp : sr4Theta * Real.log (x X) ≤ Real.log p := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold sr4Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogn]
  have ht : sr4Theta = 1 / 7 := rfl
  rw [ht] at hlogp
  push_cast
  nlinarith


lemma log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

lemma prod_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

/-- The unbiased cell sums of a composite with two distinct primes. -/
lemma cell_sums {n : ℕ} (hn : 1 < n) (h2 : 1 < n.primeFactors.card) :
    (∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p) < 1001 ∧
      1001 < (∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p) +
        ∑ p ∈ n.primeFactors, n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  let r (p : ℕ) : ℝ := 1001 * Real.log p / Real.log n
  have hr0 (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ r p := by
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this.le)
    positivity
  have hcell_le (p : ℕ) (hp : p ∈ n.primeFactors) : (sr4Cell n p : ℝ) ≤ r p :=
    Nat.floor_le (hr0 p hp)
  have hcell_lt (p : ℕ) : r p < (sr4Cell n p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : (0 : ℝ) < n.factorization p := by
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    exact_mod_cast this
  have htotal : ∑ p ∈ n.primeFactors, r p * n.factorization p = 1001 := by
    have h := log_eq_sum_factorization hn0
    calc ∑ p ∈ n.primeFactors, r p * n.factorization p
        = 1001 / Real.log n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          simp only [r]
          ring
      _ = 1001 := by rw [← h]; field_simp
  have hne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne₁₂⟩ := one_lt_card.mp h2
  have hstrict : (sr4Cell n p₁ : ℝ) < r p₁ := by
    refine lt_of_le_of_ne (hcell_le p₁ hp₁) fun heq => hne₁₂ ?_
    have hpr₁ := Nat.prime_of_mem_primeFactors hp₁
    have hpr₂ := Nat.prime_of_mem_primeFactors hp₂
    set c := sr4Cell n p₁
    have hlog : (c : ℝ) * Real.log n = 1001 * Real.log p₁ := by
      have := heq
      simp only [r] at this
      field_simp at this
      linarith
    have hpow : ((n : ℝ) ^ c) = (p₁ : ℝ) ^ (1001 : ℕ) := by
      have hp₁r : (0 : ℝ) < p₁ := by exact_mod_cast hpr₁.pos
      have hnr : (0 : ℝ) < n := by linarith
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_pow, Real.log_pow, hlog]
      push_cast
      ring
    have hnat : n ^ c = p₁ ^ 1001 := by exact_mod_cast hpow
    have hc : c ≠ 0 := by
      intro hc0
      have hlp : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hpr₁.one_lt)
      rw [hc0, Nat.cast_zero, zero_mul] at hlog
      linarith
    have hdiv : p₂ ∣ p₁ ^ 1001 := by
      rw [← hnat]
      exact (Nat.dvd_of_mem_primeFactors hp₂).trans (dvd_pow_self n hc)
    exact ((Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp (hpr₂.dvd_of_dvd_pow hdiv)).symm
  constructor
  · have hlt : ((∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p : ℕ) : ℝ) < 1001 := by
      push_cast
      rw [← htotal]
      apply sum_lt_sum
      · intro p hp
        exact mul_le_mul_of_nonneg_right (hcell_le p hp) (hm p hp).le
      · exact ⟨p₁, hp₁, mul_lt_mul_of_pos_right hstrict (hm p₁ hp₁)⟩
    exact_mod_cast hlt
  · have hlt : (1001 : ℝ) < ((∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p +
        ∑ p ∈ n.primeFactors, n.factorization p : ℕ) : ℝ) := by
      push_cast
      rw [← sum_add_distrib, ← htotal]
      apply sum_lt_sum_of_nonempty hne
      intro p hp
      have := mul_lt_mul_of_pos_right (hcell_lt p) (hm p hp)
      linarith
    exact_mod_cast hlt

/-- At most six prime factors with multiplicity in a rough integer of the interval.
At `θ = 1/7` only `x ≤ Z ^ 7` holds, and `n < x` closes the argument. -/
lemma factor_count_le {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr4Theta) n = 1) :
    ∑ p ∈ n.primeFactors, n.factorization p ≤ 6 := by
  obtain ⟨hn0, hz⟩ := phi_eq_one_iff.mp hrough
  set j := ∑ p ∈ n.primeFactors, n.factorization p
  have hZ : sr2Z X sr4Theta ^ j ≤ n := by
    calc sr2Z X sr4Theta ^ j = ∏ p ∈ n.primeFactors, sr2Z X sr4Theta ^ n.factorization p :=
          (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hz p hp) _
      _ = n := prod_factorization_eq hn0.ne'
  by_contra! hj
  have hx1 : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hnx := real_lt_of_mem_I hn (by omega)
  have hZ1 : 1 ≤ sr2Z X sr4Theta := z_pos (by omega)
  have h7 : x X ≤ (sr2Z X sr4Theta : ℝ) ^ 7 := calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = x X ^ (sr4Theta * ((7 : ℕ) : ℝ)) := by norm_num [sr4Theta]
    _ = (x X ^ sr4Theta) ^ (7 : ℕ) := Real.rpow_mul_natCast hx0.le _ _
    _ ≤ (sr2Z X sr4Theta : ℝ) ^ 7 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) (z_ge X) 7
  have h7n : (sr2Z X sr4Theta : ℝ) ^ 7 ≤ (n : ℝ) := by
    have : sr2Z X sr4Theta ^ 7 ≤ n := (Nat.pow_le_pow_right hZ1 hj).trans hZ
    exact_mod_cast this
  linarith


/-! ### Facts moved from the stage-3 `Bad` file, so that the classes need not wait for `Mass` -/

lemma cell_le_of_le {m n q : ℕ} (hn : 1 < n) (hnm : n ≤ m) (hq : 0 < q) :
    sr4Cell m q ≤ sr4Cell n q := by
  unfold sr4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlognm : Real.log n ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast (zero_lt_one.trans hn)) (by exact_mod_cast hnm)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognm

lemma omega_le_six {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr4Theta) n = 1) : n.primeFactors.card ≤ 6 := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  refine le_trans ?_ (factor_count_le hX hn hrough)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors hp)

lemma card_squarefree_divisors_le {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr4Theta) n = 1) :
    ((n.divisors.filter Squarefree).card : ℝ) ≤ 64 := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  have h := sum_squarefree_divisors hn0 (M := ℕ) (fun _ => 1)
  rw [← card_eq_sum_ones] at h
  have hlen : ((primeList n).sublists.map (fun _ => (1 : ℕ))).sum = 2 ^ (primeList n).length := by
    rw [← List.length_sublists]
    simp
  rw [h, hlen, primeList_length]
  have h6 := omega_le_six hX hn hrough
  have : 2 ^ n.primeFactors.card ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h6
  have : (2 ^ n.primeFactors.card : ℕ) ≤ 64 := by simpa using this
  exact_mod_cast this

/-! ### Cells of subproducts and the eligibility of a squarefree divisor

Write `r p = 1001 log p / log n`; the cell of `p` is `⌊r p⌋`. For a set `T` of distinct primes of `n`
with product `d`, `λ = Σ_T r p = 1001 log d / log n`, and `d ^ 1001 ≤ n ^ 572 ⇔ λ ≤ 572`. -/

lemma r_nonneg {n p : ℕ} (hn : 1 < n) (hp : 0 < p) : 0 ≤ 1001 * Real.log p / Real.log n := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  positivity

lemma cell_le_r {n p : ℕ} (hn : 1 < n) (hp : 0 < p) :
    (sr4Cell n p : ℝ) ≤ 1001 * Real.log p / Real.log n :=
  Nat.floor_le (r_nonneg hn hp)

lemma r_lt_cell {n p : ℕ} : 1001 * Real.log p / Real.log n < (sr4Cell n p : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma sum_r_mul {n : ℕ} (hn : 1 < n) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (1001 * Real.log p / Real.log n) = 1001 := by
  have hn0 : n ≠ 0 := by omega
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have h := log_eq_sum_factorization hn0
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (1001 * Real.log p / Real.log n)
      = 1001 / Real.log n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        ring
    _ = 1001 := by rw [← h]; field_simp

lemma sum_weight_mul {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (x : ℕ → ℝ) :
    ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) * x p =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * x p - ∑ p ∈ T, x p := by
  have : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) * x p =
      (n.factorization p : ℝ) * x p - if p ∈ T then x p else 0 := by
    intro p _
    split_ifs <;> ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_ite_mem, inter_eq_right.mpr hT]

lemma weight_nonneg {n : ℕ} (hn : 1 < n) (T : Finset ℕ) {p : ℕ} (hp : p ∈ n.primeFactors) :
    0 ≤ (n.factorization p : ℝ) - if p ∈ T then 1 else 0 := by
  have h1 : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
  have h2 : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast h1
  split_ifs <;> linarith

/-- `Σ_T r ≤ 1001 - s + B`. -/
lemma lam_le_tail {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    ∑ p ∈ T, (1001 * Real.log p / Real.log n) ≤
      1001 - (∑ p ∈ n.primeFactors, (sr4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ T, (sr4Cell n p : ℝ) := by
  have h1 := sum_weight_mul hT (fun p => 1001 * Real.log p / Real.log n)
  have h2 := sum_weight_mul hT (fun p => (sr4Cell n p : ℝ))
  rw [sum_r_mul hn] at h1
  have hle : ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (sr4Cell n p : ℝ) ≤
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (1001 * Real.log p / Real.log n) := by
    refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (cell_le_r hn (Nat.prime_of_mem_primeFactors hp).pos) (weight_nonneg hn T hp)
  have e : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (sr4Cell n p : ℝ) =
      ∑ p ∈ n.primeFactors, (sr4Cell n p : ℝ) * n.factorization p :=
    sum_congr rfl fun p _ => mul_comm _ _
  rw [h1, h2, e] at hle
  linarith

/-- `1001 - s + B - (n_f - j) ≤ Σ_T r`. -/
lemma lam_ge_tail {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    1001 - (∑ p ∈ n.primeFactors, (sr4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ T, (sr4Cell n p : ℝ) -
        ((∑ p ∈ n.primeFactors, (n.factorization p : ℝ)) - T.card) ≤
      ∑ p ∈ T, (1001 * Real.log p / Real.log n) := by
  have h1 := sum_weight_mul hT (fun p => 1001 * Real.log p / Real.log n)
  have h2 := sum_weight_mul hT (fun p => (sr4Cell n p : ℝ) + 1)
  rw [sum_r_mul hn] at h1
  have hle : ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (1001 * Real.log p / Real.log n) ≤
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        ((sr4Cell n p : ℝ) + 1) := by
    refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left (r_lt_cell).le (weight_nonneg hn T hp)
  rw [h1, h2] at hle
  have e1 : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * ((sr4Cell n p : ℝ) + 1) =
      (∑ p ∈ n.primeFactors, (sr4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have e2 : ∑ p ∈ T, ((sr4Cell n p : ℝ) + 1) = ∑ p ∈ T, (sr4Cell n p : ℝ) + T.card := by
    rw [sum_add_distrib]
    simp
  rw [e1, e2] at hle
  linarith

lemma lam_ge_head {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    ∑ p ∈ T, (sr4Cell n p : ℝ) ≤ ∑ p ∈ T, (1001 * Real.log p / Real.log n) :=
  sum_le_sum fun _ hp => cell_le_r hn (Nat.prime_of_mem_primeFactors (hT hp)).pos

lemma lam_le_head {n : ℕ} {T : Finset ℕ} :
    ∑ p ∈ T, (1001 * Real.log p / Real.log n) ≤ ∑ p ∈ T, (sr4Cell n p : ℝ) + T.card := by
  have : ∑ p ∈ T, (1001 * Real.log p / Real.log n) ≤ ∑ p ∈ T, ((sr4Cell n p : ℝ) + 1) :=
    sum_le_sum fun _ _ => r_lt_cell.le
  rw [sum_add_distrib] at this
  simpa using this

lemma primeList_prod_dvd {n : ℕ} : (primeList n).prod ∣ n := by
  have h := List.prod_toFinset (fun p : ℕ => p) (primeList_nodup n)
  rw [primeList_toFinset, List.map_id'] at h
  rw [← h]
  exact Nat.prod_primeFactors_dvd n

lemma sublist_facts {n : ℕ} {l : List ℕ} (hl : l.Sublist (primeList n)) :
    l.Nodup ∧ (∀ p ∈ l, p.Prime) ∧ l.toFinset ⊆ n.primeFactors ∧ l.prod ∣ n ∧
      Squarefree l.prod ∧ (l.prod).primeFactorsList = l := by
  have hprime : ∀ p ∈ primeList n, p.Prime := fun p h =>
    Nat.prime_of_mem_primeFactors (mem_primeList.mp h)
  have hnd : l.Nodup := (primeList_nodup n).sublist hl
  have hlp : ∀ p ∈ l, p.Prime := fun p h => hprime p (hl.subset h)
  have hpf := sublist_prod_primeFactorsList (primeList_pairwise n) hprime hl
  have hl0 : l.prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro h0
    exact Nat.not_prime_zero (hlp 0 h0)
  refine ⟨hnd, hlp, ?_, hl.prod_dvd_prod.trans primeList_prod_dvd, ?_, hpf⟩
  · intro p hp
    exact mem_primeList.mp (hl.subset (List.mem_toFinset.mp hp))
  · rw [Nat.squarefree_iff_nodup_primeFactorsList hl0, hpf]
    exact hnd

/-- (E1) A squarefree divisor `d > 1` never has `d ^ 1001 = n ^ 572`, as `572 ∤ 1001`. -/
lemma pow_ne_of_squarefree {n d : ℕ} (hd : Squarefree d) (hd1 : 1 < d) :
    d ^ 1001 ≠ n ^ 572 := by
  intro h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1.ne'
  have h1 : d.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hd hp hpd
  have h2 := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h1] at h2
  omega

lemma lam_elig {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (h : 1001 * Real.log d / Real.log n ≤ 572) : d ^ 1001 ≤ n ^ 572 := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hlogn] at h
  have h1 : Real.log ((d : ℝ) ^ 1001) ≤ Real.log ((n : ℝ) ^ 572) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h2 := (Real.log_le_log_iff (pow_pos (by exact_mod_cast hd) _)
    (pow_pos (by exact_mod_cast (zero_lt_one.trans hn)) _)).mp h1
  exact_mod_cast h2

lemma lam_not_elig {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (hne : d ^ 1001 ≠ n ^ 572)
    (h : 572 ≤ 1001 * Real.log d / Real.log n) : ¬ d ^ 1001 ≤ n ^ 572 := by
  intro hle
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [le_div_iff₀ hlogn] at h
  have h1 : Real.log ((n : ℝ) ^ 572) ≤ Real.log ((d : ℝ) ^ 1001) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h2 := (Real.log_le_log_iff (pow_pos (by exact_mod_cast (zero_lt_one.trans hn)) _)
    (pow_pos (by exact_mod_cast hd) _)).mp h1
  have h3 : n ^ 572 ≤ d ^ 1001 := by exact_mod_cast h2
  exact hne (le_antisymm hle h3)

lemma lam_prod {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime) :
    1001 * Real.log ((l.prod : ℕ) : ℝ) / Real.log n =
      ∑ p ∈ l.toFinset, (1001 * Real.log p / Real.log n) := by
  have h1 : (l.prod : ℕ) = ∏ p ∈ l.toFinset, p := by
    have := List.prod_toFinset (fun p : ℕ => p) hnd
    rw [List.map_id'] at this
    exact this.symm
  rw [h1, Nat.cast_prod, Real.log_prod, mul_sum, sum_div]
  intro p hp'
  exact_mod_cast (hp p (List.mem_toFinset.mp hp')).pos.ne'

lemma mark_cases (B j s nf a : ℤ) (E : Prop) [Decidable E]
    (hsure : min (B + j) (1001 - s + B) ≤ 572 → E)
    (habs : ¬ min (B + j) (1001 - s + B) ≤ 572 → 572 ≤ max B (1001 - s + B - (nf - j)) → ¬ E) :
    (if E then a else 0) ≤
      (if min (B + j) (1001 - s + B) ≤ 572 then a
        else if 572 ≤ max B (1001 - s + B - (nf - j)) then 0 else max a 0) := by
  by_cases h1 : min (B + j) (1001 - s + B) ≤ 572
  · rw [if_pos h1, if_pos (hsure h1)]
  · rw [if_neg h1]
    by_cases h2 : 572 ≤ max B (1001 - s + B - (nf - j))
    · rw [if_pos h2, if_neg (habs h1 h2)]
    · rw [if_neg h2]
      by_cases hE : E
      · rw [if_pos hE]; exact le_max_left _ _
      · rw [if_neg hE]; exact le_max_right _ _

/-- Atomic form of the three-status bound. -/
lemma mark_core (lam : ℝ) (B s nf j : ℕ) (a : ℤ) (E : Prop) [Decidable E]
    (h1 : (B : ℝ) ≤ lam) (h2 : lam ≤ B + j) (h3 : lam ≤ 1001 - s + B)
    (h4 : 1001 - (s : ℝ) + B - (nf - j) ≤ lam)
    (hj0 : j = 0 → B = 0)
    (hsure : lam ≤ 572 → E) (habs : 572 ≤ lam → 1 ≤ j → ¬ E) :
    (if E then a else 0) ≤
      (if min ((B : ℤ) + (j : ℤ)) (1001 - (s : ℤ) + (B : ℤ)) ≤ 572 then a
        else if 572 ≤ max (B : ℤ) (1001 - (s : ℤ) + (B : ℤ) - ((nf : ℤ) - (j : ℤ))) then 0
          else max a 0) := by
  apply mark_cases
  · intro h
    apply hsure
    rcases min_le_iff.mp h with h | h
    · have h' : (B : ℝ) + j ≤ 572 := by exact_mod_cast h
      linarith
    · have h' : 1001 - (s : ℝ) + B ≤ 572 := by exact_mod_cast h
      linarith
  · intro hhi hlo
    have hj : 1 ≤ j := by
      by_contra hj
      have hj' : j = 0 := by omega
      have hB := hj0 hj'
      apply hhi
      refine (min_le_left _ _).trans ?_
      subst hj' hB
      norm_num
    apply habs _ hj
    rcases le_max_iff.mp hlo with h | h
    · have h' : (572 : ℝ) ≤ B := by exact_mod_cast h
      linarith
    · have h' : (572 : ℝ) ≤ 1001 - (s : ℝ) + B - ((nf : ℝ) - j) := by exact_mod_cast h
      linarith

/-- The mark value of a sublist bounds the eligible numerator. -/
lemma mark_le {n : ℕ} (hn : 1 < n) {l : List ℕ} (hl : l.Sublist (primeList n)) :
    (if l.prod ^ 1001 ≤ n ^ 572 then sr4Num (l.map (sr4Cell n)) else 0) ≤
      sr4MarkValue ((primeList n).map fun p => (sr4Cell n p, n.factorization p))
        (l.map fun p => (sr4Cell n p, n.factorization p)) := by
  obtain ⟨hnd, hlp, hT, hdn, hsq, hpf⟩ := sublist_facts hl
  have hB : ((l.map fun p => (sr4Cell n p, n.factorization p)).map Prod.fst).sum =
      ∑ p ∈ l.toFinset, sr4Cell n p := by
    rw [List.sum_toFinset (sr4Cell n) hnd, List.map_map]
    rfl
  have hs : (((primeList n).map fun p => (sr4Cell n p, n.factorization p)).map
      (fun e => e.1 * e.2)).sum = ∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p := by
    rw [List.map_map]
    exact sum_primeList n (fun p => sr4Cell n p * n.factorization p)
  have hnf : (((primeList n).map fun p => (sr4Cell n p, n.factorization p)).map Prod.snd).sum =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [List.map_map]
    exact sum_primeList n (fun p => n.factorization p)
  have hj : (l.map fun p => (sr4Cell n p, n.factorization p)).length = l.toFinset.card := by
    rw [List.length_map, List.toFinset_card_of_nodup hnd]
  have hnum : (l.map fun p => (sr4Cell n p, n.factorization p)).map Prod.fst =
      l.map (sr4Cell n) := by
    rw [List.map_map]
    rfl
  have hprod_pos : 0 < l.prod := List.prod_pos (fun p hp => (hlp p hp).pos)
  have h1 := lam_ge_head hn hT
  have h2 := lam_le_head (n := n) (T := l.toFinset)
  have h3 := lam_le_tail hn hT
  have h4 := lam_ge_tail hn hT
  rw [← lam_prod hnd hlp] at h1 h2 h3 h4
  have hBr : ((((l.map fun p => (sr4Cell n p, n.factorization p)).map Prod.fst).sum : ℕ) : ℝ) =
      ∑ p ∈ l.toFinset, (sr4Cell n p : ℝ) := by
    rw [hB]; push_cast; rfl
  have hsr : (((((primeList n).map fun p => (sr4Cell n p, n.factorization p)).map
      (fun e => e.1 * e.2)).sum : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, (sr4Cell n p : ℝ) * n.factorization p := by
    rw [hs]; push_cast; rfl
  have hnfr : (((((primeList n).map fun p => (sr4Cell n p, n.factorization p)).map
      Prod.snd).sum : ℕ) : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [hnf]; push_cast; rfl
  have hjr : (((l.map fun p => (sr4Cell n p, n.factorization p)).length : ℕ) : ℝ) =
      l.toFinset.card := by
    rw [hj]
  have hnumeq : sr4Num ((l.map fun p => (sr4Cell n p, n.factorization p)).map Prod.fst) =
      sr4Num (l.map (sr4Cell n)) := by rw [hnum]
  unfold sr4MarkValue
  rw [hnumeq]
  refine mark_core (1001 * Real.log ((l.prod : ℕ) : ℝ) / Real.log n) _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hBr]; exact h1
  · rw [hBr, hjr]; exact h2
  · rw [hBr, hsr]; exact h3
  · rw [hBr, hsr, hnfr, hjr]; exact h4
  · intro h0
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using h0)
    subst this
    simp
  · exact lam_elig hn hprod_pos
  · intro hlam hj1
    have hne : l ≠ [] := by
      rintro rfl
      simp at hj1
    have hd1 : 1 < l.prod := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hne
      have hdvd : p ∣ l.prod := List.dvd_prod hp
      have : p ≤ l.prod := Nat.le_of_dvd hprod_pos hdvd
      have := (hlp p hp).two_le
      omega
    exact lam_not_elig hn hprod_pos (pow_ne_of_squarefree hsq hd1) hlam


/-- The sign certificate bounds the eligible numerator sum of a rough composite with at least
two distinct primes and no square deduction: each sublist contributes at most its mark value. -/
lemma elig_sum_le (hsign : sr4_sign_certificate) {n : ℕ} (hn : 1 < n)
    (hk : 1 < n.primeFactors.card) (hj : ∑ p ∈ n.primeFactors, n.factorization p ≤ 6)
    (hcell : ∀ p ∈ n.primeFactors, 143 ≤ sr4Cell n p)
    (hsq : ∀ p ∈ n.primeFactors, 1 < n.factorization p → 572 < 2 * (sr4Cell n p + 1)) :
    ((primeList n).sublists.map (fun l =>
      if l.prod ^ 1001 ≤ n ^ 572 then sr4Num (l.map (sr4Cell n)) else 0)).sum ≤ -10002 := by
  set v := (primeList n).map (fun p => (sr4Cell n p, n.factorization p)) with hv
  have hb : v.map Prod.fst = cellList n := by
    simp only [v, cellList, List.map_map]
    rfl
  have hjv : (v.map Prod.snd).sum = ∑ p ∈ n.primeFactors, n.factorization p := by
    simp only [v, List.map_map]
    exact sum_primeList n _
  have hsv : (v.map fun e => e.1 * e.2).sum =
      ∑ p ∈ n.primeFactors, sr4Cell n p * n.factorization p := by
    simp only [v, List.map_map]
    exact sum_primeList n _
  have h := hsign v
  dsimp only at h
  obtain ⟨hs, hsj⟩ := cell_sums hn hk
  have hpoly : sr4Polynomial v ≤ -2 := by
    apply h
    · rw [hb]
      unfold cellList
      rw [List.pairwise_map]
      refine (primeList_pairwise n).imp_of_mem fun ha _ hab => cell_mono n ?_ hab hn
      exact (Nat.prime_of_mem_primeFactors (mem_primeList.mp ha)).pos
    · rw [hv, List.length_map, primeList_length]
      exact hk
    · rw [hjv]
      exact hj
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have hp' := mem_primeList.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hp'
      refine ⟨hcell p hp', ?_, hsq p hp'⟩
      exact hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp')
    · rw [hsv]
      exact hs
    · rw [hsv, hjv]
      exact hsj
  unfold sr4Polynomial at hpoly
  rw [hv, List.sublists_map, List.map_map] at hpoly
  have hle : ((primeList n).sublists.map (fun l =>
        if l.prod ^ 1001 ≤ n ^ 572 then sr4Num (l.map (sr4Cell n)) else 0)).sum ≤
      ((primeList n).sublists.map (fun l => sr4MarkValue v
        (l.map fun p => (sr4Cell n p, n.factorization p)))).sum := by
    apply List.sum_le_sum
    intro l hl
    exact mark_le hn (List.mem_sublists.mp hl)
  have hle' : ((primeList n).sublists.map (fun l => sr4MarkValue v
        (l.map fun p => (sr4Cell n p, n.factorization p)))).sum =
      ((List.map (fun l => sr4MarkValue v l) (List.map (List.map fun p => (sr4Cell n p, n.factorization p))
        (primeList n).sublists))).sum := by
    rw [List.map_map]
    rfl
  rw [hv] at hle
  rw [hle'] at hle
  have hpoly' : 10000 + ((List.map (fun l => sr4MarkValue ((primeList n).map fun p => (sr4Cell n p, n.factorization p)) l)
      (List.map (List.map fun p => (sr4Cell n p, n.factorization p)) (primeList n).sublists))).sum ≤ -2 := by
    simpa [hv] using hpoly
  linarith

lemma one_pow_le_pow {n a b : ℕ} (hn : 0 < n) : 1 ^ a ≤ n ^ b := by
  rw [one_pow]
  exact Nat.one_le_pow _ _ hn

lemma not_pow_le_of_lt {n a b : ℕ} (hn : 1 < n) (hab : a < b) : ¬ n ^ b ≤ n ^ a :=
  Nat.not_le.mpr (Nat.pow_lt_pow_right hn hab)

lemma not_square_of_squareCount {n p : ℕ} (hn : n ≠ 0) (hcount : squareCount n = 0)
    (hp : p ∈ n.primeFactors) (hm : 1 < n.factorization p) : 572 < 2 * (sr4Cell n p + 1) := by
  by_contra! hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr hm
  have hmem : p ^ 2 ∈ n.divisors.filter
      (fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr4Cell n d.sqrt + 1) ≤ 572) := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, ?_⟩
    rw [Nat.sqrt_eq']
    exact ⟨hpr, rfl, hle⟩
  have := card_pos.mpr ⟨_, hmem⟩
  unfold squareCount at hcount
  omega

lemma prime_power_root {X n p : ℕ} (hn : n ∈ srI X) (hpn : n.primeFactors = {p})
    (hnp : ¬ n.Prime) (hj : ∑ q ∈ n.primeFactors, n.factorization q ≤ 6) :
    0 < rootCount X n := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  have hp : p ∈ n.primeFactors := by rw [hpn]; exact mem_singleton_self p
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hnpow : p ^ n.factorization p = n := by
    have := prod_factorization_eq hn0
    rwa [hpn, prod_singleton] at this
  rw [hpn, sum_singleton] at hj
  have hm2 : 2 ≤ n.factorization p := by
    by_contra! hlt
    interval_cases h : n.factorization p
    · rw [pow_zero] at hnpow
      subst hnpow
      simp at hpn
    · rw [pow_one] at hnpow
      exact hnp (hnpow ▸ hpr)
  have hroot : sr3Root X p := ⟨n.factorization p, mem_Icc.mpr ⟨hm2, hj⟩, by rw [hnpow]; exact hn⟩
  apply card_pos.mpr
  exact ⟨p, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn0⟩,
    hpr, hroot⟩⟩


end SieveRange4Mean

open SieveRange4Mean
open SieveRangeMean (phi_eq_one_iff)

theorem sr4_signs_of (htable : sr4_table_bounds) (hsign : sr4_sign_certificate) : sr4_signs := by
  refine ⟨16, by decide, ?_⟩
  intro X hX n
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hbudget : 0 ≤ 14000 * Real.log (x X) := by positivity
  by_cases hn : n ∈ srI X
  · have hn1 : 1 < n := by
      have := (mem_Ioc.mp hn).1
      omega
    have hn0 : n ≠ 0 := by omega
    have hW : sr4W X n = Real.log (x X) * srPhi (sr2Z X sr4Theta) n *
        ∑ d ∈ n.divisors, sr4Coeff X n d := if_pos hn
    by_cases hrough : srPhi (sr2Z X sr4Theta) n = 1
    · have hz : ∀ q ∈ n.primeFactors, sr2Z X sr4Theta ≤ q := fun q hq => rough_prime_ge hrough hq
      rw [hrough, mul_one, coeff_sum_eq hn1 hz, elig_sum_eq hn0] at hW
      have hnx := real_lt_of_mem_I hn (by omega)
      have hj := factor_count_le (by omega) hn hrough
      have hk : n.primeFactors.card ≤ 6 := by
        refine le_trans ?_ hj
        rw [card_eq_sum_ones]
        refine sum_le_sum fun p hp => ?_
        exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
          (Nat.dvd_of_mem_primeFactors hp)
      have hR := rootCount_le X n hn0
      have hS := squareCount_le n hn0
      set F : List ℕ → ℤ := fun l =>
        if l.prod ^ 1001 ≤ n ^ 572 then sr4Num (l.map (sr4Cell n)) else 0 with hF
      have hFb : ∀ l, |F l| ≤ 80000 := by
        intro l
        simp only [hF]
        split_ifs
        · exact htable.1 _
        · simp
      have hA := abs_list_sum_le (primeList n).sublists F 80000 hFb
      rw [List.length_sublists, primeList_length] at hA
      have hpow : (2 : ℤ) ^ n.primeFactors.card ≤ 64 := by
        calc (2 : ℤ) ^ n.primeFactors.card ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
          _ = 64 := by norm_num
      set A := ((primeList n).sublists.map F).sum with hAdef
      have hA' : |(A : ℝ)| ≤ 5120000 := by
        have : |A| ≤ 5120000 := by
          push_cast at hA
          nlinarith [abs_nonneg A]
        exact_mod_cast this
      have hRr : (rootCount X n : ℝ) ≤ 6 := by exact_mod_cast hR.trans hk
      have hSr : (squareCount n : ℝ) ≤ 6 := by exact_mod_cast hS.trans hk
      have hR0 : (0 : ℝ) ≤ rootCount X n := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ squareCount n := Nat.cast_nonneg _
      have hAbs := abs_le.mp hA'
      refine ⟨fun h => (h hn).elim, ?_, ?_, ?_, fun _ => hrough⟩
      · -- the size bound
        rw [hW, abs_mul, abs_of_nonneg hlog, mul_comm]
        apply mul_le_mul_of_nonneg_right _ hlog
        rw [abs_le]
        constructor <;> nlinarith
      · -- primes
        intro _ hp
        have hpf : n.primeFactors = {n} := hp.primeFactors
        have hR0' : rootCount X n = 0 := by
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro d hd ⟨hdp, j, hjm, hjI⟩
          have hdn : d = n := by
            have := Nat.mem_primeFactors.mpr ⟨hdp, Nat.dvd_of_mem_divisors hd, hn0⟩
            rw [hpf] at this
            exact mem_singleton.mp this
          subst hdn
          obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
          obtain ⟨hlo', hhi'⟩ := mem_Ioc.mp hjI
          have hj2 := (mem_Icc.mp hjm).1
          have hsq : d ^ 2 ≤ d ^ j := Nat.pow_le_pow_right (by omega) hj2
          have h1 : X / 2 ≤ 2 * (X / 4) + 1 := by omega
          have h3 : 4 ≤ X / 4 := by omega
          have h2 : X / 4 + 1 ≤ d := hlo
          have h4 : (X / 4 + 1) * (X / 4 + 1) ≤ d * d := Nat.mul_le_mul h2 h2
          have : X / 2 < d ^ 2 := by rw [pow_two]; nlinarith
          omega
        have hS0' : squareCount n = 0 := by
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro d hd ⟨hdp, hds, _⟩
          have hdvd : d.sqrt ∣ n := (Dvd.intro (d.sqrt) (by rw [← pow_two]; exact hds)).trans
            (Nat.dvd_of_mem_divisors hd)
          have hsqn : d.sqrt = n := (Nat.prime_dvd_prime_iff_eq hdp hp).mp hdvd
          have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
          rw [← hds, hsqn] at hdn
          have := Nat.le_of_dvd hp.pos hdn
          nlinarith [hp.two_le]
        -- the only squarefree divisors are `1` (value `0`) and `n` (not eligible)
        have hA0 : A = 0 := by
          have hpl : primeList n = [n] := by rw [primeList, hpf, sort_singleton]
          have hnn : ¬ n ^ 1001 ≤ n ^ 572 :=
            not_pow_le_of_lt hp.one_lt (by norm_num : 572 < 1001)
          have h1 : (1 : ℕ) ^ 1001 ≤ n ^ 572 := one_pow_le_pow (by omega)
          rw [hAdef, hpl]
          simp only [hF, List.sublists_singleton, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, List.prod_nil, List.prod_cons, mul_one, if_pos h1, if_neg hnn,
            sr4Num_nil]
          rfl
        rw [hW, hR0', hS0', hA0]
        norm_num
      · -- composites
        intro hnp
        rw [hW]
        apply mul_nonpos_of_nonneg_of_nonpos hlog
        by_cases hded : rootCount X n = 0 ∧ squareCount n = 0
        · obtain ⟨hR0', hS0'⟩ := hded
          have hk2 : 1 < n.primeFactors.card := by
            have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
            rcases Nat.lt_or_ge 1 n.primeFactors.card with h | h
            · exact h
            · obtain ⟨p, hp⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr hne))
              have := prime_power_root hn hp hnp hj
              omega
          have hAle : A ≤ -10002 :=
            elig_sum_le hsign hn1 hk2 hj
              (fun p hp => cell_ge hn1 hnx (hz p hp))
              (fun p hp hm => not_square_of_squareCount hn0 hS0' hp hm)
          have hAle' : (A : ℝ) ≤ -10002 := by exact_mod_cast hAle
          rw [hR0', hS0']
          push_cast
          linarith
        · have hpos : (1 : ℝ) ≤ rootCount X n + squareCount n := by
            rcases not_and_or.mp hded with h | h
            · have : (1 : ℝ) ≤ rootCount X n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
              linarith
            · have : (1 : ℝ) ≤ squareCount n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
              linarith
          nlinarith
    · have hphi : srPhi (sr2Z X sr4Theta) n = 0 := by
        unfold srPhi at *
        split_ifs at hrough ⊢ <;> simp_all
      have hW0 : sr4W X n = 0 := by rw [hW, hphi, mul_zero, zero_mul]
      refine ⟨fun h => (h hn).elim, by simpa [hW0] using hbudget, ?_, fun _ => hW0.le,
        fun h => (h hW0).elim⟩
      intro _ hp
      exact (hrough (phi_eq_one_iff.mpr ⟨hp.pos, by
        simpa [hp.primeFactors] using z_le_of_mem_I hX hn⟩)).elim
  · have hW0 : sr4W X n = 0 := if_neg hn
    exact ⟨fun _ => hW0, by simpa [hW0] using hbudget, fun h => (hn h).elim, fun _ => hW0.le,
      fun h => (h hW0).elim⟩

end
end Goldbach
