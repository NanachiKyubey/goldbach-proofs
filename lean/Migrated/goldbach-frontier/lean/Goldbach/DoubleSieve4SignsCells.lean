import Goldbach.DoubleSieve4SignsBasic

/-! # Double sieve 4, module M2s: cells, factor counts and the eligibility bounds

Copy of `DoubleSieveSignsCells` with `300/170/40 → 641/362/83` (exact eligibility `d ^ 641 ≤ n ^ 362`),
seven prime factors (`8 · 83/641 > 1`), and either support `dsIv plus X`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

lemma z_ge (X : ℕ) : x X ^ ds4Theta ≤ (sr2Z X ds4Theta : ℝ) := Nat.le_ceil _

lemma z_pos {X : ℕ} (hX : 0 < X) : 0 < sr2Z X ds4Theta :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _)

/-- Elements of either support lie in `(x/4, x]`. -/
lemma iv_gt {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : x X / 4 < n := by
  have h := (mem_Ioc.mp hn).1
  have h' : X / 4 ≤ dsLo plus X := by
    cases plus <;> simp only [dsLo, Bool.false_eq_true, if_false, if_true] <;> omega
  have : X < 4 * n := by omega
  have hr : (X : ℝ) < 4 * n := by exact_mod_cast this
  unfold x
  linarith

lemma iv_le {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : (n : ℝ) ≤ x X := by
  have h := (mem_Ioc.mp hn).2
  have h' : dsHi plus X ≤ X := by
    cases plus <;> simp only [dsHi, Bool.false_eq_true, if_false, if_true] <;> omega
  unfold x
  exact_mod_cast h.trans h'

lemma iv_pos {plus : Bool} {X n : ℕ} (hX : 8 ≤ X) (hn : n ∈ dsIv plus X) : 1 < n := by
  have h := (mem_Ioc.mp hn).1
  have h' : X / 4 ≤ dsLo plus X := by
    cases plus <;> simp only [dsLo, Bool.false_eq_true, if_false, if_true] <;> omega
  omega

lemma iv_le_nat {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : n ≤ X := by
  have h := (mem_Ioc.mp hn).2
  have h' : dsHi plus X ≤ X := by
    cases plus <;> simp only [dsHi, Bool.false_eq_true, if_false, if_true] <;> omega
  exact h.trans h'

lemma z_le_of_mem {plus : Bool} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv plus X) :
    sr2Z X ds4Theta ≤ n := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx₁ : 1 ≤ x X := by linarith
  have hx₀ : 0 ≤ x X := by linarith
  have hpow : x X ^ ds4Theta ≤ (n : ℝ) := calc
    _ ≤ Real.sqrt (x X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [ds4Theta])
    _ ≤ x X / 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]⟩
    _ ≤ _ := (iv_gt hn).le
  exact Nat.ceil_le.mpr hpow

lemma rough_prime_ge {z n p : ℕ} (hrough : srPhi z n = 1) (hp : p ∈ n.primeFactors) : z ≤ p :=
  (phi_eq_one_iff.mp hrough).2 p hp

lemma cell_mono (n : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hn : 1 < n) :
    ds4Cell n p ≤ ds4Cell n q := by
  unfold ds4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  apply div_le_div_of_nonneg_right _ hlogn.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)

lemma cell_ge {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) ≤ x X) (hp : sr2Z X ds4Theta ≤ p) :
    83 ≤ ds4Cell n p := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 1 < x X := hn1.trans_le hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlognx : Real.log n ≤ Real.log (x X) := Real.log_le_log (by linarith) hnx
  have hpz : x X ^ ds4Theta ≤ (p : ℝ) := (z_ge X).trans (by exact_mod_cast hp)
  have hlogp : ds4Theta * Real.log (x X) ≤ Real.log p := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold ds4Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogn]
  have ht : ds4Theta = 83 / 641 := rfl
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
    (∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p) < 641 ∧
      641 < (∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p) +
        ∑ p ∈ n.primeFactors, n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  let r (p : ℕ) : ℝ := 641 * Real.log p / Real.log n
  have hr0 (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ r p := by
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this.le)
    positivity
  have hcell_le (p : ℕ) (hp : p ∈ n.primeFactors) : (ds4Cell n p : ℝ) ≤ r p :=
    Nat.floor_le (hr0 p hp)
  have hcell_lt (p : ℕ) : r p < (ds4Cell n p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : (0 : ℝ) < n.factorization p := by
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    exact_mod_cast this
  have htotal : ∑ p ∈ n.primeFactors, r p * n.factorization p = 641 := by
    have h := log_eq_sum_factorization hn0
    calc ∑ p ∈ n.primeFactors, r p * n.factorization p
        = 641 / Real.log n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          simp only [r]
          ring
      _ = 641 := by rw [← h]; field_simp
  have hne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne₁₂⟩ := one_lt_card.mp h2
  have hstrict : (ds4Cell n p₁ : ℝ) < r p₁ := by
    refine lt_of_le_of_ne (hcell_le p₁ hp₁) fun heq => hne₁₂ ?_
    have hpr₁ := Nat.prime_of_mem_primeFactors hp₁
    have hpr₂ := Nat.prime_of_mem_primeFactors hp₂
    set c := ds4Cell n p₁
    have hlog : (c : ℝ) * Real.log n = 641 * Real.log p₁ := by
      have := heq
      simp only [r] at this
      field_simp at this
      linarith
    have hpow : ((n : ℝ) ^ c) = (p₁ : ℝ) ^ (641 : ℕ) := by
      have hp₁r : (0 : ℝ) < p₁ := by exact_mod_cast hpr₁.pos
      have hnr : (0 : ℝ) < n := by linarith
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_pow, Real.log_pow, hlog]
      push_cast
      ring
    have hnat : n ^ c = p₁ ^ 641 := by exact_mod_cast hpow
    have hc : c ≠ 0 := by
      intro hc0
      have hlp : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hpr₁.one_lt)
      rw [hc0, Nat.cast_zero, zero_mul] at hlog
      linarith
    have hdiv : p₂ ∣ p₁ ^ 641 := by
      rw [← hnat]
      exact (Nat.dvd_of_mem_primeFactors hp₂).trans (dvd_pow_self n hc)
    exact ((Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp (hpr₂.dvd_of_dvd_pow hdiv)).symm
  constructor
  · have hlt : ((∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p : ℕ) : ℝ) < 641 := by
      push_cast
      rw [← htotal]
      apply sum_lt_sum
      · intro p hp
        exact mul_le_mul_of_nonneg_right (hcell_le p hp) (hm p hp).le
      · exact ⟨p₁, hp₁, mul_lt_mul_of_pos_right hstrict (hm p₁ hp₁)⟩
    exact_mod_cast hlt
  · have hlt : (641 : ℝ) < ((∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p +
        ∑ p ∈ n.primeFactors, n.factorization p : ℕ) : ℝ) := by
      push_cast
      rw [← sum_add_distrib, ← htotal]
      apply sum_lt_sum_of_nonempty hne
      intro p hp
      have := mul_lt_mul_of_pos_right (hcell_lt p) (hm p hp)
      linarith
    exact_mod_cast hlt

/-- At most seven prime factors with multiplicity in a rough integer `n ≤ x`
(`8 · 83/641 > 1`). -/
lemma factor_count_le {X n : ℕ} (hX : 1 < X) (hnx : (n : ℝ) ≤ x X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) :
    ∑ p ∈ n.primeFactors, n.factorization p ≤ 7 := by
  obtain ⟨hn0, hz⟩ := phi_eq_one_iff.mp hrough
  set j := ∑ p ∈ n.primeFactors, n.factorization p
  have hZ : sr2Z X ds4Theta ^ j ≤ n := by
    calc sr2Z X ds4Theta ^ j = ∏ p ∈ n.primeFactors, sr2Z X ds4Theta ^ n.factorization p :=
          (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hz p hp) _
      _ = n := prod_factorization_eq hn0.ne'
  by_contra! hj
  have hx1 : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hZ1 : 1 ≤ sr2Z X ds4Theta := z_pos (by omega)
  have h8 : x X < (sr2Z X ds4Theta : ℝ) ^ 8 := calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < x X ^ (ds4Theta * ((8 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num [ds4Theta])
    _ = (x X ^ ds4Theta) ^ (8 : ℕ) := Real.rpow_mul_natCast hx0.le _ _
    _ ≤ (sr2Z X ds4Theta : ℝ) ^ 8 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) (z_ge X) 8
  have h8n : (sr2Z X ds4Theta : ℝ) ^ 8 ≤ (n : ℝ) := by
    have : sr2Z X ds4Theta ^ 8 ≤ n := (Nat.pow_le_pow_right hZ1 hj).trans hZ
    exact_mod_cast this
  linarith

lemma cell_le_of_le {m n q : ℕ} (hn : 1 < n) (hnm : n ≤ m) (hq : 0 < q) :
    ds4Cell m q ≤ ds4Cell n q := by
  unfold ds4Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlognm : Real.log n ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast (zero_lt_one.trans hn)) (by exact_mod_cast hnm)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognm

lemma omega_le_seven {X n : ℕ} (hX : 1 < X) (hn1 : 0 < n) (hnx : (n : ℝ) ≤ x X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) : n.primeFactors.card ≤ 7 := by
  have hn0 : n ≠ 0 := by omega
  refine le_trans ?_ (factor_count_le hX hnx hrough)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors hp)

lemma card_squarefree_divisors_le {n : ℕ} (hn : n ≠ 0) (hω : n.primeFactors.card ≤ 7) :
    ((n.divisors.filter Squarefree).card : ℝ) ≤ 128 := by
  have h := sum_squarefree_divisors hn (M := ℕ) (fun _ => 1)
  rw [← card_eq_sum_ones] at h
  have hlen : ((primeList n).sublists.map (fun _ => (1 : ℕ))).sum = 2 ^ (primeList n).length := by
    rw [← List.length_sublists]
    simp
  rw [h, hlen, primeList_length]
  have : 2 ^ n.primeFactors.card ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hω
  have : (2 ^ n.primeFactors.card : ℕ) ≤ 128 := by simpa using this
  exact_mod_cast this

/-! ### Cells of subproducts and the eligibility of a squarefree divisor

Write `r p = 641 log p / log n`; the cell of `p` is `⌊r p⌋`. For a set `T` of distinct primes of `n`
with product `d`, `λ = Σ_T r p = 641 log d / log n`, and `d ^ 641 ≤ n ^ 362 ⇔ λ ≤ 362`. -/

lemma r_nonneg {n p : ℕ} (hn : 1 < n) (hp : 0 < p) : 0 ≤ 641 * Real.log p / Real.log n := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  positivity

lemma cell_le_r {n p : ℕ} (hn : 1 < n) (hp : 0 < p) :
    (ds4Cell n p : ℝ) ≤ 641 * Real.log p / Real.log n :=
  Nat.floor_le (r_nonneg hn hp)

lemma r_lt_cell {n p : ℕ} : 641 * Real.log p / Real.log n < (ds4Cell n p : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma sum_r_mul {n : ℕ} (hn : 1 < n) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (641 * Real.log p / Real.log n) = 641 := by
  have hn0 : n ≠ 0 := by omega
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have h := log_eq_sum_factorization hn0
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (641 * Real.log p / Real.log n)
      = 641 / Real.log n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        ring
    _ = 641 := by rw [← h]; field_simp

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

/-- `Σ_T r ≤ 641 - s + B`. -/
lemma lam_le_tail {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    ∑ p ∈ T, (641 * Real.log p / Real.log n) ≤
      641 - (∑ p ∈ n.primeFactors, (ds4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ T, (ds4Cell n p : ℝ) := by
  have h1 := sum_weight_mul hT (fun p => 641 * Real.log p / Real.log n)
  have h2 := sum_weight_mul hT (fun p => (ds4Cell n p : ℝ))
  rw [sum_r_mul hn] at h1
  have hle : ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (ds4Cell n p : ℝ) ≤
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (641 * Real.log p / Real.log n) := by
    refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (cell_le_r hn (Nat.prime_of_mem_primeFactors hp).pos) (weight_nonneg hn T hp)
  have e : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (ds4Cell n p : ℝ) =
      ∑ p ∈ n.primeFactors, (ds4Cell n p : ℝ) * n.factorization p :=
    sum_congr rfl fun p _ => mul_comm _ _
  rw [h1, h2, e] at hle
  linarith

/-- `641 - s + B - (n_f - j) ≤ Σ_T r`. -/
lemma lam_ge_tail {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    641 - (∑ p ∈ n.primeFactors, (ds4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ T, (ds4Cell n p : ℝ) -
        ((∑ p ∈ n.primeFactors, (n.factorization p : ℝ)) - T.card) ≤
      ∑ p ∈ T, (641 * Real.log p / Real.log n) := by
  have h1 := sum_weight_mul hT (fun p => 641 * Real.log p / Real.log n)
  have h2 := sum_weight_mul hT (fun p => (ds4Cell n p : ℝ) + 1)
  rw [sum_r_mul hn] at h1
  have hle : ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        (641 * Real.log p / Real.log n) ≤
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - if p ∈ T then 1 else 0) *
        ((ds4Cell n p : ℝ) + 1) := by
    refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left (r_lt_cell).le (weight_nonneg hn T hp)
  rw [h1, h2] at hle
  have e1 : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * ((ds4Cell n p : ℝ) + 1) =
      (∑ p ∈ n.primeFactors, (ds4Cell n p : ℝ) * n.factorization p) +
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have e2 : ∑ p ∈ T, ((ds4Cell n p : ℝ) + 1) = ∑ p ∈ T, (ds4Cell n p : ℝ) + T.card := by
    rw [sum_add_distrib]
    simp
  rw [e1, e2] at hle
  linarith

lemma lam_ge_head {n : ℕ} (hn : 1 < n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    ∑ p ∈ T, (ds4Cell n p : ℝ) ≤ ∑ p ∈ T, (641 * Real.log p / Real.log n) :=
  sum_le_sum fun _ hp => cell_le_r hn (Nat.prime_of_mem_primeFactors (hT hp)).pos

lemma lam_le_head {n : ℕ} {T : Finset ℕ} :
    ∑ p ∈ T, (641 * Real.log p / Real.log n) ≤ ∑ p ∈ T, (ds4Cell n p : ℝ) + T.card := by
  have : ∑ p ∈ T, (641 * Real.log p / Real.log n) ≤ ∑ p ∈ T, ((ds4Cell n p : ℝ) + 1) :=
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

/-- (E1) A squarefree divisor `d > 1` never has `d ^ 641 = n ^ 362`, since `362 ∤ 641`. -/
lemma pow_ne_of_squarefree {n d : ℕ} (hd : Squarefree d) (hd1 : 1 < d) :
    d ^ 641 ≠ n ^ 362 := by
  intro h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1.ne'
  have h1 : d.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hd hp hpd
  have h2 := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h1] at h2
  omega

lemma lam_elig {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (h : 641 * Real.log d / Real.log n ≤ 362) : d ^ 641 ≤ n ^ 362 := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hlogn] at h
  have h1 : Real.log ((d : ℝ) ^ 641) ≤ Real.log ((n : ℝ) ^ 362) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h2 := (Real.log_le_log_iff (pow_pos (by exact_mod_cast hd) _)
    (pow_pos (by exact_mod_cast (zero_lt_one.trans hn)) _)).mp h1
  exact_mod_cast h2

lemma lam_not_elig {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (hne : d ^ 641 ≠ n ^ 362)
    (h : 362 ≤ 641 * Real.log d / Real.log n) : ¬ d ^ 641 ≤ n ^ 362 := by
  intro hle
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [le_div_iff₀ hlogn] at h
  have h1 : Real.log ((n : ℝ) ^ 362) ≤ Real.log ((d : ℝ) ^ 641) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h2 := (Real.log_le_log_iff (pow_pos (by exact_mod_cast (zero_lt_one.trans hn)) _)
    (pow_pos (by exact_mod_cast hd) _)).mp h1
  have h3 : n ^ 362 ≤ d ^ 641 := by exact_mod_cast h2
  exact hne (le_antisymm hle h3)

lemma lam_prod {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime) :
    641 * Real.log ((l.prod : ℕ) : ℝ) / Real.log n =
      ∑ p ∈ l.toFinset, (641 * Real.log p / Real.log n) := by
  have h1 : (l.prod : ℕ) = ∏ p ∈ l.toFinset, p := by
    have := List.prod_toFinset (fun p : ℕ => p) hnd
    rw [List.map_id'] at this
    exact this.symm
  rw [h1, Nat.cast_prod, Real.log_prod, mul_sum, sum_div]
  intro p hp'
  exact_mod_cast (hp p (List.mem_toFinset.mp hp')).pos.ne'

end Ds4Signs

end
end Goldbach
