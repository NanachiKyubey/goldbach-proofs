import Goldbach.SieveRange3MeanAuxBasic

/-! Pointwise sign, size and support of the stage-3 physical weight. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange3Mean

open SieveRangeMean (phi_eq_one_iff)

lemma z_ge (X : ℕ) : x X ^ sr3Theta ≤ (sr2Z X sr3Theta : ℝ) := Nat.le_ceil _

lemma z_pos {X : ℕ} (hX : 0 < X) : 0 < sr2Z X sr3Theta :=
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

lemma z_le_of_mem_I {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X) : sr2Z X sr3Theta ≤ n := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx₁ : 1 ≤ x X := by linarith
  have hx₀ : 0 ≤ x X := by linarith
  have hpow : x X ^ sr3Theta ≤ (n : ℝ) := calc
    _ ≤ Real.sqrt (x X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [sr3Theta])
    _ ≤ x X / 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]⟩
    _ ≤ _ := (real_gt_of_mem_I hn).le
  exact Nat.ceil_le.mpr hpow

lemma rough_prime_ge {z n p : ℕ} (hrough : srPhi z n = 1) (hp : p ∈ n.primeFactors) : z ≤ p :=
  (phi_eq_one_iff.mp hrough).2 p hp

lemma cell_mono (n : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hn : 1 < n) :
    sr3Cell n p ≤ sr3Cell n q := by
  unfold sr3Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  apply div_le_div_of_nonneg_right _ hlogn.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)

lemma cell_ge {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) < x X) (hp : sr2Z X sr3Theta ≤ p) :
    138 ≤ sr3Cell n p := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 1 < x X := hn1.trans hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlognx : Real.log n < Real.log (x X) := Real.log_lt_log (by linarith) hnx
  have hpz : x X ^ sr3Theta ≤ (p : ℝ) := (z_ge X).trans (by exact_mod_cast hp)
  have hlogp : sr3Theta * Real.log (x X) ≤ Real.log p := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold sr3Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogn]
  have ht : sr3Theta = 23 / 160 := rfl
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
    (∑ p ∈ n.primeFactors, sr3Cell n p * n.factorization p) < 960 ∧
      960 < (∑ p ∈ n.primeFactors, sr3Cell n p * n.factorization p) +
        ∑ p ∈ n.primeFactors, n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  let r (p : ℕ) : ℝ := 960 * Real.log p / Real.log n
  have hr0 (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ r p := by
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this.le)
    positivity
  have hcell_le (p : ℕ) (hp : p ∈ n.primeFactors) : (sr3Cell n p : ℝ) ≤ r p :=
    Nat.floor_le (hr0 p hp)
  have hcell_lt (p : ℕ) : r p < (sr3Cell n p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : (0 : ℝ) < n.factorization p := by
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    exact_mod_cast this
  have htotal : ∑ p ∈ n.primeFactors, r p * n.factorization p = 960 := by
    have h := log_eq_sum_factorization hn0
    calc ∑ p ∈ n.primeFactors, r p * n.factorization p
        = 960 / Real.log n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          simp only [r]
          ring
      _ = 960 := by rw [← h]; field_simp
  have hne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne₁₂⟩ := one_lt_card.mp h2
  have hstrict : (sr3Cell n p₁ : ℝ) < r p₁ := by
    refine lt_of_le_of_ne (hcell_le p₁ hp₁) fun heq => hne₁₂ ?_
    have hpr₁ := Nat.prime_of_mem_primeFactors hp₁
    have hpr₂ := Nat.prime_of_mem_primeFactors hp₂
    set c := sr3Cell n p₁
    have hlog : (c : ℝ) * Real.log n = 960 * Real.log p₁ := by
      have := heq
      simp only [r] at this
      field_simp at this
      linarith
    have hpow : ((n : ℝ) ^ c) = (p₁ : ℝ) ^ (960 : ℕ) := by
      have hp₁r : (0 : ℝ) < p₁ := by exact_mod_cast hpr₁.pos
      have hnr : (0 : ℝ) < n := by linarith
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_pow, Real.log_pow, hlog]
      push_cast
      ring
    have hnat : n ^ c = p₁ ^ 960 := by exact_mod_cast hpow
    have hc : c ≠ 0 := by
      intro hc0
      have hlp : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hpr₁.one_lt)
      rw [hc0, Nat.cast_zero, zero_mul] at hlog
      linarith
    have hdiv : p₂ ∣ p₁ ^ 960 := by
      rw [← hnat]
      exact (Nat.dvd_of_mem_primeFactors hp₂).trans (dvd_pow_self n hc)
    exact ((Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp (hpr₂.dvd_of_dvd_pow hdiv)).symm
  constructor
  · have hlt : ((∑ p ∈ n.primeFactors, sr3Cell n p * n.factorization p : ℕ) : ℝ) < 960 := by
      push_cast
      rw [← htotal]
      apply sum_lt_sum
      · intro p hp
        exact mul_le_mul_of_nonneg_right (hcell_le p hp) (hm p hp).le
      · exact ⟨p₁, hp₁, mul_lt_mul_of_pos_right hstrict (hm p₁ hp₁)⟩
    exact_mod_cast hlt
  · have hlt : (960 : ℝ) < ((∑ p ∈ n.primeFactors, sr3Cell n p * n.factorization p +
        ∑ p ∈ n.primeFactors, n.factorization p : ℕ) : ℝ) := by
      push_cast
      rw [← sum_add_distrib, ← htotal]
      apply sum_lt_sum_of_nonempty hne
      intro p hp
      have := mul_lt_mul_of_pos_right (hcell_lt p) (hm p hp)
      linarith
    exact_mod_cast hlt

/-- At most six prime factors with multiplicity in a rough integer of the interval. -/
lemma factor_count_le {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr3Theta) n = 1) :
    ∑ p ∈ n.primeFactors, n.factorization p ≤ 6 := by
  obtain ⟨hn0, hz⟩ := phi_eq_one_iff.mp hrough
  set j := ∑ p ∈ n.primeFactors, n.factorization p
  have hZ : sr2Z X sr3Theta ^ j ≤ n := by
    calc sr2Z X sr3Theta ^ j = ∏ p ∈ n.primeFactors, sr2Z X sr3Theta ^ n.factorization p :=
          (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hz p hp) _
      _ = n := prod_factorization_eq hn0.ne'
  by_contra! hj
  have hx1 : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hnx := real_lt_of_mem_I hn (by omega)
  have hZ1 : 1 ≤ sr2Z X sr3Theta := z_pos (by omega)
  have h7 : x X < (sr2Z X sr3Theta : ℝ) ^ 7 := calc
    x X = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < x X ^ (sr3Theta * ((7 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num [sr3Theta])
    _ = (x X ^ sr3Theta) ^ (7 : ℕ) := Real.rpow_mul_natCast hx0.le _ _
    _ ≤ (sr2Z X sr3Theta : ℝ) ^ 7 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) (z_ge X) 7
  have h7n : (sr2Z X sr3Theta : ℝ) ^ 7 ≤ (n : ℝ) := by
    have : sr2Z X sr3Theta ^ 7 ≤ n := (Nat.pow_le_pow_right hZ1 hj).trans hZ
    exact_mod_cast this
  linarith

/-- The sign certificate applies to a rough composite with at least two distinct primes and
no deductions. -/
lemma polynomial_le (hsign : sr3_sign_certificate) {n : ℕ} (hn : 1 < n)
    (hk : 1 < n.primeFactors.card) (hj : ∑ p ∈ n.primeFactors, n.factorization p ≤ 6)
    (hcell : ∀ p ∈ n.primeFactors, 138 ≤ sr3Cell n p)
    (hsq : ∀ p ∈ n.primeFactors, 1 < n.factorization p → 549 < 2 * (sr3Cell n p + 1)) :
    sr3Polynomial (cellList n) ≤ -2 := by
  set v := (primeList n).map (fun p => (sr3Cell n p, n.factorization p)) with hv
  have hb : v.map Prod.fst = cellList n := by
    simp only [v, cellList, List.map_map]
    rfl
  have hjv : (v.map Prod.snd).sum = ∑ p ∈ n.primeFactors, n.factorization p := by
    simp only [v, List.map_map]
    exact sum_primeList n _
  have hsv : (v.map fun e => e.1 * e.2).sum =
      ∑ p ∈ n.primeFactors, sr3Cell n p * n.factorization p := by
    simp only [v, List.map_map]
    exact sum_primeList n _
  have h := hsign v
  dsimp only at h
  rw [hb, hjv, hsv] at h
  obtain ⟨hs, hsj⟩ := cell_sums hn hk
  apply h _ _ hj _ hs hsj
  · unfold cellList
    rw [List.pairwise_map]
    refine (primeList_pairwise n).imp_of_mem fun ha _ hab => cell_mono n ?_ hab hn
    exact (Nat.prime_of_mem_primeFactors (mem_primeList.mp ha)).pos
  · rw [hv, List.length_map, primeList_length]
    exact hk
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hp' := mem_primeList.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    refine ⟨hcell p hp', ?_, hsq p hp'⟩
    exact hpr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp')

lemma not_square_of_squareCount {n p : ℕ} (hn : n ≠ 0) (hcount : squareCount n = 0)
    (hp : p ∈ n.primeFactors) (hm : 1 < n.factorization p) : 549 < 2 * (sr3Cell n p + 1) := by
  by_contra! hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr hm
  have hmem : p ^ 2 ∈ n.divisors.filter
      (fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr3Cell n d.sqrt + 1) ≤ 549) := by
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

end SieveRange3Mean

open SieveRange3Mean
open SieveRangeMean (phi_eq_one_iff)

theorem sr3_signs_of (htable : sr3_table_bounds) (hsign : sr3_sign_certificate) : sr3_signs := by
  refine ⟨16, by decide, ?_⟩
  intro X hX n
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hbudget : 0 ≤ 14000 * Real.log (x X) := by positivity
  by_cases hn : n ∈ srI X
  · have hn1 : 1 < n := by
      have := (mem_Ioc.mp hn).1
      omega
    have hn0 : n ≠ 0 := by omega
    have hW : sr3W X n = Real.log (x X) * srPhi (sr2Z X sr3Theta) n *
        ∑ d ∈ n.divisors, sr3Coeff X n d := if_pos hn
    by_cases hrough : srPhi (sr2Z X sr3Theta) n = 1
    · have hz : ∀ q ∈ n.primeFactors, sr2Z X sr3Theta ≤ q := fun q hq => rough_prime_ge hrough hq
      rw [hrough, mul_one, coeff_sum_eq hn1 hz] at hW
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
      have hA := abs_sublists_sum_le htable (cellList n)
      have hlen : (cellList n).length = n.primeFactors.card := by
        rw [cellList, List.length_map, primeList_length]
      rw [hlen] at hA
      have hpow : (2 : ℤ) ^ n.primeFactors.card ≤ 64 := by
        calc (2 : ℤ) ^ n.primeFactors.card ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
          _ = 64 := by norm_num
      set A := ((cellList n).sublists.map sr3Num).sum with hAdef
      have hA' : |(A : ℝ)| ≤ 2560000 := by
        have : |A| ≤ 2560000 := by nlinarith [abs_nonneg A]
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
        have hcl : cellList n = [960] := by
          rw [cellList, primeList, hpf, sort_singleton, List.map_singleton]
          congr 1
          unfold sr3Cell
          have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn1)).ne'
          rw [mul_div_assoc, div_self hlogn, mul_one]
          exact Nat.floor_natCast 960
        have hA0 : A = 0 := by
          rw [hAdef, hcl]
          decide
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
          have hpoly := polynomial_le hsign hn1 hk2 hj
            (fun p hp => cell_ge hn1 hnx (hz p hp))
            (fun p hp hm => not_square_of_squareCount hn0 hS0' hp hm)
          unfold sr3Polynomial at hpoly
          rw [cellList] at hpoly
          have hAle : A ≤ -10002 := by
            rw [hAdef, cellList]
            linarith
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
    · have hphi : srPhi (sr2Z X sr3Theta) n = 0 := by
        unfold srPhi at *
        split_ifs at hrough ⊢ <;> simp_all
      have hW0 : sr3W X n = 0 := by rw [hW, hphi, mul_zero, zero_mul]
      refine ⟨fun h => (h hn).elim, by simpa [hW0] using hbudget, ?_, fun _ => hW0.le,
        fun h => (h hW0).elim⟩
      intro _ hp
      exact (hrough (phi_eq_one_iff.mpr ⟨hp.pos, by
        simpa [hp.primeFactors] using z_le_of_mem_I hX hn⟩)).elim
  · have hW0 : sr3W X n = 0 := if_neg hn
    exact ⟨fun _ => hW0, by simpa [hW0] using hbudget, fun h => (hn h).elim, fun _ => hW0.le,
      fun h => (h hW0).elim⟩

end
end Goldbach
