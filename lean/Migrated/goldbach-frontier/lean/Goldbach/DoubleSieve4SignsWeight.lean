import Goldbach.DoubleSieve4SignsThin

/-! # Double sieve 4, module M2s: the expanded weight, its size, validity of the label list

For `n` in either support with `srPhi Z n = 1`:
`ds4W τ plus X n = log x · (1 + A/10⁸ + sgn · 1024 (R + S))`, `A = Σ_l elig τ n l`.
Bounds, the prime case and the validity `ds4Valid (labels n)` of the label list. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

lemma phi_zero_or_one (z n : ℕ) : srPhi z n = 0 ∨ srPhi z n = 1 := by
  unfold srPhi
  split_ifs <;> simp

lemma phi_eq_zero_of_ne {z n : ℕ} (h : srPhi z n ≠ 1) : srPhi z n = 0 := by
  unfold srPhi at *
  split_ifs at h ⊢ <;> simp_all

lemma iv_sub {plus : Bool} {X n : ℕ} (hn : n ∈ dsIv plus X) : n ∈ Ioc (X / 4) X := by
  have h := mem_Ioc.mp hn
  have h1 : X / 4 ≤ dsLo plus X := by
    cases plus <;> simp only [dsLo, Bool.false_eq_true, if_false, if_true] <;> omega
  exact mem_Ioc.mpr ⟨by omega, iv_le_nat hn⟩

/-- The weight is supported on rough integers. -/
lemma support_rough {τ : DSTable} {plus : Bool} {X n : ℕ} (h : ds4W τ plus X n ≠ 0) :
    srPhi (sr2Z X ds4Theta) n = 1 := by
  by_contra hphi
  apply h
  unfold ds4W
  split_ifs
  · rw [phi_eq_zero_of_ne hphi]
    ring
  · rfl

/-- Expansion of the weight on a rough integer of the support. -/
lemma weight_expand {τ : DSTable} {plus : Bool} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv plus X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) :
    ds4W τ plus X n = Real.log (x X) *
      (1 + (((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ)) / 100000000 +
        sgn plus * (1024 * (rootCount X n : ℝ) + 1024 * (squareCount n : ℝ))) := by
  have hn1 : 1 < n := iv_pos (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hW : ds4W τ plus X n = Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
      ∑ d ∈ n.divisors, ds4Coeff τ plus X n d := if_pos hn
  have hz : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q := fun q hq => rough_prime_ge hrough hq
  rw [hrough, mul_one, coeff_sum_eq hn1 hz, elig_sum_eq hn0] at hW
  rw [hW]
  rfl

lemma weight_nonrough {τ : DSTable} {plus : Bool} {X n : ℕ}
    (hrough : ¬ srPhi (sr2Z X ds4Theta) n = 1) : ds4W τ plus X n = 0 := by
  have hphi : srPhi (sr2Z X ds4Theta) n = 0 := phi_eq_zero_of_ne hrough
  unfold ds4W
  split_ifs
  · rw [hphi]; ring
  · rfl

lemma weight_outside {τ : DSTable} {plus : Bool} {X n : ℕ} (hn : n ∉ dsIv plus X) :
    ds4W τ plus X n = 0 := if_neg hn

lemma A_abs_le {τ : DSTable} (hτ : ds4TableOK τ) {n : ℕ} (hk : n.primeFactors.card ≤ 7) :
    |((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ)| ≤ 500000000 * 127 := by
  have h := elig_sum_abs_le hτ n
  rw [primeList_length] at h
  have hpow : (2 : ℤ) ^ n.primeFactors.card ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) hk
  have h2 : |((primeList n).sublists.map (elig τ n)).sum| ≤ 500000000 * 127 := by
    calc _ ≤ 500000000 * (2 ^ n.primeFactors.card - 1) := h
      _ ≤ 500000000 * (2 ^ 7 - 1) := by linarith
      _ = 500000000 * 127 := by norm_num
  have h3 : (|((primeList n).sublists.map (elig τ n)).sum| : ℤ) ≤ 500000000 * 127 := h2
  rw [← Int.cast_abs]
  exact_mod_cast h3

lemma root_count_le_seven (X n : ℕ) (hk : n.primeFactors.card ≤ 7) (hn : n ≠ 0) :
    (rootCount X n : ℝ) ≤ 7 := by
  exact_mod_cast (rootCount_le X n hn).trans hk

lemma square_count_le_seven (n : ℕ) (hk : n.primeFactors.card ≤ 7) (hn : n ≠ 0) :
    (squareCount n : ℝ) ≤ 7 := by
  exact_mod_cast (squareCount_le n hn).trans hk

/-- Size of the physical weights (either polarity). -/
lemma weight_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (plus : Bool) {X n : ℕ} (hX : 16 ≤ X) :
    |ds4W τ plus X n| ≤ 16000 * Real.log (x X) := by
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  by_cases hn : n ∈ dsIv plus X
  · by_cases hrough : srPhi (sr2Z X ds4Theta) n = 1
    · have hn1 : 1 < n := iv_pos (by omega) hn
      have hn0 : n ≠ 0 := by omega
      have hk := omega_le_seven (by omega) (by omega) (iv_le hn) hrough
      rw [weight_expand hX hn hrough, abs_mul, abs_of_nonneg hlog, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hlog
      have hA := abs_le.mp (A_abs_le hτ hk)
      have hR := root_count_le_seven X n hk hn0
      have hS := square_count_le_seven n hk hn0
      have hR0 : (0 : ℝ) ≤ rootCount X n := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ squareCount n := Nat.cast_nonneg _
      have hsg : sgn plus = 1 ∨ sgn plus = -1 := by
        cases plus <;> simp [sgn]
      rw [abs_le]
      rcases hsg with hsg | hsg <;> rw [hsg] <;> constructor <;> nlinarith
    · rw [weight_nonrough hrough, abs_zero]
      positivity
  · rw [weight_outside hn, abs_zero]
    positivity

/-! ### Primes, prime powers, squares -/

lemma prime_root_zero {plus : Bool} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv plus X)
    (hp : n.Prime) : rootCount X n = 0 := by
  have hn0 : n ≠ 0 := hp.ne_zero
  have hpf : n.primeFactors = {n} := hp.primeFactors
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro d hd ⟨hdp, j, hjm, hjI⟩
  have hdn : d = n := by
    have := Nat.mem_primeFactors.mpr ⟨hdp, Nat.dvd_of_mem_divisors hd, hn0⟩
    rw [hpf] at this
    exact mem_singleton.mp this
  subst hdn
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hjI
  have hj2 := (mem_Icc.mp hjm).1
  have hsq : d ^ 2 ≤ d ^ j := Nat.pow_le_pow_right (by omega) hj2
  have h2 := (mem_Ioc.mp (iv_sub hn)).1
  have h3 : 4 ≤ X / 4 := by omega
  have h1 : X < 4 * (X / 4) + 4 := by omega
  have h4 : (X / 4 + 1) * (X / 4 + 1) ≤ d * d := Nat.mul_le_mul h2 h2
  have : X < d ^ 2 := by rw [pow_two]; nlinarith
  omega

lemma prime_square_zero {n : ℕ} (hp : n.Prime) : squareCount n = 0 := by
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

lemma one_pow_le_pow {n a b : ℕ} (hn : 0 < n) : 1 ^ a ≤ n ^ b := by
  rw [one_pow]
  exact Nat.one_le_pow _ _ hn

lemma not_pow_le_of_lt {n a b : ℕ} (hn : 1 < n) (hab : a < b) : ¬ n ^ b ≤ n ^ a :=
  Nat.not_le.mpr (Nat.pow_lt_pow_right hn hab)

lemma prime_A_zero (τ : DSTable) {n : ℕ} (hp : n.Prime) :
    ((primeList n).sublists.map (elig τ n)).sum = 0 := by
  have hpf : n.primeFactors = {n} := hp.primeFactors
  have hpl : primeList n = [n] := by rw [primeList, hpf, sort_singleton]
  have hnn : ¬ n ^ 641 ≤ n ^ 362 := not_pow_le_of_lt hp.one_lt (by norm_num : 362 < 641)
  have h1 : (1 : ℕ) ^ 641 ≤ n ^ 362 := one_pow_le_pow hp.pos
  rw [hpl]
  simp only [List.sublists_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    elig, List.prod_nil, List.prod_cons, mul_one, if_pos h1, if_neg hnn, ds4Num_nil, add_zero]

lemma not_square_of_squareCount {n p : ℕ} (hn : n ≠ 0) (hcount : squareCount n = 0)
    (hp : p ∈ n.primeFactors) (hm : 1 < n.factorization p) : 362 < 2 * (ds4Cell n p + 1) := by
  by_contra! hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr hm
  have hmem : p ^ 2 ∈ n.divisors.filter
      (fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362) := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, ?_⟩
    rw [Nat.sqrt_eq']
    exact ⟨hpr, rfl, hle⟩
  have := card_pos.mpr ⟨_, hmem⟩
  unfold squareCount at hcount
  omega

lemma prime_power_root {plus : Bool} {X n p : ℕ} (hn : n ∈ dsIv plus X)
    (hpn : n.primeFactors = {p}) (hnp : ¬ n.Prime) (hj : ∑ q ∈ n.primeFactors, n.factorization q ≤ 7) :
    0 < rootCount X n := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp (iv_sub hn)).1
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
  have hroot : dsRoot X p :=
    ⟨n.factorization p, mem_Icc.mpr ⟨hm2, hj⟩, by rw [hnpow]; exact iv_sub hn⟩
  apply card_pos.mpr
  exact ⟨p, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn0⟩,
    hpr, hroot⟩⟩

/-- The weight of a prime of the support. -/
lemma weight_prime {τ : DSTable} {plus : Bool} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv plus X)
    (hp : n.Prime) : ds4W τ plus X n = Real.log (x X) := by
  have hrough : srPhi (sr2Z X ds4Theta) n = 1 :=
    phi_eq_one_iff.mpr ⟨hp.pos, by simpa [hp.primeFactors] using z_le_of_mem hX hn⟩
  rw [weight_expand hX hn hrough, prime_A_zero τ hp, prime_root_zero hX hn hp,
    prime_square_zero hp]
  simp

/-! ### Validity of the label list -/

lemma validity {X n : ℕ} (hX : 16 ≤ X) (hn1 : 1 < n) (hnx : (n : ℝ) ≤ x X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) (hk : 1 < n.primeFactors.card)
    (hS : squareCount n = 0) : ds4Valid (labels n) := by
  have hn0 : n ≠ 0 := by omega
  have hj := factor_count_le (by omega) hnx hrough
  obtain ⟨hs1, hs2⟩ := cell_sums hn1 hk
  have hz : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q := fun q hq => rough_prime_ge hrough hq
  have hmapfst : (labels n).map Prod.fst = cellList n := by
    unfold labels cellList label
    rw [List.map_map]
    rfl
  have hsum1 : ((labels n).map fun e => e.1 * e.2).sum =
      ∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p := by
    unfold labels
    rw [List.map_map]
    exact sum_primeList n (fun p => ds4Cell n p * n.factorization p)
  have hsum2 : ((labels n).map Prod.snd).sum = ∑ p ∈ n.primeFactors, n.factorization p := by
    unfold labels
    rw [List.map_map]
    exact sum_primeList n (fun p => n.factorization p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmapfst]
    exact cellList_sorted hn1
  · unfold labels
    rw [List.length_map, primeList_length]
    omega
  · rw [hsum2]
    exact hj
  · intro e he
    unfold labels at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hp' := mem_primeList.mp hp
    refine ⟨cell_ge hn1 hnx (hz p hp'), ?_, fun hm => not_square_of_squareCount hn0 hS hp' hm⟩
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp')
  · rw [hsum1]
    exact hs1
  · rw [hsum1, hsum2]
    exact hs2

end Ds4Signs

end
end Goldbach
