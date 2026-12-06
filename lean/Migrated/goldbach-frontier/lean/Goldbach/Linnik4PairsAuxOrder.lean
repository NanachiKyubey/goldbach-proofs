import Goldbach.Linnik4Defs
import Goldbach.LinnikPairsAuxOrder

/-!
# Module 4P · parity-split order sums

* `sigma_odd_bound`: `27/50 ≤ σ_odd` from the six terms `d = 1, 7, 23, 31, 47, 127`;
* `sigma_split`: `σ = 2 τ + σ_odd`, `τ = Σ_{3 ∤ d} h(d) / lcm(2, o_d)` (from `h(3d) = h(d)` and
  `o_{3d} = lcm(2, o_d)`);
* `localMass_three_mul`, `shiftFactor3_eq`: `localMass (3h) = 2 localMass3 h = 2 shiftFactor3 h`;
* `same_order_average`, `mix_order_average`: the two parity-restricted order averages,
  `≤ ℓ² τ` and `≤ ℓ² σ_odd`.
-/

namespace Goldbach

open Finset Linnik Linnik4 LinnikPairs
open scoped Classical

noncomputable section

namespace Linnik4Pairs

lemma not_three_coprime' {q : ℕ} (h : ¬ 3 ∣ q) : q.Coprime 3 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm

/-! ## Orders -/

lemma ord_pos' {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁]
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have h := orderOf_pos u
  rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_two] at h

lemma ord_dvd_iff {d : ℕ} (hd : Odd d) (k : ℕ) : ord d ∣ k ↔ d ∣ 2 ^ k - 1 := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁, orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' Nat.one_le_two_pow,
    Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_two, Nat.cast_one]

lemma ord_three : ord 3 = 2 := by
  rw [ord, if_neg (by decide)]
  exact orderOf_eq_prime (by decide) (by decide)

lemma ord_three_mul {d : ℕ} (hd : Odd d) (h3 : ¬ 3 ∣ d) : ord (3 * d) = Nat.lcm 2 (ord d) := by
  have hodd : Odd (3 * d) := Nat.odd_mul.mpr ⟨by decide, hd⟩
  have hc : Nat.Coprime 3 d := (not_three_coprime' h3).symm
  have key (k : ℕ) : ord (3 * d) ∣ k ↔ Nat.lcm 2 (ord d) ∣ k := by
    have h3' := ord_dvd_iff (d := 3) (by decide) k
    rw [ord_three] at h3'
    rw [ord_dvd_iff hodd, Nat.lcm_dvd_iff, h3', ord_dvd_iff hd]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

lemma lcm_two_of_odd {o : ℕ} (h : Odd o) : Nat.lcm 2 o = 2 * o :=
  Nat.Coprime.lcm_eq_mul (Nat.coprime_two_left.mpr h)

lemma lcm_two_of_even {o : ℕ} (h : Even o) : Nat.lcm 2 o = o := by
  rw [Nat.lcm, Nat.gcd_eq_left (even_iff_two_dvd.mp h)]
  omega

/-! ## Weights at `3d` -/

lemma eligible_three_mul {d : ℕ} (h3 : ¬ 3 ∣ d) : eligible (3 * d) ↔ eligible d := by
  unfold eligible
  rw [Nat.odd_mul, Nat.squarefree_mul_iff]
  have hc : Nat.Coprime 3 d := (not_three_coprime' h3).symm
  have hs : Squarefree 3 := Nat.prime_three.squarefree
  constructor
  · rintro ⟨⟨_, ho⟩, _, _, hs'⟩; exact ⟨ho, hs'⟩
  · rintro ⟨ho, hs'⟩; exact ⟨⟨by decide, ho⟩, hc, hs, hs'⟩

lemma hWeight_three_mul {d : ℕ} (h3 : ¬ 3 ∣ d) : hWeight (3 * d) = hWeight d := by
  unfold hWeight
  rw [show (eligible (3 * d) ↔ eligible d) from eligible_three_mul h3]
  split_ifs with he
  · have hd0 : d ≠ 0 := by rintro rfl; exact h3 (dvd_zero 3)
    rw [Nat.primeFactors_mul (by norm_num) hd0, Nat.prime_three.primeFactors,
      show ({3} : Finset ℕ) ∪ d.primeFactors = insert 3 d.primeFactors from rfl,
      prod_insert (fun h => h3 (Nat.dvd_of_mem_primeFactors h))]
    norm_num
  · rfl

lemma hWeight_three_mul_of_dvd {d : ℕ} (h3 : 3 ∣ d) : hWeight (3 * d) = 0 := by
  unfold hWeight
  rw [if_neg]
  rintro ⟨-, hs⟩
  rw [Nat.squarefree_mul_iff] at hs
  exact Nat.prime_three.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hs.1 h3)

/-! ## The six terms of `σ_odd` -/

def oddTerm (d : ℕ) : ℝ :=
  if eligible d ∧ ¬ 3 ∣ d ∧ Odd (ord d) then hWeight d / (2 * (ord d : ℝ)) else 0

lemma sigmaOdd_eq : sigmaOdd = ∑' d, oddTerm d := rfl

lemma oddTerm_nonneg (d : ℕ) : 0 ≤ oddTerm d := by
  unfold oddTerm
  split_ifs
  · exact div_nonneg (hWeight_nonneg d) (by positivity)
  · exact le_rfl

lemma oddTerm_le (d : ℕ) : oddTerm d ≤ orderTerm d := by
  unfold oddTerm orderTerm
  split_ifs with h
  · have ho : (0 : ℝ) < ord d := Nat.cast_pos.mpr (ord_pos' h.1.1)
    exact div_le_div_of_nonneg_left (hWeight_nonneg d) ho (by linarith)
  · exact orderTerm_nonneg d

lemma summable_oddTerm (hs : Summable orderTerm) : Summable oddTerm :=
  Summable.of_nonneg_of_le oddTerm_nonneg oddTerm_le hs

lemma oddTerm_prime {p o : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (ho : orderOf (2 : ZMod p) = o) (hoo : Odd o) :
    oddTerm p = 1 / ((p : ℝ) - 2) / (2 * o) := by
  have hord : ord p = o := by rw [ord, if_neg hp.one_lt.ne', ho]
  have hel : eligible p := ⟨hp.odd_of_ne_two h2, hp.squarefree⟩
  have hn3 : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  rw [oddTerm, if_pos ⟨hel, hn3, hord ▸ hoo⟩, hord, hWeight, if_pos hel, hp.primeFactors,
    prod_singleton]

lemma oddTerm_one : oddTerm 1 = 1 / 2 := by
  have hel : eligible 1 := ⟨odd_one, squarefree_one⟩
  rw [oddTerm, if_pos ⟨hel, by decide, by simp [ord]⟩, hWeight, if_pos hel]
  simp [ord]

theorem sigma_odd_bound (hsum : lk_order_sum) : lk4_sigma_odd := by
  have h7 : oddTerm 7 = 1 / 30 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [oddTerm_prime (o := 3) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h23 : oddTerm 23 = 1 / 462 := by
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 11) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h31 : oddTerm 31 = 1 / 290 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 5) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h47 : oddTerm 47 = 1 / 2070 := by
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 23) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h127 : oddTerm 127 = 1 / 1750 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 7) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have hle := (summable_oddTerm hsum.1).sum_le_tsum ({1, 7, 23, 31, 47, 127} : Finset ℕ)
    (fun d _ => oddTerm_nonneg d)
  rw [← sigmaOdd_eq] at hle
  refine le_trans ?_ hle
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, oddTerm_one, h7, h23, h31,
    h47, h127]
  norm_num

/-! ## `σ = 2 τ + σ_odd` -/

def tauTerm (d : ℕ) : ℝ :=
  if eligible d ∧ ¬ 3 ∣ d then hWeight d / (Nat.lcm 2 (ord d) : ℝ) else 0

lemma tauTerm_nonneg (d : ℕ) : 0 ≤ tauTerm d := by
  unfold tauTerm
  split_ifs
  · exact div_nonneg (hWeight_nonneg d) (Nat.cast_nonneg _)
  · exact le_rfl

lemma orderTerm_three_mul (d : ℕ) : orderTerm (3 * d) = tauTerm d := by
  unfold orderTerm tauTerm
  by_cases h3 : 3 ∣ d
  · rw [hWeight_three_mul_of_dvd h3, if_neg (fun h => h.2 h3), zero_div]
  by_cases he : eligible d
  · rw [if_pos ⟨he, h3⟩, hWeight_three_mul h3, ord_three_mul he.1 h3]
  · rw [if_neg (fun h => he h.1), hWeight, if_neg (by rwa [eligible_three_mul h3]), zero_div]

lemma orderTerm_not_three {d : ℕ} (h3 : ¬ 3 ∣ d) : orderTerm d = tauTerm d + oddTerm d := by
  unfold orderTerm tauTerm oddTerm
  by_cases he : eligible d
  · have ho := ord_pos' he.1
    have hoR : (0 : ℝ) < ord d := Nat.cast_pos.mpr ho
    rcases Nat.even_or_odd (ord d) with hev | hodd
    · rw [if_pos ⟨he, h3⟩, if_neg (fun h => (Nat.not_odd_iff_even.mpr hev) h.2.2),
        lcm_two_of_even hev, add_zero]
    · rw [if_pos ⟨he, h3⟩, if_pos ⟨he, h3, hodd⟩, lcm_two_of_odd hodd]
      push_cast
      field_simp
      ring
  · simp [hWeight, he]

lemma summable_tauTerm (hs : Summable orderTerm) : Summable tauTerm := by
  have h := hs.comp_injective (mul_right_injective₀ (show (3 : ℕ) ≠ 0 by norm_num))
  exact h.congr fun d => orderTerm_three_mul d

theorem sigma_split (hs : Summable orderTerm) : sigma = 2 * (∑' d, tauTerm d) + sigmaOdd := by
  let A : ℕ → ℝ := fun d => if 3 ∣ d then orderTerm d else 0
  let B : ℕ → ℝ := fun d => if 3 ∣ d then 0 else orderTerm d
  have hAB : ∀ d, orderTerm d = A d + B d := fun d => by
    simp only [A, B]; split_ifs <;> simp
  have hA : Summable A := Summable.of_nonneg_of_le (fun d => by
      simp only [A]; split_ifs <;> simp [orderTerm_nonneg])
    (fun d => by simp only [A]; split_ifs <;> simp [orderTerm_nonneg]) hs
  have hB : Summable B := Summable.of_nonneg_of_le (fun d => by
      simp only [B]; split_ifs <;> simp [orderTerm_nonneg])
    (fun d => by simp only [B]; split_ifs <;> simp [orderTerm_nonneg]) hs
  have hAtau : ∑' d, A d = ∑' d, tauTerm d := by
    have hinj : Function.Injective (fun d : ℕ => 3 * d) :=
      mul_right_injective₀ (show (3 : ℕ) ≠ 0 by norm_num)
    rw [← hinj.tsum_eq (f := A)]
    · exact tsum_congr fun d => by
        simp only [A, if_pos (dvd_mul_right 3 d), orderTerm_three_mul]
    · intro d hd
      simp only [Function.mem_support, A] at hd
      split_ifs at hd with h
      · obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩
      · exact absurd rfl hd
  have hBsplit : ∀ d, B d = tauTerm d + oddTerm d := fun d => by
    simp only [B]
    split_ifs with h
    · unfold tauTerm oddTerm
      rw [if_neg (fun h' => h'.2 h), if_neg (fun h' => h'.2.1 h), add_zero]
    · exact orderTerm_not_three h
  have hBt : ∑' d, B d = ∑' d, tauTerm d + sigmaOdd := by
    rw [tsum_congr hBsplit, (summable_tauTerm hs).tsum_add (summable_oddTerm hs), sigmaOdd_eq]
  unfold sigma
  rw [tsum_congr hAB, hA.tsum_add hB, hAtau, hBt]
  ring

/-! ## Local masses at `3h` -/

lemma localMass3_nonneg (n : ℕ) : 0 ≤ localMass3 n :=
  sum_nonneg fun _ _ => hWeight_nonneg _

lemma localMass_three_mul {h : ℕ} (hh : h ≠ 0) : localMass (3 * h) = 2 * localMass3 h := by
  unfold localMass localMass3
  rw [← sum_filter_add_sum_filter_not (3 * h).divisors (fun d => 3 ∣ d)]
  have h1 : (3 * h).divisors.filter (fun d => ¬ 3 ∣ d) = h.divisors.filter (fun d => ¬ 3 ∣ d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, h3⟩
      exact ⟨⟨(not_three_coprime' h3).dvd_mul_left.mp hd, hh⟩, h3⟩
    · rintro ⟨⟨hd, _⟩, h3⟩
      exact ⟨⟨hd.mul_left 3, by omega⟩, h3⟩
  have h2 : (3 * h).divisors.filter (fun d => 3 ∣ d) = h.divisors.image (fun d => 3 * d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, hh⟩, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 3 hk, by omega⟩, dvd_mul_right 3 k⟩
  rw [h1, h2, sum_image (fun x _ y _ hxy => by omega),
    ← sum_filter_add_sum_filter_not h.divisors (fun d => 3 ∣ d)]
  rw [sum_eq_zero (fun d hd => hWeight_three_mul_of_dvd (mem_filter.mp hd).2), zero_add,
    sum_congr rfl (fun d hd => hWeight_three_mul (mem_filter.mp hd).2)]
  ring

lemma shiftFactor_three_mul {h : ℕ} (hh : h ≠ 0) : shiftFactor (3 * h) = 2 * shiftFactor3 h := by
  unfold shiftFactor shiftFactor3
  rw [Nat.primeFactors_mul (by norm_num) hh, Nat.prime_three.primeFactors,
    show ({3} : Finset ℕ) ∪ h.primeFactors = insert 3 h.primeFactors from rfl,
    filter_insert, if_pos (by norm_num)]
  have hset : insert 3 (h.primeFactors.filter (fun p => 2 < p)) =
      insert 3 (h.primeFactors.filter (fun p => 3 < p)) := by
    ext p
    simp only [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hp, h2⟩)
      · exact Or.inl rfl
      · by_cases hp3 : p = 3
        · exact Or.inl hp3
        · exact Or.inr ⟨hp, by omega⟩
    · rintro (rfl | ⟨hp, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, by omega⟩
  rw [hset, prod_insert (by simp)]
  norm_num

lemma shiftFactor3_eq (harith : lk_arithmetic) {h : ℕ} (hh : 0 < h) (he : Even h) :
    shiftFactor3 h = localMass3 h := by
  have h3 : 0 < 3 * h := by omega
  have he3 : Even (3 * h) := he.mul_left 3
  have := harith.1 (3 * h) h3 he3
  rw [localMass_three_mul hh.ne', shiftFactor_three_mul hh.ne'] at this
  linarith

/-! ## Parity-restricted order averages -/

lemma dvd_dist_two_pow' {d : ℕ} (hd : Odd d) (ν μ : ℕ) :
    d ∣ Nat.dist (2^ν) (2^μ) ↔ ord d ∣ Nat.dist ν μ := by
  wlog h : μ ≤ ν
  · rw [Nat.dist_comm (2^ν) (2^μ), Nat.dist_comm ν μ]
    exact this hd μ ν (by omega)
  have hle : (2 : ℕ)^μ ≤ 2^ν := Nat.pow_le_pow_right (by decide) h
  rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right hle, ord_dvd_iff hd]
  have hpow : (2 : ℕ)^ν - 2^μ = 2^μ * (2^(ν - μ) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]
  exact (Nat.Coprime.pow_right μ (Nat.coprime_two_right.mpr hd)).dvd_mul_left

lemma odd_dist_iff (ν μ : ℕ) : Odd (Nat.dist ν μ) ↔ ν % 2 ≠ μ % 2 := by
  rw [Nat.odd_iff]
  unfold Nat.dist
  omega

private lemma order_row_card' (l ν o : ℕ) (hν : ν ∈ Icc 1 l) (ho : 0 < o) :
    (((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)).card ≤ (l - 1) / o := by
  let A := ((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)
  change A.card ≤ _
  rw [← card_filter_add_card_filter_not (s := A) (fun μ => μ < ν)]
  have hν' := mem_Icc.mp hν
  have h₁ : (A.filter (fun μ => μ < ν)).card ≤ (ν - 1) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => ν - μ) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hlt⟩ := mem_filter.mp hm
      have hm₁ := (mem_Icc.mp (mem_of_mem_erase (mem_filter.mp hmA).1)).1
      have hdvd := (mem_filter.mp hmA).2
      rw [Nat.dist_eq_sub_of_le_right hlt.le] at hdvd
      change ν - m ∈ (range (ν - 1).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt hlt, hdvd⟩
    · intro m hm k hk he
      have hmlt := (mem_filter.mp hm).2
      have hklt := (mem_filter.mp hk).2
      change ν - m = ν - k at he
      omega
  have h₂ : (A.filter (fun μ => ¬μ < ν)).card ≤ (l - ν) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => μ - ν) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hle⟩ := mem_filter.mp hm
      have hle' : ν ≤ m := by omega
      obtain ⟨hmS, hdvd⟩ := mem_filter.mp hmA
      obtain ⟨hne, hmI⟩ := mem_erase.mp hmS
      have hm₂ := (mem_Icc.mp hmI).2
      rw [Nat.dist_eq_sub_of_le hle'] at hdvd
      change m - ν ∈ (range (l - ν).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle' hne.symm), hdvd⟩
    · intro m hm k hk he
      have hm' := (mem_filter.mp hm).2
      have hk' := (mem_filter.mp hk).2
      change m - ν = k - ν at he
      omega
  refine (add_le_add h₁ h₂).trans ?_
  apply (Nat.le_div_iff_mul_le ho).2
  rw [add_mul]
  have h₃ := Nat.div_mul_le_self (ν - 1) o
  have h₄ := Nat.div_mul_le_self (l - ν) o
  omega

/-- Same parity: the pairs `ν ≠ μ` with `d ∣ 2^ν - 2^μ` are those with `lcm(2, o_d) ∣ ν - μ`. -/
private lemma same_row_bound (l ν d : ℕ) (hν : ν ∈ Icc 1 l) :
    (∑ μ ∈ (Icc 1 l).erase ν,
      if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0)
      ≤ (l : ℝ) * tauTerm d := by
  by_cases hd : eligible d ∧ ¬ 3 ∣ d
  · have hpos : 0 < Nat.lcm 2 (ord d) := Nat.lcm_pos (by norm_num) (ord_pos' hd.1.1)
    have hiff : ∀ μ, (ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d) ↔
        Nat.lcm 2 (ord d) ∣ Nat.dist ν μ := by
      intro μ
      rw [dvd_dist_two_pow' hd.1.1, Nat.lcm_dvd_iff, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
        odd_dist_iff]
      tauto
    simp only [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := order_row_card' l ν (Nat.lcm 2 (ord d)) hν hpos
    have hcast : ((((Icc 1 l).erase ν).filter
        (fun μ => Nat.lcm 2 (ord d) ∣ Nat.dist ν μ)).card : ℝ) ≤
        (l : ℝ) / (Nat.lcm 2 (ord d) : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hpos)).2
      exact_mod_cast ((Nat.le_div_iff_mul_le hpos).mp hcard).trans (Nat.sub_le l 1)
    calc
      _ ≤ ((l : ℝ) / Nat.lcm 2 (ord d)) * hWeight d :=
        mul_le_mul_of_nonneg_right hcast (hWeight_nonneg d)
      _ = _ := by unfold tauTerm; rw [if_pos hd]; ring
  · have h0 : ∀ μ, (if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = 0 := by
      intro μ
      split_ifs with h
      · simp only [hWeight, if_neg (fun he => hd ⟨he, h.2.2⟩)]
      · rfl
    simp only [h0, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (tauTerm_nonneg d)

/-- `Σ_{j < J} (l - (2j+1) o) = J l - J² o`. -/
private lemma odd_sum_closed (l o : ℝ) (J : ℕ) :
    ∑ j ∈ range J, (l - (2 * j + 1) * o) = J * l - (J : ℝ)^2 * o := by
  induction J with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The positive parts of a nonincreasing sequence form an initial segment. -/
private lemma pos_part_initial (t : ℕ → ℝ) (ht : ∀ i j, i ≤ j → t j ≤ t i) (n : ℕ) :
    ∃ J ≤ n, (∑ j ∈ range n, max (t j) 0 = ∑ j ∈ range J, t j) ∧ (J < n → t J ≤ 0) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, fun h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨J, hJ, hsum, hlt⟩ := ih
    rw [sum_range_succ, hsum]
    rcases lt_or_eq_of_le hJ with hJn | rfl
    · have hn : t n ≤ 0 := (ht J n hJn.le).trans (hlt hJn)
      exact ⟨J, by omega, by rw [max_eq_right hn, add_zero], fun _ => hlt hJn⟩
    · by_cases hn : 0 < t J
      · exact ⟨J + 1, le_rfl, by rw [max_eq_left hn.le, sum_range_succ],
          fun h => absurd h (by omega)⟩
      · push Not at hn
        exact ⟨J, by omega, by rw [max_eq_right hn, add_zero], fun _ => hn⟩

/-- `4 o Σ_{j < n} (l - (2j+1) o)⁺ ≤ l²`. -/
private lemma odd_multiple_sum (l o : ℕ) (ho : 0 < o) (n : ℕ) :
    4 * (o : ℝ) * ∑ j ∈ range n, ((l - (2 * j + 1) * o : ℕ) : ℝ) ≤ (l : ℝ)^2 := by
  have hcast : ∀ j : ℕ, ((l - (2 * j + 1) * o : ℕ) : ℝ) =
      max ((l : ℝ) - (2 * j + 1) * o) 0 := by
    intro j
    rcases le_total ((2 * j + 1) * o) l with h | h
    · rw [Nat.cast_sub h, max_eq_left (by push_cast; exact_mod_cast (sub_nonneg.mpr
        (by exact_mod_cast h : (((2 * j + 1) * o : ℕ) : ℝ) ≤ l)))]
      push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, max_eq_right]
      · simp
      · have : (l : ℝ) ≤ (((2 * j + 1) * o : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
  simp only [hcast]
  obtain ⟨J, -, hsum, -⟩ := pos_part_initial (fun j => (l : ℝ) - (2 * j + 1) * o)
    (fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hoR : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      nlinarith) n
  rw [hsum, odd_sum_closed]
  nlinarith [sq_nonneg ((l : ℝ) - 2 * J * o)]

/-- Number of ordered pairs at distance `m ≥ 1` in `[1, l]`. -/
private lemma dist_pairs (l m : ℕ) (hm : 1 ≤ m) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, if Nat.dist ν μ = m then (1 : ℝ) else 0) ≤
      2 * ((l - m : ℕ) : ℝ) := by
  have hrow : ∀ ν ∈ Icc 1 l, (∑ μ ∈ Icc 1 l, if Nat.dist ν μ = m then (1 : ℝ) else 0) ≤
      (if m < ν then 1 else 0) + (if ν + m ≤ l then 1 else 0) := by
    intro ν _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Icc 1 l).filter (fun μ => Nat.dist ν μ = m) ⊆
        (if m < ν then {ν - m} else ∅) ∪ (if ν + m ≤ l then {ν + m} else ∅) := by
      intro μ hμ
      obtain ⟨hμI, hd⟩ := mem_filter.mp hμ
      have hμI' := mem_Icc.mp hμI
      unfold Nat.dist at hd
      rw [mem_union]
      rcases le_total μ ν with h | h
      · left
        rw [if_pos (by omega)]
        exact mem_singleton.mpr (by omega)
      · right
        rw [if_pos (by omega)]
        exact mem_singleton.mpr (by omega)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc' : (((Icc 1 l).filter (fun μ => Nat.dist ν μ = m)).card : ℝ) ≤
        (((if m < ν then {ν - m} else ∅ : Finset ℕ)).card : ℝ) +
          (((if ν + m ≤ l then {ν + m} else ∅ : Finset ℕ)).card : ℝ) := by exact_mod_cast hc
    refine hc'.trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_one]
  have h1 : (Icc 1 l).filter (fun ν => m < ν) = Icc (m + 1) l := by
    ext ν; simp only [mem_filter, mem_Icc]; omega
  have h2 : (Icc 1 l).filter (fun ν => ν + m ≤ l) = Icc 1 (l - m) := by
    ext ν; simp only [mem_filter, mem_Icc]; omega
  rw [h1, h2, Nat.card_Icc, Nat.card_Icc]
  have e1 : l + 1 - (m + 1) = l - m := by omega
  have e2 : l - m + 1 - 1 = l - m := by omega
  rw [e1, e2]
  ring_nf
  exact le_rfl

/-- Mixed parity: at most `l² / (2 o)` ordered pairs have `o ∣ ν - μ` with `ν - μ` odd. -/
private lemma mix_pairs (l o : ℕ) (ho : 0 < o) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) * (2 * o) ≤ (l : ℝ)^2 := by
  have hpt : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l,
      (if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) ≤
        ∑ j ∈ range l, if Nat.dist ν μ = (2 * j + 1) * o then 1 else 0 := by
    intro ν hν μ hμ
    split_ifs with h
    · obtain ⟨⟨k, hk⟩, hodd⟩ := h
      have hko : Odd k := by
        rw [hk] at hodd; exact (Nat.odd_mul.mp hodd).2
      obtain ⟨j, rfl⟩ := hko
      have hlt : Nat.dist ν μ < l := by
        have := mem_Icc.mp hν; have := mem_Icc.mp hμ; unfold Nat.dist; omega
      have hj : j ∈ range l := by
        rw [mem_range]
        have : 2 * j + 1 ≤ o * (2 * j + 1) := Nat.le_mul_of_pos_left _ ho
        omega
      rw [← sum_filter]
      have hmem : j ∈ (range l).filter (fun i => Nat.dist ν μ = (2 * i + 1) * o) :=
        mem_filter.mpr ⟨hj, by rw [hk]; ring⟩
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_pos.mpr ⟨j, hmem⟩
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hb : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) ≤
      ∑ j ∈ range l, 2 * ((l - (2 * j + 1) * o : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, ∑ j ∈ range l,
          (if Nat.dist ν μ = (2 * j + 1) * o then (1 : ℝ) else 0) :=
        sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hpt ν hν μ hμ
      _ = ∑ j ∈ range l, ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
          (if Nat.dist ν μ = (2 * j + 1) * o then (1 : ℝ) else 0) := by
        rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
      _ ≤ _ := sum_le_sum fun j _ => dist_pairs l _ (by nlinarith)
  have hoR : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have := odd_multiple_sum l o ho l
  rw [← mul_sum] at hb
  nlinarith

private lemma mix_d_bound (l d : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0)
      ≤ (l : ℝ)^2 * oddTerm d := by
  by_cases hd : eligible d ∧ ¬ 3 ∣ d
  · have hpos := ord_pos' hd.1.1
    have hiff : ∀ ν μ, (ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d) ↔
        (ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ)) := by
      intro ν μ
      rw [dvd_dist_two_pow' hd.1.1, odd_dist_iff]
      tauto
    have hrw : ∀ ν μ, (if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = hWeight d * (if ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then 1 else 0) := by
      intro ν μ
      rw [if_congr (hiff ν μ) rfl rfl]
      split_ifs <;> simp
    simp only [hrw, ← mul_sum]
    rcases Nat.even_or_odd (ord d) with hev | hodd
    · have h0 : ∀ ν μ, (if ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) = 0 :=
        fun ν μ => if_neg fun h => (Nat.not_odd_iff_even.mpr
          ((even_iff_two_dvd.mp hev).trans h.1 |> even_iff_two_dvd.mpr)) h.2
      simp only [h0, sum_const_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (oddTerm_nonneg d)
    · have hm := mix_pairs l (ord d) hpos
      have hoR : (0 : ℝ) < ord d := Nat.cast_pos.mpr hpos
      rw [oddTerm, if_pos ⟨hd.1, hd.2, hodd⟩]
      have hS := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ord d)).mpr hm
      calc
        _ ≤ hWeight d * ((l : ℝ)^2 / (2 * ord d)) :=
          mul_le_mul_of_nonneg_left hS (hWeight_nonneg d)
        _ = _ := by ring
  · have h0 : ∀ ν μ, (if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = 0 := by
      intro ν μ
      split_ifs with h
      · simp only [hWeight, if_neg (fun he => hd ⟨he, h.2.2⟩)]
      · rfl
    simp only [h0, sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (oddTerm_nonneg d)

/-- `localMass3 h` as a sum over `d ≤ 2^l`. -/
private lemma localMass3_as_sum {l h : ℕ} (hp : 0 < h) (hb : h ≤ 2^l) :
    localMass3 h = ∑ d ∈ Icc 1 (2^l), if d ∣ h ∧ ¬ 3 ∣ d then hWeight d else 0 := by
  rw [localMass3, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, h3⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans hb⟩, hd, h3⟩
  · rintro ⟨_, hd, h3⟩
    exact ⟨⟨hd, hp.ne'⟩, h3⟩

theorem same_order_average (hsum : lk_order_sum) (l : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
      if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0) ≤
      (l : ℝ)^2 * ∑' d, tauTerm d := by
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  calc
    _ = ∑ ν ∈ S, ∑ μ ∈ S.erase ν, ∑ d ∈ B,
        if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      have hp : 0 < Nat.dist (2^ν) (2^μ) := dist_two_pow_pos hne.symm
      have hb : Nat.dist (2^ν) (2^μ) ≤ 2^l := dist_two_pow_le (mem_Icc.mp hν).2
        (mem_Icc.mp (mem_of_mem_erase hμ)).2
      split_ifs with hpar
      · rw [localMass3_as_sum hp hb]
        exact sum_congr rfl fun d _ => by simp only [hpar, true_and]
      · exact (sum_eq_zero fun d _ => if_neg fun h => hpar h.1).symm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S.erase ν,
        if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
    _ ≤ ∑ d ∈ B, ∑ _ν ∈ S, (l : ℝ) * tauTerm d :=
      sum_le_sum fun d _ => sum_le_sum fun ν hν => same_row_bound l ν d hν
    _ = (l : ℝ)^2 * ∑ d ∈ B, tauTerm d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp [S, Nat.card_Icc, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_tauTerm hsum.1).sum_le_tsum B (fun d _ => tauTerm_nonneg d)) (sq_nonneg _)

theorem mix_order_average (hsum : lk_order_sum) (l : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0) ≤
      (l : ℝ)^2 * sigmaOdd := by
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  calc
    _ = ∑ ν ∈ S, ∑ μ ∈ S, ∑ d ∈ B,
        if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      split_ifs with hpar
      · have hne : ν ≠ μ := fun h => hpar (h ▸ rfl)
        have hp : 0 < Nat.dist (2^ν) (2^μ) := dist_two_pow_pos hne
        have hb : Nat.dist (2^ν) (2^μ) ≤ 2^l :=
          dist_two_pow_le (mem_Icc.mp hν).2 (mem_Icc.mp hμ).2
        rw [localMass3_as_sum hp hb]
        exact sum_congr rfl fun d _ => by simp only [hpar, ne_eq, not_false_eq_true, true_and]
      · exact (sum_eq_zero fun d _ => if_neg fun h => h.1 (by simpa using hpar)).symm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S,
        if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
    _ ≤ ∑ d ∈ B, (l : ℝ)^2 * oddTerm d := sum_le_sum fun d _ => mix_d_bound l d
    _ = (l : ℝ)^2 * ∑ d ∈ B, oddTerm d := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_oddTerm hsum.1).sum_le_tsum B (fun d _ => oddTerm_nonneg d)) (sq_nonneg _)

end Linnik4Pairs
end
end Goldbach
