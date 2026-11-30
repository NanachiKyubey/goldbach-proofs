import Mathlib

/-!
# A positive log-square window density of weighted Goldbach pairs for `x ≤ 10^6`

The statement asks for a constant `c > 0` such that for every real `x ∈ [2, 10^6]` the window
`(⌊x⌋, ⌊x + 123 (log x)^2⌋]` carries a total weighted Goldbach mass `Σ_n x1 n` of at least
`2 c (log x)^2`, where `x1 n = (1/n) Σ_{p + q = n} log p · log q` over odd primes `p, q`.

Since the range is finite and the window is long (`⌊123 (log 2)^2⌋ = 59` at the bottom), it is
enough to exhibit **one** Goldbach pair `n = p + 3` per window with `p` prime: then
`Σ ≥ log p · log 3 / n ≥ (log 3)^2 / 1.03 · 10^6`, which dominates `2 c (log x)^2` for `c = 10^{-12}`
because `(log 10^6)^2 < 193`.

Certificate.  A chain of 57 primes `p_1 = 3 < p_2 < … < p_57 = 1000507` is given explicitly, with
`p_{i+1} - p_i ≤ 59 k_i^2` and `2^{k_i} ≤ p_i + 3` (pure integer facts, checked by kernel `rfl` on
shallow `Bool` loops).  Because `123 (log x)^2 ≥ 59 k^2` whenever `2^k ≤ x` (from
`log 2 > 0.6931471803` and `123 · 0.6931471803^2 > 59`), each window of length `⌊123 (log a)^2⌋`
at an integer `a ≥ 6` contains `q + 3` for the chain prime `q` just above `a - 3` (take the
largest chain prime `p ≤ a - 3` and its successor `q`); for `a ≤ 5` the pair `3 + 3` does it.
Primality of the chain is certified by the kernel-cheap test `noSmallDiv` (no divisor `d` with
`2 ≤ d ≤ 1000` and `d < p`, using GMP-backed `Nat.mod`), which suffices below `1001^2`.

Quantifiers: the constant is explicit (`10^{-12}`), the statement is uniform in the real `x` on
the whole closed interval `[2, 10^6]`, and no hypothesis (RH or otherwise) is used.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task2e6dd612fdda65b7d972db86_aux

def chainL : List ℕ := [3, 239, 3121, 10259, 20219, 31771, 43331, 56599, 69859, 84961, 100057, 115153, 130253, 145349, 162391, 179441, 196477, 213523, 230567, 247613, 264659, 283771, 302873, 321983, 341087, 360197, 379307, 398423, 417523, 436627, 455737, 474847, 493939, 513053, 532163, 553457, 574741, 596027, 617311, 638587, 659881, 681179, 702469, 723761, 745051, 766333, 787621, 808919, 830191, 851471, 872761, 894059, 915353, 936647, 957937, 979229, 1000507]

def triL : List (ℕ × ℕ × ℕ) := [(3, 2, 239), (239, 7, 3121), (3121, 11, 10259), (10259, 13, 20219), (20219, 14, 31771), (31771, 14, 43331), (43331, 15, 56599), (56599, 15, 69859), (69859, 16, 84961), (84961, 16, 100057), (100057, 16, 115153), (115153, 16, 130253), (130253, 16, 145349), (145349, 17, 162391), (162391, 17, 179441), (179441, 17, 196477), (196477, 17, 213523), (213523, 17, 230567), (230567, 17, 247613), (247613, 17, 264659), (264659, 18, 283771), (283771, 18, 302873), (302873, 18, 321983), (321983, 18, 341087), (341087, 18, 360197), (360197, 18, 379307), (379307, 18, 398423), (398423, 18, 417523), (417523, 18, 436627), (436627, 18, 455737), (455737, 18, 474847), (474847, 18, 493939), (493939, 18, 513053), (513053, 18, 532163), (532163, 19, 553457), (553457, 19, 574741), (574741, 19, 596027), (596027, 19, 617311), (617311, 19, 638587), (638587, 19, 659881), (659881, 19, 681179), (681179, 19, 702469), (702469, 19, 723761), (723761, 19, 745051), (745051, 19, 766333), (766333, 19, 787621), (787621, 19, 808919), (808919, 19, 830191), (830191, 19, 851471), (851471, 19, 872761), (872761, 19, 894059), (894059, 19, 915353), (915353, 19, 936647), (936647, 19, 957937), (957937, 19, 979229), (979229, 19, 1000507)]

/-- One shallow block of the primality test: no divisor in `[lo, lo + 49]` below `p`. -/
def blk (p lo : ℕ) : Bool :=
  (List.range 50).all (fun i => decide (p ≤ lo + i) || p % (lo + i) != 0)

/-- Cheap primality certificate: no divisor `d ∈ [2, 1001]` with `d < p`. -/
def noSmallDiv (p : ℕ) : Bool := (List.range 20).all (fun j => blk p (2 + 50 * j))

lemma blk_spec {p lo : ℕ} (h : blk p lo = true) {i : ℕ} (hi : i < 50) (hlt : lo + i < p) :
    p % (lo + i) ≠ 0 := by
  have hall : ∀ j ∈ List.range 50, (decide (p ≤ lo + j) || p % (lo + j) != 0) = true := by
    simpa [blk] using List.all_eq_true.mp h
  have h1 := hall i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [decide_eq_true_eq] at h1; omega
  · simpa using h1

lemma blk_cover {p : ℕ} (h : noSmallDiv p = true) {j i : ℕ} (hj : j < 20) (hi : i < 50)
    (hlt : 2 + 50 * j + i < p) : p % (2 + 50 * j + i) ≠ 0 := by
  have hb : blk p (2 + 50 * j) = true := by
    simpa [noSmallDiv] using List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact blk_spec hb hi hlt

lemma prime_of_noSmallDiv {p : ℕ} (h : noSmallDiv p = true) (hp2 : 2 ≤ p)
    (hp : p ≤ 1002000) : Nat.Prime p := by
  by_contra hnp
  obtain ⟨m, hmdvd, hm2, hmp⟩ := Nat.not_prime_iff_exists_dvd_lt hp2 |>.mp hnp
  have hmod : ∀ d, 2 ≤ d → d ≤ 1000 → d < p → ¬ d ∣ p := by
    intro d hd2 hd1000 hdp hdiv
    have hzero : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hi : (d - 2) % 50 < 50 := Nat.mod_lt _ (by norm_num)
    have hj : (d - 2) / 50 < 20 := by omega
    have hkey : 2 + 50 * ((d - 2) / 50) + (d - 2) % 50 = d := by omega
    have hlt : 2 + 50 * ((d - 2) / 50) + (d - 2) % 50 < p := by omega
    have := blk_cover h hj hi hlt
    rw [hkey] at this
    omega
  rcases le_or_gt m 1000 with hm | hm
  · exact hmod m hm2 (by omega) hmp hmdvd
  · have hmm : p / m * m = p := Nat.div_mul_cancel hmdvd
    have he2 : 2 ≤ p / m := by
      by_contra hlt
      have hle : p / m ≤ 1 := by omega
      have hstep : p / m * m ≤ 1 * m := Nat.mul_le_mul_right m hle
      omega
    have he1000 : p / m ≤ 1000 := by
      by_contra hgt
      have hge : 1001 ≤ p / m := by omega
      have hstep : 1001 * 1001 ≤ (p / m) * m := Nat.mul_le_mul hge (by omega)
      omega
    have hlt : p / m < p := by
      have hstep : p / m * 2 ≤ p / m * m := Nat.mul_le_mul_left (p / m) (by omega)
      omega
    exact hmod (p / m) he2 he1000 hlt ⟨m, hmm.symm⟩

lemma hprime_bool :
    chainL.all (fun p => noSmallDiv p && decide (2 ≤ p) && decide (3 ≤ p) &&
      decide (p ≤ 1002000)) = true := rfl

lemma chain_prime {p : ℕ} (hp : p ∈ chainL) : Nat.Prime p ∧ 3 ≤ p := by
  have h := List.all_eq_true.mp hprime_bool p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨prime_of_noSmallDiv h1 h2 h4, h3⟩

lemma htri_bool :
    triL.all (fun t => decide (2 ^ t.2.1 ≤ t.1 + 3) && decide (t.1 < t.2.2) &&
      decide (t.2.2 - t.1 ≤ 59 * t.2.1 ^ 2) && chainL.contains t.1 &&
      chainL.contains t.2.2) = true := rfl

lemma tri_spec {t : ℕ × ℕ × ℕ} (ht : t ∈ triL) :
    2 ^ t.2.1 ≤ t.1 + 3 ∧ t.1 < t.2.2 ∧ t.2.2 - t.1 ≤ 59 * t.2.1 ^ 2 ∧
      t.1 ∈ chainL ∧ t.2.2 ∈ chainL := by
  have h := List.all_eq_true.mp htri_bool t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, List.contains_iff_mem.mp h4, List.contains_iff_mem.mp h5⟩

lemma hstep_bool :
    chainL.all (fun p => decide (1000507 ≤ p) ||
      triL.any (fun t => decide (t.1 = p))) = true := rfl

lemma step_exists {p : ℕ} (hp : p ∈ chainL) (hplt : p < 1000507) :
    ∃ t ∈ triL, t.1 = p := by
  have h := List.all_eq_true.mp hstep_bool p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · obtain ⟨t, ht, htp⟩ := List.any_eq_true.mp h
    exact ⟨t, ht, of_decide_eq_true htp⟩

lemma h3mem : 3 ∈ chainL := by decide

/-- The analytic input: `123 (log x)^2` dominates `59 k^2` as soon as `2^k ≤ x`. -/
lemma log_lower (k : ℕ) (x : ℝ) (_hx : 0 < x) (hk : (2 : ℝ) ^ k ≤ x) :
    59 * (k : ℝ) ^ 2 ≤ 123 * (Real.log x) ^ 2 := by
  have h1 : (k : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hk
    rwa [Real.log_pow] at h
  have h2 : (0.6931471803 : ℝ) * (k : ℝ) ≤ Real.log x := by
    have := Real.log_two_gt_d9
    nlinarith
  have h4 : ((0.6931471803 : ℝ) * (k : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have h5 : (59 : ℝ) * (k : ℝ) ^ 2 ≤ 123 * ((0.6931471803 : ℝ) * (k : ℝ)) ^ 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  calc (59 : ℝ) * (k : ℝ) ^ 2 ≤ 123 * ((0.6931471803 : ℝ) * (k : ℝ)) ^ 2 := h5
    _ ≤ 123 * (Real.log x) ^ 2 := by nlinarith

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.log_nonneg (by exact_mod_cast h)

/-- The weighted Goldbach mass of `n`. -/
noncomputable def gsum (n : ℕ) : ℝ :=
  (∑ x2 ∈ Finset.range (n + 1) with
      Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (n - x2) ∧ Odd (n - x2),
      Real.log (x2 : ℝ) * Real.log ((n - x2 : ℕ) : ℝ)) / (n : ℝ)

lemma gsum_nonneg (n : ℕ) : 0 ≤ gsum n := by
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  refine Finset.sum_nonneg ?_
  intro x2 _
  exact mul_nonneg (log_nat_nonneg x2) (log_nat_nonneg (n - x2))

lemma gsum_ge (n p : ℕ) (hpn : p + 3 = n) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Real.log (p : ℝ) * Real.log 3 / (n : ℝ) ≤ gsum n := by
  have hsub : (n - p : ℕ) = 3 := by omega
  set F : Finset ℕ := (Finset.range (n + 1)).filter
      (fun x2 => Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (n - x2) ∧ Odd (n - x2))
  have hmem : p ∈ F := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_, ?_, ?_⟩
    · exact hp.odd_of_ne_two (by omega)
    · rw [hsub]; decide
    · rw [hsub]; decide
  have hsub2 : ({p} : Finset ℕ) ⊆ F := Finset.singleton_subset_iff.mpr hmem
  have hsum : Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) ≤
      ∑ x2 ∈ F, Real.log (x2 : ℝ) * Real.log ((n - x2 : ℕ) : ℝ) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun x2 _ _ => mul_nonneg (log_nat_nonneg x2) (log_nat_nonneg (n - x2)))
    simpa using h
  rw [hsub] at hsum
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)

end Conjectures.Cuts.Task2e6dd612fdda65b7d972db86_aux

open Conjectures.Cuts.Task2e6dd612fdda65b7d972db86_aux

theorem Conjectures.Cuts.Task2e6dd612fdda65b7d972db86 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1;
    ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         x3 ≤ (10 : ℝ) ^ (6 : ℕ) →           have x6 : ℝ := Real.log x3 ^ (2 : ℕ);           have x7 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x6⌋₊;           (2 : ℝ) * x2 * x6 ≤ ∑ x8 ∈ x7, x1 x8 := by
  refine ⟨(1 : ℝ) / 10 ^ 12, by norm_num, fun x3 hx1 hx2 => ?_⟩
  dsimp only
  change 2 * ((1 : ℝ) / 10 ^ 12) * (Real.log x3) ^ 2 ≤
    ∑ x8 ∈ Finset.Ioc ⌊x3⌋₊ ⌊x3 + 123 * (Real.log x3) ^ 2⌋₊, gsum x8
  have hx3pos : 0 < x3 := by linarith
  set a : ℕ := ⌊x3⌋₊
  have ha2 : 2 ≤ a := Nat.le_floor hx1
  have ha6 : a ≤ 1000000 := by
    have h1 : (a : ℝ) ≤ x3 := Nat.floor_le hx3pos.le
    exact_mod_cast le_trans h1 hx2
  have hax : (a : ℝ) ≤ x3 := Nat.floor_le hx3pos.le
  have ha_pos : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlogx : Real.log x3 ≤ 20 * Real.log 2 := by
    have hxpow : x3 ≤ (2 : ℝ) ^ 20 := by
      have : (10 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ 20 := by norm_num
      linarith
    have h := Real.log_le_log hx3pos hxpow
    rwa [Real.log_pow] at h
  have hlogx' : Real.log x3 ≤ 13.864 := by
    have := Real.log_two_lt_d9
    linarith
  have hlogx0 : 0 ≤ Real.log x3 := Real.log_nonneg (by linarith)
  have hsqx : (Real.log x3) ^ 2 ≤ 193 := by nlinarith
  -- the chain prime that serves the window at `a`
  have hcov : ∃ p ∈ chainL, a ≤ p + 2 ∧
      (p : ℝ) + 3 ≤ (a : ℝ) + 123 * (Real.log (a : ℝ)) ^ 2 := by
    rcases le_or_gt a 5 with ha5 | ha5
    · refine ⟨3, h3mem, by omega, ?_⟩
      have hk : (2 : ℝ) ^ 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
      have h := log_lower 1 (a : ℝ) ha_pos hk
      push_cast at h
      norm_num at h
      have ha2' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
      push_cast
      linarith
    · have hT : (chainL.toFinset.filter (fun p => p + 3 ≤ a)).Nonempty :=
        ⟨3, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h3mem, by omega⟩⟩
      set T : Finset ℕ := chainL.toFinset.filter (fun p => p + 3 ≤ a)
      set p := T.max' hT
      have hpT : p ∈ T := Finset.max'_mem T hT
      have hpS : p ∈ chainL := List.mem_toFinset.mp (Finset.mem_filter.mp hpT).1
      have hpa : p + 3 ≤ a := (Finset.mem_filter.mp hpT).2
      have hplt : p < 1000507 := by omega
      obtain ⟨t, ht, ht1⟩ := step_exists hpS hplt
      obtain ⟨hk, hlt, hgap, _, hqmem⟩ := tri_spec ht
      rw [ht1] at hk hlt hgap
      refine ⟨t.2.2, hqmem, ?_, ?_⟩
      · by_contra hbad
        have hqT : t.2.2 ∈ T :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqmem, by omega⟩
        have := Finset.le_max' T t.2.2 hqT
        omega
      · have hsub : ((t.2.2 - p : ℕ) : ℝ) = (t.2.2 : ℝ) - (p : ℝ) :=
          Nat.cast_sub (by omega)
        have hgap' : ((t.2.2 - p : ℕ) : ℝ) ≤ 59 * (t.2.1 : ℝ) ^ 2 := by exact_mod_cast hgap
        have hpk : (2 : ℝ) ^ t.2.1 ≤ (a : ℝ) := by
          have h1 : (2 : ℝ) ^ t.2.1 ≤ (p : ℝ) + 3 := by exact_mod_cast hk
          have h2 : (p : ℝ) + 3 ≤ (a : ℝ) := by exact_mod_cast hpa
          linarith
        have hlog := log_lower t.2.1 (a : ℝ) ha_pos hpk
        have hp3 : (p : ℝ) + 3 ≤ (a : ℝ) := by exact_mod_cast hpa
        linarith
  obtain ⟨p, hp, hpa1, hpa2⟩ := hcov
  have hp3 : 3 ≤ p := (chain_prime hp).2
  set n : ℕ := p + 3
  have hna : a < n := by omega
  have hn_real : (n : ℝ) ≤ x3 + 123 * (Real.log x3) ^ 2 := by
    have h1 : (n : ℝ) ≤ (a : ℝ) + 123 * (Real.log (a : ℝ)) ^ 2 := by
      have hn : (n : ℝ) = (p : ℝ) + 3 := by
        have hdef : n = p + 3 := rfl
        rw [hdef, Nat.cast_add]; norm_num
      linarith
    have hlog : Real.log (a : ℝ) ≤ Real.log x3 := Real.log_le_log ha_pos hax
    have hlog0 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
    have hsq : (Real.log (a : ℝ)) ^ 2 ≤ (Real.log x3) ^ 2 := by nlinarith
    linarith
  have hnb : n ≤ ⌊x3 + 123 * (Real.log x3) ^ 2⌋₊ := Nat.le_floor hn_real
  have hnW : n ∈ Finset.Ioc a ⌊x3 + 123 * (Real.log x3) ^ 2⌋₊ :=
    Finset.mem_Ioc.mpr ⟨hna, hnb⟩
  have hsingle : gsum n ≤ ∑ x8 ∈ Finset.Ioc a ⌊x3 + 123 * (Real.log x3) ^ 2⌋₊, gsum x8 :=
    Finset.single_le_sum (fun m _ => gsum_nonneg m) hnW
  have hgn : Real.log (p : ℝ) * Real.log 3 / (n : ℝ) ≤ gsum n :=
    gsum_ge n p (by omega) (chain_prime hp).1 hp3
  have hn103 : (n : ℝ) ≤ 1030000 := by
    have : x3 + 123 * (Real.log x3) ^ 2 ≤ 1000000 + 123 * 193 := by linarith
    linarith
  have hfin : 2 * ((1 : ℝ) / 10 ^ 12) * (Real.log x3) ^ 2 ≤
      Real.log (p : ℝ) * Real.log 3 / (n : ℝ) := by
    have h3 : (1.0986122885 : ℝ) ≤ Real.log 3 := Real.log_three_gt_d9.le
    have hsq3 : (1.2 : ℝ) ≤ (Real.log 3) ^ 2 := by nlinarith
    have hlogp : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
    have hmul : (Real.log 3) ^ 2 ≤ Real.log (p : ℝ) * Real.log 3 := by
      have : 0 ≤ Real.log 3 := by linarith
      nlinarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv1 : (Real.log 3) ^ 2 / 1030000 ≤ (Real.log 3) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hnpos hn103
    have hdiv2 : (Real.log 3) ^ 2 / (n : ℝ) ≤ Real.log (p : ℝ) * Real.log 3 / (n : ℝ) :=
      div_le_div_of_nonneg_right hmul hnpos.le
    have hnum : 2 * ((1 : ℝ) / 10 ^ 12) * (Real.log x3) ^ 2 ≤ (Real.log 3) ^ 2 / 1030000 := by
      rw [div_eq_mul_inv]
      nlinarith
    linarith
  linarith
