import Mathlib

/-!
# Premise 1/2 of the log-square-window cut

The hypothesis `x1.sqrt ≤ 1000` together with `1000000 ≤ x1` pins `x1` to the finite range
`[1000000, 1002000]`.  For every such `x1` the window `(x1, ⌊x1 + 61 (log x1)^2⌋]` has length
at least `61 · 13^2 = 10309` (because `log x1 ≥ log 2^19 ≥ 13`) and starts at most at `1002000`.

A fixed certificate of 96 odd primes `q ∈ [501001, 502301]` is exhibited.  For each of them
`x4 = 2 q` lies in the window (`1002002 ≤ 2 q ≤ 1004602 ≤ 1000000 + 61 · 13^2`) and is a sum
of two odd primes (`q + q`), so the counted set has at least 96 elements, while
`⌊(1/2) (log x1)^2⌋ ≤ 95` because `x1 ≤ (23/24) · 2^20` gives `log x1 ≤ 20 log 2 - 1/24 < 13.83`.

Primality of the certificate is checked by the kernel-cheap test `noSmallDiv` (no divisor
`d` with `2 ≤ d ≤ 1000` and `d < p`), which suffices below `1001^2`; that test and its
soundness lemma are adapted from the fleet proof of `L-goldbach-cut-2e6dd612fdda65b7d972db86`.
-/

namespace Conjectures.Cuts

namespace Task7b7db44f030255635cd2caff_aux

/-- The certificate: 96 primes in `[501001, 502301]`, in four blocks. -/
def primeL1 : List ℕ :=
  [501001, 501013, 501019, 501029, 501031, 501037, 501043, 501077, 501089, 501103, 501121,
   501131, 501133, 501139, 501157, 501173, 501187, 501191, 501197, 501203, 501209, 501217,
   501223, 501229]

def primeL2 : List ℕ :=
  [501233, 501257, 501271, 501287, 501299, 501317, 501341, 501343, 501367, 501383, 501401,
   501409, 501419, 501427, 501451, 501463, 501493, 501503, 501511, 501563, 501577, 501593,
   501601, 501617]

def primeL3 : List ℕ :=
  [501623, 501637, 501659, 501691, 501701, 501703, 501707, 501719, 501731, 501769, 501779,
   501803, 501817, 501821, 501827, 501829, 501841, 501863, 501889, 501911, 501931, 501947,
   501953, 501967]

def primeL4 : List ℕ :=
  [501971, 501997, 502001, 502013, 502039, 502043, 502057, 502063, 502079, 502081, 502087,
   502093, 502121, 502133, 502141, 502171, 502181, 502217, 502237, 502247, 502259, 502261,
   502277, 502301]

def primeL : List ℕ := primeL1 ++ primeL2 ++ primeL3 ++ primeL4

/-- One shallow block of the primality test: no divisor in `[lo, lo + 49]` below `p`. -/
def blk (p lo : ℕ) : Bool :=
  (List.range 50).all (fun i => decide (p ≤ lo + i) || p % (lo + i) != 0)

/-- Cheap primality certificate: no divisor `d ∈ [2, 751]` with `d < p`. -/
def noSmallDiv (p : ℕ) : Bool := (List.range 15).all (fun j => blk p (2 + 50 * j))

lemma blk_spec {p lo : ℕ} (h : blk p lo = true) {i : ℕ} (hi : i < 50) (hlt : lo + i < p) :
    p % (lo + i) ≠ 0 := by
  have hall : ∀ j ∈ List.range 50, (decide (p ≤ lo + j) || p % (lo + j) != 0) = true := by
    simpa [blk] using List.all_eq_true.mp h
  have h1 := hall i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [decide_eq_true_eq] at h1; omega
  · simpa using h1

lemma blk_cover {p : ℕ} (h : noSmallDiv p = true) {j i : ℕ} (hj : j < 15) (hi : i < 50)
    (hlt : 2 + 50 * j + i < p) : p % (2 + 50 * j + i) ≠ 0 := by
  have hb : blk p (2 + 50 * j) = true := by
    simpa [noSmallDiv] using List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact blk_spec hb hi hlt

lemma prime_of_noSmallDiv {p : ℕ} (h : noSmallDiv p = true) (hp2 : 2 ≤ p)
    (hp : p ≤ 502301) : Nat.Prime p := by
  by_contra hnp
  obtain ⟨m, hmdvd, hm2, hmp⟩ := Nat.not_prime_iff_exists_dvd_lt hp2 |>.mp hnp
  have hmod : ∀ d, 2 ≤ d → d ≤ 750 → d < p → ¬ d ∣ p := by
    intro d hd2 hd750 hdp hdiv
    have hzero : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hi : (d - 2) % 50 < 50 := Nat.mod_lt _ (by norm_num)
    have hj : (d - 2) / 50 < 15 := by omega
    have hkey : 2 + 50 * ((d - 2) / 50) + (d - 2) % 50 = d := by omega
    have hlt : 2 + 50 * ((d - 2) / 50) + (d - 2) % 50 < p := by omega
    have := blk_cover h hj hi hlt
    rw [hkey] at this
    omega
  rcases le_or_gt m 750 with hm | hm
  · exact hmod m hm2 (by omega) hmp hmdvd
  · have hmm : p / m * m = p := Nat.div_mul_cancel hmdvd
    have he2 : 2 ≤ p / m := by
      by_contra hlt
      have hle : p / m ≤ 1 := by omega
      have hstep : p / m * m ≤ 1 * m := Nat.mul_le_mul_right m hle
      omega
    have he750 : p / m ≤ 750 := by
      by_contra hgt
      have hge : 751 ≤ p / m := by omega
      have hstep : 751 * 751 ≤ (p / m) * m := Nat.mul_le_mul hge (by omega)
      omega
    have hlt : p / m < p := by
      have hstep : p / m * 2 ≤ p / m * m := Nat.mul_le_mul_left (p / m) (by omega)
      omega
    exact hmod (p / m) he2 he750 hlt ⟨m, hmm.symm⟩

/-- The predicate checked on every entry of the certificate. -/
def chk (p : ℕ) : Bool :=
  noSmallDiv p && decide (2 ≤ p) && decide (3 ≤ p) && decide (p ≤ 502301)

lemma hchk1 : primeL1.all chk = true := rfl
lemma hchk2 : primeL2.all chk = true := rfl
lemma hchk3 : primeL3.all chk = true := rfl
lemma hchk4 : primeL4.all chk = true := rfl

lemma hprime_bool : primeL.all chk = true := by
  simp only [primeL, List.all_append, hchk1, hchk2, hchk3, hchk4, Bool.and_self]

lemma mem_prime {p : ℕ} (hp : p ∈ primeL) : Nat.Prime p ∧ 3 ≤ p := by
  have h := List.all_eq_true.mp hprime_bool p hp
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨prime_of_noSmallDiv h1 h2 h4, h3⟩

lemma hbounds_bool :
    primeL.all (fun p => decide (501001 ≤ p) && decide (p ≤ 502301)) = true := by
  simp only [primeL, List.all_append]
  rfl

lemma mem_bounds {p : ℕ} (hp : p ∈ primeL) : 501001 ≤ p ∧ p ≤ 502301 := by
  have h := List.all_eq_true.mp hbounds_bool p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

lemma primeL_nodup : primeL.Nodup := by decide

lemma primeL_length : primeL.length = 96 := rfl

end Task7b7db44f030255635cd2caff_aux

open Task7b7db44f030255635cd2caff_aux

theorem Task7b7db44f030255635cd2caff :
    ∀ (x1 : ℕ), (1000000 : ℕ) ≤ x1 → x1.sqrt ≤ (1000 : ℕ) →
      ⌊(1 / 2 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc x1 ⌊↑x1 + (61 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card := by
  intro x1 hx1 hsqrt
  have hx1le : x1 ≤ 1002000 := by
    have h1 : Nat.sqrt x1 < 1001 := by omega
    have h2 : x1 < 1001 ^ 2 := Nat.sqrt_lt'.mp h1
    have h3 : 1001 ^ 2 = 1002001 := by norm_num
    omega
  have hx1r : (1000000 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx1
  have hx1rle : ((x1 : ℝ)) ≤ 1002000 := by exact_mod_cast hx1le
  -- lower bound on the logarithm
  have hlog_lo : (13 : ℝ) ≤ Real.log (x1 : ℝ) := by
    have h1 : ((2 : ℝ) ^ 19) ≤ (x1 : ℝ) := by
      have : ((2 : ℝ) ^ 19) = 524288 := by norm_num
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    have h3 := Real.log_two_gt_d9
    nlinarith
  -- upper bound on the logarithm
  have hlog_hi : Real.log (x1 : ℝ) ≤ 138213 / 10000 := by
    have h1 : ((x1 : ℝ)) ≤ (23 / 24) * (2 : ℝ) ^ 20 := by
      have h : (1002000 : ℝ) ≤ (23 / 24) * (2 : ℝ) ^ 20 := by norm_num
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    have h3 : Real.log ((23 / 24 : ℝ)) ≤ -(1 / 24) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 23 / 24)
      linarith
    have h4 := Real.log_two_lt_d9
    linarith
  -- the left-hand side is at most 95
  have hfloor : ⌊(1 / 2 : ℝ) * Real.log (x1 : ℝ) ^ (2 : ℕ)⌋₊ ≤ 95 := by
    have hsq : (Real.log (x1 : ℝ)) ^ (2 : ℕ) ≤ (138213 / 10000 : ℝ) ^ (2 : ℕ) := by
      nlinarith
    have hlt : (1 / 2 : ℝ) * Real.log (x1 : ℝ) ^ (2 : ℕ) < 96 := by
      nlinarith
    have h : ⌊(1 / 2 : ℝ) * Real.log (x1 : ℝ) ^ (2 : ℕ)⌋₊ < 96 :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  -- the counted set
  set T : Finset ℕ :=
    {x4 ∈ Finset.Ioc x1 ⌊↑x1 + (61 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ |
      (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
        Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}
  have hsub : primeL.toFinset.image (fun q => 2 * q) ⊆ T := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    have hqmem : q ∈ primeL := List.mem_toFinset.mp hq
    obtain ⟨hlo, hhi⟩ := mem_bounds hqmem
    obtain ⟨hprime, h3⟩ := mem_prime hqmem
    have hodd : Odd q := hprime.odd_of_ne_two (by omega)
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · apply Nat.le_floor
      have hqr : ((q : ℝ)) ≤ 502301 := by exact_mod_cast hhi
      have hcast : ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) := by push_cast; ring
      rw [hcast]
      have hsq : (13 : ℝ) ^ (2 : ℕ) ≤ (Real.log (x1 : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlog_lo 2
      nlinarith
    · refine Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      refine ⟨hprime, hodd, ?_, ?_⟩
      · have : 2 * q - q = q := by omega
        rw [this]; exact hprime
      · have : 2 * q - q = q := by omega
        rw [this]; exact hodd
  have hcard : 96 ≤ T.card := by
    have himg : (primeL.toFinset.image (fun q => 2 * q)).card = 96 := by
      rw [Finset.card_image_of_injective primeL.toFinset
            (fun a b h => by have h2 : 2 * a = 2 * b := h; omega)]
      rw [List.toFinset_card_of_nodup primeL_nodup, primeL_length]
    calc 96 = (primeL.toFinset.image (fun q => 2 * q)).card := himg.symm
      _ ≤ T.card := Finset.card_le_card hsub
  omega

end Conjectures.Cuts
