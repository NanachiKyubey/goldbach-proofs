import Goldbach.BarrierDefs

/-!
# B2b: the dilution deviation is a sum of independent mean-zero group terms

`barrier_decompose_of : barrier_decompose` (dyadic decomposition lemma).

For a real test `c` with `|c| ≤ 1` and `y ≤ N`, the deviation
`∑_{1 ≤ n ≤ y} (barrierWeight N σ n - primeLog n) c n` splits into

* the *random* primes `n` (prime, `n < N`, `2 n ≠ N`), grouped by their index `grpIdx N n`
  (`min n (N - n)` for a paired prime, `n` for a singleton); the group `i` contributes
  `grpX N y c i (σ i)`, because `barrierWeight N σ n = grpWk N n (σ i)` for every random `n`
  of index `i`;
* the deterministic remainder `detD N y c` (the non-random `n ≤ y` with `Λ₁ n ≠ 0`, i.e. `n = N`
  or `2 n = N`, never both).

Each group has at most two members (`{i, N - i}`), the member weights `grpWk N n ·` have mean
`log n`, and `|grpWk N n k - log n| ≤ 2 log n`, whence `|grpX| ≤ grpB := ∑_{n ∈ group} 2 log n`
and `grpB² ≤ 8 ∑_{n ∈ group} log² n` (`sq_sum_le_card_mul_sum_sq`).  Summing over the groups,
`∑ grpB² ≤ 8 log N · θ(y) ≤ 8 log 4 · y log N ≤ 12 (y+1) log N`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace BarrierDec

noncomputable section

/-! ## Random primes, groups and the choice-function form of the weight -/

/-- A *random* prime of `barrierWeight N`: a prime `n < N` with `2 n ≠ N`. -/
abbrev IsRand (N n : ℕ) : Prop := n < N ∧ n.Prime ∧ 2 * n ≠ N

/-- The index of the group of `n`: `min n (N - n)` if `n` is paired, `n` if it is a singleton. -/
def grpIdx (N n : ℕ) : ℕ := if (N - n).Prime then min n (N - n) else n

/-- The weight of the random prime `n` when the choice at its index is `k`. -/
def grpWk (N n : ℕ) (k : Fin 6) : ℝ :=
  if (N - n).Prime then
    (if (k : ℕ) % 3 = (if n ≤ N - n then 0 else 1) then 3 * Real.log n else 0)
  else (if (k : ℕ) % 2 = 0 then 2 * Real.log n else 0)

/-- The random primes in `[1, y]`. -/
def randSet (N y : ℕ) : Finset ℕ := (Icc 1 y).filter (IsRand N)

/-- The group of the index `i`: the random primes in `[1, y]` with index `i`. -/
def grpSet (N y i : ℕ) : Finset ℕ := (randSet N y).filter (fun n => grpIdx N n = i)

/-- The non-random integers in `[1, y]`. -/
def detSet (N y : ℕ) : Finset ℕ := (Icc 1 y).filter (fun n => ¬ IsRand N n)

lemma mem_randSet {N y n : ℕ} : n ∈ randSet N y ↔ (1 ≤ n ∧ n ≤ y) ∧ IsRand N n := by
  simp only [randSet, mem_filter, mem_Icc]

lemma mem_grpSet {N y i n : ℕ} : n ∈ grpSet N y i ↔ n ∈ randSet N y ∧ grpIdx N n = i := by
  simp only [grpSet, mem_filter]

lemma mem_detSet {N y n : ℕ} : n ∈ detSet N y ↔ (1 ≤ n ∧ n ≤ y) ∧ ¬ IsRand N n := by
  simp only [detSet, mem_filter, mem_Icc]

lemma split_sum (N y : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 y, f n = ∑ n ∈ randSet N y, f n + ∑ n ∈ detSet N y, f n :=
  (Finset.sum_filter_add_sum_filter_not (Icc 1 y) (IsRand N) f).symm

lemma grpIdx_le (N n : ℕ) : grpIdx N n ≤ n := by
  unfold grpIdx
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma grpIdx_lt {N n : ℕ} (h : IsRand N n) : grpIdx N n < N :=
  lt_of_le_of_lt (grpIdx_le N n) h.1

/-- A random prime of index `i` is `i` or `N - i`. -/
lemma rand_fibre {N n i : ℕ} (h : IsRand N n) (hi : grpIdx N n = i) : n = i ∨ n = N - i := by
  have hn : n < N := h.1
  unfold grpIdx at hi
  split_ifs at hi with hp
  · rcases le_total n (N - n) with hle | hle
    · left
      rwa [min_eq_left hle] at hi
    · right
      rw [min_eq_right hle] at hi
      omega
  · left
    exact hi

lemma log_nonneg_of_rand {N n : ℕ} (h : IsRand N n) : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast h.2.1.one_lt.le)

/-- The weight of a random prime is `grpWk` read at the choice of its index. -/
lemma weight_of_rand {N n : ℕ} (σ : Fin N → Fin 6) (h : IsRand N n) (i : Fin N)
    (hi : grpIdx N n = i.val) : barrierWeight N σ n = grpWk N n (σ i) := by
  unfold barrierWeight grpWk
  rw [if_pos h]
  by_cases hp : (N - n).Prime
  · rw [if_pos hp, if_pos hp]
    have hi' : min n (N - n) = i.val := by
      rwa [grpIdx, if_pos hp] at hi
    have hc : barrierChoice N σ (min n (N - n)) = ((σ i : Fin 6) : ℕ) := by
      rw [hi']
      simp [barrierChoice]
    rw [hc]
  · rw [if_neg hp, if_neg hp]
    have hi' : n = i.val := by
      rwa [grpIdx, if_neg hp] at hi
    have hc : barrierChoice N σ n = ((σ i : Fin 6) : ℕ) := by
      rw [hi']
      simp [barrierChoice]
    rw [hc]

lemma weight_of_not_rand {N n : ℕ} (σ : Fin N → Fin 6) (h : ¬ IsRand N n) :
    barrierWeight N σ n = 0 := by
  unfold barrierWeight
  rw [if_neg h]

/-- Mean of the member weights over the six choices: `log n`. -/
lemma grpWk_sum (N n : ℕ) : ∑ k : Fin 6, grpWk N n k = 6 * Real.log n := by
  unfold grpWk
  split_ifs with hp hle
  · simp [Fin.sum_univ_six]
    ring
  · simp [Fin.sum_univ_six]
    ring
  · simp [Fin.sum_univ_six]
    ring

lemma grpWk_dev_abs {N n : ℕ} (h : IsRand N n) (k : Fin 6) :
    |grpWk N n k - Real.log n| ≤ 2 * Real.log n := by
  have hl := log_nonneg_of_rand h
  unfold grpWk
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

lemma grpSet_card_le (N y i : ℕ) : (grpSet N y i).card ≤ 2 := by
  have hsub : grpSet N y i ⊆ {i, N - i} := by
    intro n hn
    rw [mem_grpSet, mem_randSet] at hn
    simp only [mem_insert, mem_singleton]
    exact rand_fibre hn.1.2 hn.2
  exact (card_le_card hsub).trans card_le_two

/-- Sum over the groups of the fibre sums is the sum over the random primes. -/
lemma sum_grpSet (N y : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin N, ∑ n ∈ grpSet N y i, f n = ∑ n ∈ randSet N y, f n := by
  have hmaps : ∀ n ∈ randSet N y, grpIdx N n ∈ range N := fun n hn =>
    mem_range.2 (grpIdx_lt (mem_randSet.1 hn).2)
  have h := Finset.sum_fiberwise_of_maps_to hmaps f
  rw [Finset.sum_range] at h
  exact h

/-! ## The group terms, their bounds and the deterministic term -/

/-- The group term of index `i` when its choice is `k`. -/
def grpX (N y : ℕ) (c : ℕ → ℝ) (i : Fin N) (k : Fin 6) : ℝ :=
  ∑ n ∈ grpSet N y i, (grpWk N n k - Real.log n) * c n

/-- The size bound of the group term of index `i`. -/
def grpB (N y : ℕ) (i : Fin N) : ℝ := ∑ n ∈ grpSet N y i, 2 * Real.log n

/-- The deterministic term. -/
def detD (N y : ℕ) (c : ℕ → ℝ) : ℝ := ∑ n ∈ detSet N y, (0 - primeLog n) * c n

lemma grpX_sum (N y : ℕ) (c : ℕ → ℝ) (i : Fin N) : ∑ k, grpX N y c i k = 0 := by
  unfold grpX
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, grpWk_sum]
  simp

lemma grpX_abs (N y : ℕ) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (i : Fin N) (k : Fin 6) :
    |grpX N y c i k| ≤ grpB N y i := by
  unfold grpX grpB
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hR : IsRand N n := (mem_randSet.1 (mem_grpSet.1 hn).1).2
  rw [abs_mul]
  have h1 := grpWk_dev_abs hR k
  have h2 := hc n
  have hl := log_nonneg_of_rand hR
  calc |grpWk N n k - Real.log n| * |c n| ≤ (2 * Real.log n) * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    _ = 2 * Real.log n := mul_one _

lemma grpB_sq_le (N y : ℕ) (i : Fin N) :
    grpB N y i ^ 2 ≤ 8 * ∑ n ∈ grpSet N y i, Real.log (n : ℝ) ^ 2 := by
  have h1 : (∑ n ∈ grpSet N y i, 2 * Real.log (n : ℝ)) ^ 2 ≤
      ((grpSet N y i).card : ℝ) * ∑ n ∈ grpSet N y i, (2 * Real.log (n : ℝ)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((grpSet N y i).card : ℝ) ≤ 2 := by exact_mod_cast grpSet_card_le N y i
  have hsum : 0 ≤ ∑ n ∈ grpSet N y i, (2 * Real.log (n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ n ∈ grpSet N y i, (2 * Real.log (n : ℝ)) ^ 2 =
      4 * ∑ n ∈ grpSet N y i, Real.log (n : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  unfold grpB
  calc (∑ n ∈ grpSet N y i, 2 * Real.log (n : ℝ)) ^ 2
      ≤ ((grpSet N y i).card : ℝ) * ∑ n ∈ grpSet N y i, (2 * Real.log (n : ℝ)) ^ 2 := h1
    _ ≤ 2 * ∑ n ∈ grpSet N y i, (2 * Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hsum
    _ = 8 * ∑ n ∈ grpSet N y i, Real.log (n : ℝ) ^ 2 := by rw [h2]; ring

lemma sum_log_randSet_le (N y : ℕ) :
    ∑ n ∈ randSet N y, Real.log (n : ℝ) ≤ Real.log 4 * y := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y))
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    obtain ⟨⟨_, h2⟩, h3⟩ := mem_randSet.1 hn
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.zero_le _, h2⟩, h3.2.1⟩
  · intro n hn _
    have hp : n.Prime := (mem_filter.1 hn).2
    exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

lemma sum_sq_randSet_le (N y : ℕ) :
    ∑ n ∈ randSet N y, Real.log (n : ℝ) ^ 2 ≤ Real.log N * (Real.log 4 * y) := by
  calc ∑ n ∈ randSet N y, Real.log (n : ℝ) ^ 2
      ≤ ∑ n ∈ randSet N y, Real.log (N : ℝ) * Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hR := (mem_randSet.1 hn).2
        have h0 := log_nonneg_of_rand hR
        have h1 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hR.2.1.pos) (by exact_mod_cast hR.1.le)
        nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    _ = Real.log N * ∑ n ∈ randSet N y, Real.log (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.log N * (Real.log 4 * y) :=
        mul_le_mul_of_nonneg_left (sum_log_randSet_le N y) (Real.log_natCast_nonneg N)

lemma sum_grpB_sq_le (N y : ℕ) :
    ∑ i : Fin N, grpB N y i ^ 2 ≤ 8 * (Real.log N * (Real.log 4 * y)) := by
  calc ∑ i : Fin N, grpB N y i ^ 2
      ≤ ∑ i : Fin N, 8 * ∑ n ∈ grpSet N y i, Real.log (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => grpB_sq_le N y i
    _ = 8 * ∑ n ∈ randSet N y, Real.log (n : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, sum_grpSet N y (fun n => Real.log (n : ℝ) ^ 2)]
    _ ≤ 8 * (Real.log N * (Real.log 4 * y)) := by
        have := sum_sq_randSet_le N y
        linarith

lemma log_four_le : Real.log 4 ≤ 3 / 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith [Real.log_two_lt_d9]

/-- The deterministic term has size at most `log N`: only `n = N` and `2 n = N` can contribute,
and not both. -/
lemma detD_abs {N y : ℕ} (hy : y ≤ N) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |detD N y c| ≤ Real.log N := by
  have hpl : ∀ n, 0 ≤ primeLog n := by
    intro n
    unfold primeLog
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
    · exact le_rfl
  have hterm : ∀ n ∈ detSet N y, |(0 - primeLog n) * c n| ≤ primeLog n := by
    intro n _
    rw [abs_mul, zero_sub, abs_neg, abs_of_nonneg (hpl n)]
    calc primeLog n * |c n| ≤ primeLog n * 1 := mul_le_mul_of_nonneg_left (hc n) (hpl n)
      _ = primeLog n := mul_one _
  have hfilter : ∑ n ∈ (detSet N y).filter Nat.Prime, primeLog n =
      ∑ n ∈ detSet N y, primeLog n := by
    refine Finset.sum_filter_of_ne fun n _ hne => ?_
    by_contra hnp
    exact hne (by unfold primeLog; rw [if_neg hnp])
  have hcases : ∀ n ∈ (detSet N y).filter Nat.Prime,
      n.Prime ∧ n ≤ N ∧ (n = N ∨ 2 * n = N) := by
    intro n hn
    rw [mem_filter, mem_detSet] at hn
    obtain ⟨⟨⟨_, h2⟩, hr⟩, hp⟩ := hn
    refine ⟨hp, by omega, ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact hr ⟨by omega, hp, hc2⟩
  have hcard : ((detSet N y).filter Nat.Prime).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hpa, _, ha'⟩ := hcases a ha
    obtain ⟨hpb, _, hb'⟩ := hcases b hb
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · omega
    · exfalso
      have h2 : a = 2 * b := by omega
      rw [h2] at hpa
      exact Nat.not_prime_mul (by norm_num) hpb.ne_one hpa
    · exfalso
      have h2 : b = 2 * a := by omega
      rw [h2] at hpb
      exact Nat.not_prime_mul (by norm_num) hpa.ne_one hpb
    · omega
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  unfold detD
  calc |∑ n ∈ detSet N y, (0 - primeLog n) * c n|
      ≤ ∑ n ∈ detSet N y, |(0 - primeLog n) * c n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ detSet N y, primeLog n := Finset.sum_le_sum hterm
    _ = ∑ n ∈ (detSet N y).filter Nat.Prime, primeLog n := hfilter.symm
    _ ≤ ((detSet N y).filter Nat.Prime).card • Real.log N := by
        refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
        obtain ⟨hp, hnN, _⟩ := hcases n hn
        unfold primeLog
        rw [if_pos hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnN)
    _ ≤ Real.log N := by
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_left hlog (by exact_mod_cast hcard)

/-- The regrouping identity. -/
lemma decompose_identity (N y : ℕ) (c : ℕ → ℝ) (σ : Fin N → Fin 6) :
    ∑ n ∈ Icc 1 y, (barrierWeight N σ n - primeLog n) * c n =
      ∑ i : Fin N, grpX N y c i (σ i) + detD N y c := by
  rw [split_sum N y]
  congr 1
  · rw [← sum_grpSet N y (fun n => (barrierWeight N σ n - primeLog n) * c n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold grpX
    refine Finset.sum_congr rfl fun n hn => ?_
    have hR : IsRand N n := (mem_randSet.1 (mem_grpSet.1 hn).1).2
    have hI : grpIdx N n = (i : ℕ) := (mem_grpSet.1 hn).2
    rw [weight_of_rand σ hR i hI]
    have hpl : primeLog n = Real.log n := by
      unfold primeLog
      rw [if_pos hR.2.1]
    rw [hpl]
  · unfold detD
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnr : ¬ IsRand N n := (mem_detSet.1 hn).2
    rw [weight_of_not_rand σ hnr]

end

end BarrierDec

open BarrierDec in
/-- **B2b.** Against a real test, the deviation is a sum of independent mean-zero bounded group
terms plus a deterministic term of size at most `log N`. -/
theorem barrier_decompose_of : barrier_decompose := by
  intro N _ c hc y hy
  refine ⟨grpX N y c, grpB N y, detD N y c, grpX_sum N y c, grpX_abs N y c hc, ?_,
    detD_abs hy hc, decompose_identity N y c⟩
  have h1 := sum_grpB_sq_le N y
  have h3 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h4 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 log_four_le)]

end Goldbach
