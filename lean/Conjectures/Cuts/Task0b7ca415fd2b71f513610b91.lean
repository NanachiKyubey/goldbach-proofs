import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.ByContra

-- 第 k 层包含前 2 ^ k 个 d 的倍数，左移半段再取并集即可得到下一层。
private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      let half := multiples d k
      half ||| (half <<< (d * 2 ^ k))

private theorem multiples_bit (d k j : ℕ) (hj : j < 2 ^ k) :
    (multiples d k).testBit (d * j) = true := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, multiples]
  | succ k ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2 ^ k
    · exact Or.inl (ih j h)
    · right
      have hj' : j - 2 ^ k < 2 ^ k := by rw [pow_succ] at hj; omega
      have hle := Nat.mul_le_mul_left d (Nat.le_of_not_lt h)
      simpa [Nat.testBit_shiftLeft, hle, Nat.mul_sub] using ih (j - 2 ^ k) hj'

private def bitUnion (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => f a ||| bitUnion f rest

private theorem bitUnion_spec (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (bitUnion f xs).testBit i = true ↔ ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [bitUnion]
  | cons a xs ih => simp [bitUnion, Nat.testBit_or, ih]

private def smallPrimes (bound : ℕ) : List ℕ :=
  (List.range bound).filter fun d =>
    decide (2 ≤ d) && (List.range (d.sqrt - 1)).all fun j => decide (Nat.mod d (j + 2) ≠ 0)

private theorem mem_smallPrimes {d bound : ℕ} :
    d ∈ smallPrimes bound ↔ d < bound ∧ d.Prime := by
  simp only [smallPrimes, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hb, hd, h⟩
    refine ⟨hb, hd, fun m hm hs => ?_⟩
    have ht := h (m - 2) (by omega)
    rwa [Nat.sub_add_cancel hm] at ht
  · rintro ⟨hb, hd, h⟩
    exact ⟨hb, hd, fun j hj => h (j + 2) (by omega) (by omega)⟩

-- 第 i 位代表 i + 2。从 2 * d 开始筛除倍数，使素数 d 自身得以保留。
private def compositeRow (d : ℕ) : ℕ :=
  multiples d ((1048580 / d).log2 + 1) <<< (2 * d - 2)

private def composites := bitUnion compositeRow (smallPrimes 1025)

private def primeBits : ℕ :=
  (((1 <<< 1048580) - 1) ||| composites) ^^^ composites

private theorem composite_has_row {i : ℕ} (hi : i + 2 ≤ 1048580) (hc : ¬ (i + 2).Prime) :
    ∃ d ∈ smallPrimes 1025, (compositeRow d).testBit i = true := by
  let d := (i + 2).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd2 := hd.two_le
  have hsq : d * d ≤ i + 2 := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < i + 2) hc
  have hlt : d < 1025 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hmem : d ∈ smallPrimes 1025 := mem_smallPrimes.mpr ⟨hlt, hd⟩
  obtain ⟨j, hj⟩ := Nat.minFac_dvd (i + 2)
  change i + 2 = d * j at hj
  have hj2 : 2 ≤ j := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show j ≤ 1 by omega)
    have := Nat.mul_le_mul_left d hd2
    omega
  have hbound : j ≤ 1048580 / d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
    rw [Nat.mul_comm, ← hj]
    exact hi
  have hbit := multiples_bit d ((1048580 / d).log2 + 1) (j - 2)
    (lt_of_le_of_lt (by omega : j - 2 ≤ 1048580 / d) Nat.lt_log2_self)
  have heq : i - (2 * d - 2) = d * (j - 2) := by rw [Nat.mul_sub]; omega
  have hshift : 2 * d - 2 ≤ i := by
    have := Nat.mul_le_mul_left d hj2
    omega
  have hrow : (compositeRow d).testBit i = true := by
    simpa [compositeRow, Nat.testBit_shiftLeft, hshift, heq] using hbit
  exact ⟨d, hmem, hrow⟩

private theorem disjoint_bit (u b i : ℕ) (hb : b.testBit i = true) :
    ((u ||| b) ^^^ b).testBit i ≠ true := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hb, Bool.or_true]
  decide

private theorem prime_of_bit {i : ℕ} (hi : i + 2 ≤ 1048580)
    (hb : primeBits.testBit i = true) : (i + 2).Prime := by
  apply Classical.byContradiction
  intro hc
  have hbad : composites.testBit i = true :=
    (bitUnion_spec compositeRow (smallPrimes 1025) i).2 (composite_has_row hi hc)
  exact disjoint_bit ((1 <<< 1048580) - 1) composites i hbad hb

-- 将素数位集左移 p - 2 后，第 t 位见证 p + q = t + 4。
private def sums := bitUnion (fun p => primeBits <<< (p - 2)) (smallPrimes 524)

-- 核验所有 t = 2 * j，其中 j < 2 ^ 19。题中 x 对应 t = x - 14。
set_option maxRecDepth 4096 in
private theorem covered : (sums &&& multiples 2 19) = multiples 2 19 := by
  decide +kernel

private theorem sum_witness (bits : ℕ) (ps : List ℕ) (t : ℕ)
    (h : (bitUnion (fun p => bits <<< (p - 2)) ps).testBit t = true) :
    ∃ p ∈ ps, p - 2 ≤ t ∧ bits.testBit (t - (p - 2)) = true := by
  obtain ⟨p, hp, hshift⟩ := (bitUnion_spec _ _ _).1 h
  exact ⟨p, hp, by simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using hshift⟩

private theorem bit_of_intersection (a b i : ℕ) (h : a &&& b = b)
    (hb : b.testBit i = true) : a.testBit i = true := by
  have he := congrArg (fun n : ℕ => n.testBit i) h
  simpa only [Nat.testBit_and, hb, Bool.and_true] using he

theorem Conjectures.Cuts.Task0b7ca415fd2b71f513610b91 : (∀ (x1 : ℕ), Even x1 → (14 : ℕ) ≤ x1 → x1 ≤ (1000000 : ℕ) → ∃ x5 ≤ x1, Nat.Prime x5 ∧ Nat.Prime (x1 - (10 : ℕ) - x5)) := by
  intro x ⟨k, hk⟩ hlo hhi
  let j := k - 7
  have hj : j < 2 ^ 19 := by dsimp [j]; omega
  have hx : x = 2 * j + 14 := by dsimp [j]; omega
  have hbits := bit_of_intersection sums (multiples 2 19) (2 * j) covered (multiples_bit 2 19 j hj)
  obtain ⟨p, hp, hle, hq⟩ := sum_witness primeBits (smallPrimes 524) (2 * j) hbits
  have hprime : p.Prime := (mem_smallPrimes.mp hp).2
  have hp2 := hprime.two_le
  have heq : x - 10 - p = (2 * j - (p - 2)) + 2 := by omega
  refine ⟨p, by omega, hprime, ?_⟩
  rw [heq]
  exact prime_of_bit (by omega) hq
