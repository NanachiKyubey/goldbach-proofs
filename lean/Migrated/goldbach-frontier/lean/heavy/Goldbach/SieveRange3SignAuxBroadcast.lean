import Goldbach.SieveRange3SignAuxPackedData
import Goldbach.SieveRange3SignAuxTableProof

namespace Goldbach.SieveRange3Sign

theorem copies_at (v stride n k r : ℕ) (hr : r < stride) :
    (copies v stride n).testBit (stride * k + r) = true ↔
      ∃ j, j < 2^n ∧ j ≤ k ∧ v.testBit (stride * (k - j) + r) = true := by
  induction n generalizing k with
  | zero =>
    simp only [copies, pow_zero]
    constructor
    · intro h
      exact ⟨0, by decide, Nat.zero_le _, by simpa using h⟩
    · rintro ⟨j, hj, _, h⟩
      have : j = 0 := by omega
      simpa [this] using h
  | succ n ih =>
    have off : stride * 2^n ≤ stride * k + r ↔ 2^n ≤ k := by
      constructor
      · intro h
        by_contra! h'
        have hh := Nat.mul_le_mul_left stride (show k + 1 ≤ 2^n by omega)
        rw [Nat.mul_add, Nat.mul_one] at hh
        omega
      · intro h
        exact (Nat.mul_le_mul_left stride h).trans (Nat.le_add_right _ _)
    simp only [copies, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, off, ih, pow_succ]
    by_cases hk : 2^n ≤ k
    · have index : stride * k + r - stride * 2^n = stride * (k - 2^n) + r := by
        rw [Nat.mul_sub_left_distrib]
        have hm := Nat.mul_le_mul_left stride hk
        omega
      simp only [hk, true_and, index, ih]
      constructor
      · rintro (⟨j, hj, hjk, hv⟩ | ⟨j, hj, hjk, hv⟩)
        · exact ⟨j, by omega, hjk, hv⟩
        · refine ⟨2^n + j, by omega, by omega, ?_⟩
          simpa only [Nat.sub_sub] using hv
      · rintro ⟨j, hj, hjk, hv⟩
        by_cases hj' : j < 2^n
        · exact Or.inl ⟨j, hj', hjk, hv⟩
        · refine Or.inr ⟨j - 2^n, by omega, by omega, ?_⟩
          have he : k - 2^n - (j - 2^n) = k - j := by omega
          simpa only [he] using hv
    · simp only [hk, false_and, or_false]
      constructor
      · rintro ⟨j, hj, hjk, hv⟩
        exact ⟨j, by omega, hjk, hv⟩
      · rintro ⟨j, hj, hjk, hv⟩
        exact ⟨j, by omega, hjk, hv⟩

private theorem upperSeed_at (w i : ℕ) :
    (((1 <<< w) - 1) <<< w : ℕ).testBit i = decide (w ≤ i ∧ i < 2 * w) := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  omega

private theorem upperMask_at (w n k r : ℕ) (hr : r < 16 * w) :
    (copies (((1 <<< w) - 1) <<< w) (16 * w) n).testBit (16 * w * k + r) =
      decide (k < 2^n ∧ w ≤ r ∧ r < 2 * w) := by
  apply Bool.eq_iff_iff.mpr
  rw [copies_at _ _ _ _ _ hr]
  simp only [upperSeed_at, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hjk, hlo, hhi⟩
    have he : k - j = 0 := by
      by_contra! hn
      have hm := Nat.mul_le_mul_left (16 * w) (show 1 ≤ k - j by omega)
      rw [Nat.mul_one] at hm
      omega
    have : j = k := by omega
    subst j
    simpa using And.intro hj (And.intro hlo hhi)
  · rintro ⟨hk, hlo, hhi⟩
    exact ⟨k, hk, le_rfl, by simpa using hlo, by simpa using hhi⟩

/-- Live chunks have width `w` and their starts are `8*w` bits apart. -/
private def Strided (source word w count : ℕ) : Prop :=
  ∀ k r, r < 8 * w →
    word.testBit (8 * w * k + r) =
      if k < count ∧ r < w then source.testBit (w * k + r) else false

private theorem stretch_step {source v w n : ℕ} (h : Strided source v (2*w) (2^n)) :
    Strided source ((v ^^^ upperHalf v w n) ||| (upperHalf v w n <<< (7*w)))
      w (2^(n + 1)) := by
  let hi := upperHalf v w n
  have orig (k r : ℕ) (hr : r < 16*w) :
      v.testBit (16*w*k+r) =
        if k < 2^n ∧ r < 2*w then source.testBit (2*w*k+r) else false := by
    simpa only [← Nat.mul_assoc, show (8:ℕ)*2 = 16 by rfl] using
      h k r (by omega)
  have high (k r : ℕ) (hr : r < 16*w) :
      hi.testBit (16*w*k+r) =
        if k < 2^n ∧ w ≤ r ∧ r < 2*w then source.testBit (2*w*k+r) else false := by
    rw [show hi = upperHalf v w n from rfl, upperHalf, Nat.testBit_and, orig k r hr,
      upperMask_at w n k r hr]
    by_cases h' : k < 2^n ∧ w ≤ r ∧ r < 2*w
    · have ho : k < 2^n ∧ r < 2*w := ⟨h'.1, h'.2.2⟩
      rw [if_pos ho, if_pos h', decide_eq_true h']
      simp
    · simp [h']
  have stay (k r : ℕ) (hr : r < 16*w) :
      (v ^^^ hi).testBit (16*w*k+r) =
        if k < 2^n ∧ r < w then source.testBit (2*w*k+r) else false := by
    rw [Nat.testBit_xor, orig k r hr, high k r hr]
    by_cases ho : k < 2^n ∧ r < 2*w
    · by_cases hs : r < w
      · have hn : ¬ (k < 2^n ∧ w ≤ r ∧ r < 2*w) := by omega
        rw [if_pos ho, if_neg hn, if_pos ⟨ho.1, hs⟩]
        simp
      · have hh : k < 2^n ∧ w ≤ r ∧ r < 2*w := ⟨ho.1, by omega, ho.2⟩
        simp [ho, hs, hh]
    · have hn : ¬ (k < 2^n ∧ r < w) := by omega
      have hh : ¬ (k < 2^n ∧ w ≤ r ∧ r < 2*w) := by omega
      simp [ho, hn, hh]
  intro k r hr
  change ((v ^^^ hi) ||| (hi <<< (7*w))).testBit (8*w*k+r) = _
  have parity : (∃ p, k = 2*p) ∨ (∃ p, k = 2*p+1) := by
    by_cases h' : k % 2 = 0
    · exact Or.inl ⟨k/2, by omega⟩
    · exact Or.inr ⟨k/2, by omega⟩
  rcases parity with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [show 8*w*(2*p)+r = 16*w*p+r by ring, Nat.testBit_or, stay p r (by omega)]
    have hs : (hi <<< (7*w)).testBit (16*w*p+r) = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hr' : 7*w ≤ r
      · have he : 16*w*p+r-7*w = 16*w*p+(r-7*w) := by omega
        rw [he, high p (r-7*w) (by omega)]
        have hn : ¬ (p < 2^n ∧ w ≤ r-7*w ∧ r-7*w < 2*w) := by omega
        simp [hn]
      · cases p with
        | zero => simp [show ¬ (7*w ≤ r) from hr']
        | succ p =>
          have he : 16*w*(p+1)+r-7*w = 16*w*p+(9*w+r) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega
          rw [he, high p (9*w+r) (by omega)]
          have hn : ¬ (p < 2^n ∧ w ≤ 9*w+r ∧ 9*w+r < 2*w) := by omega
          simp [hn]
    rw [hs]
    have hc : 2*p < 2^(n+1) ↔ p < 2^n := by rw [pow_succ]; omega
    simp [hc, show w*(2*p)+r = 2*w*p+r by ring]
  · rw [show 8*w*(2*p+1)+r = 16*w*p+(8*w+r) by ring, Nat.testBit_or,
      stay p (8*w+r) (by omega), Nat.testBit_shiftLeft]
    have hs : 7*w ≤ 16*w*p+(8*w+r) := by omega
    have he : 16*w*p+(8*w+r)-7*w = 16*w*p+(w+r) := by omega
    rw [he, high p (w+r) (by omega)]
    have hc : 2*p+1 < 2^(n+1) ↔ p < 2^n := by rw [pow_succ]; omega
    have hstay : ¬ (p < 2^n ∧ 8*w+r < w) := by omega
    have hh : w+r < 2*w ↔ r < w := by omega
    simp [hs, hc, hstay, hh, show w*(2*p+1)+r = 2*w*p+(w+r) by ring]

private theorem stretch_spec (stride bits parents source v : ℕ)
    (h : Strided source v (stride * 2^bits) (2^parents)) :
    Strided source (stretch stride bits parents v) stride (2^(parents+bits)) := by
  induction bits generalizing parents v with
  | zero => simpa [stretch] using h
  | succ bits ih =>
    rw [show stride * 2^(bits+1) = 2 * (stride * 2^bits) by rw [pow_succ]; ring] at h
    rw [stretch]
    simpa only [show parents+1+bits = parents+(bits+1) by omega] using
      ih (parents+1) _ (stretch_step h)

private theorem start_strided (source width : ℕ) :
    Strided source (source % 2^width) width 1 := by
  intro k r hr
  rw [Nat.testBit_mod_two_pow]
  cases k with
  | zero => simp
  | succ k =>
    have hg : ¬ (8*width*(k+1)+r < width) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    simp [hg]

theorem insertChunks_at (word : ℕ) {stride bits k t i : ℕ}
    (hk : k < 2^bits) (ht : t < 8) (hi : i < stride) :
    (insertChunks stride bits word).testBit (stride*(8*k+t)+i) =
      word.testBit (stride*k+i) := by
  let spaced := stretch stride bits 0 (word % 2^(stride * 2^bits))
  have hsp : Strided word spaced stride (2^bits) := by
    simpa only [pow_zero, zero_add] using
      stretch_spec stride bits 0 word _ (start_strided word (stride*2^bits))
  change (copies spaced stride 3).testBit (stride*(8*k+t)+i) = _
  apply Bool.eq_iff_iff.mpr
  rw [copies_at _ _ _ _ _ hi]
  constructor
  · rintro ⟨j, hj, hjk, hbit⟩
    let a := 8*k+t-j
    have hd : a = 8*(a/8)+a%8 := by omega
    have he : stride*a+i = 8*stride*(a/8)+(stride*(a%8)+i) := by
      calc
        _ = stride*(8*(a/8)+a%8)+i := congrArg (fun v => stride*v+i) hd
        _ = _ := by ring
    have hm := Nat.mul_le_mul_left stride (show a%8+1 ≤ 8 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hpos : stride*(a%8)+i < 8*stride := by rw [Nat.mul_comm 8]; omega
    change spaced.testBit (stride*a+i) = true at hbit
    rw [he, hsp (a/8) (stride*(a%8)+i) hpos] at hbit
    split at hbit
    next h =>
      have hz : a%8 = 0 := by
        by_contra! hn
        have hh := Nat.mul_le_mul_left stride (show 1 ≤ a%8 by omega)
        rw [Nat.mul_one] at hh
        exact (Nat.not_lt_of_ge (hh.trans (Nat.le_add_right _ _))) h.2
      have htj : j = t := by
        change 8*k+t-j = 8*((8*k+t-j)/8)+(8*k+t-j)%8 at hd
        change (8*k+t-j)%8 = 0 at hz
        omega
      have ha : a = 8*k := by dsimp [a]; omega
      have hdiv : a/8 = k := by rw [ha]; omega
      simpa [hdiv, hz] using hbit
    next => contradiction
  · intro hbit
    refine ⟨t, by simpa using ht, by omega, ?_⟩
    have he : stride*(8*k+t-t)+i = 8*stride*k+i := by
      rw [Nat.add_sub_cancel]
      ring
    rw [he, hsp k i (by omega)]
    simp [hk, hi, hbit]

theorem insertAxis_digit (word : ℕ) {before after : List ℕ} {t : ℕ}
    (hb : ∀ v ∈ before, v < 8) (ha : ∀ v ∈ after, v < 8) (ht : t < 8) :
    digit (insertAxis before.length after.length word) (radix (before ++ t :: after)) =
      digit word (radix (before ++ after)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 24
  · simp only [hi, decide_true, Bool.true_and]
    have hk : radix after < 2^(3*after.length) := by
      rw [pow_mul]
      exact radix_lt ha
    have hsmall : 24*radix before+i < 24*8^before.length := by
      have hr := radix_lt hb
      omega
    rw [radix_append, radix_append, radix_cons]
    rw [show 24*(radix before+8^before.length*(t+8*radix after))+i =
        (24*8^before.length)*(8*radix after+t)+(24*radix before+i) by ring,
      show 24*(radix before+8^before.length*radix after)+i =
        (24*8^before.length)*radix after+(24*radix before+i) by ring]
    exact insertChunks_at word hk ht hsmall
  · simp [hi]

end Goldbach.SieveRange3Sign
