import Goldbach.SieveRange4SignAuxEnumeration
import Goldbach.SieveRange4SignAuxTableProof
import Goldbach.SieveRange3SignAuxLanes

/-!
# Stage 4 sign certificate: lanes, masks and the digit of a mark word

* `select` of cells and lane sums of a mark (`E`, `V'`);
* the high-bit threshold masks `geMask` and the lane-full masks `spread`;
* `markWord_digit`: the digit of `markWord` in lane `i` is `laneDigit`, the three-status value
  (sure: tile digit; absent: `80000`; straddle: `max(tile digit, 80000)`).
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign

/-! ### Selection -/

theorem select_cells4 (a : List Bool) {c e : List ℕ} (hce : c.length = e.length) :
    select a (cells4 c e) = cells4 (select a c) (select a e) := by
  induction a generalizing c e with
  | nil => rfl
  | cons flag a ih =>
    cases c with
    | nil => cases flag <;> simp [select, cells4]
    | cons v c =>
      cases e with
      | nil => simp at hce
      | cons w e =>
        have h' := ih (c := c) (e := e) (by simpa using hce)
        change select (flag::a) ((143+8*v+w) :: cells4 c e) =
          cells4 (select (flag::a) (v::c)) (select (flag::a) (w::e))
        cases flag
        · simpa only [select, Bool.false_eq_true, if_false] using h'
        · simpa only [select, if_true, cells4, List.zipWith_cons_cons] using
            congrArg (List.cons (143+8*v+w)) h'

theorem select_map {α β : Type} (f : α → β) (a : List Bool) (xs : List α) :
    (select a xs).map f = select a (xs.map f) := by
  induction a generalizing xs with
  | nil => rfl
  | cons flag a ih =>
    cases xs with
    | nil => cases flag <;> simp [select]
    | cons x xs => cases flag <;> simp [select, ih]

theorem cells4_sum {c e : List ℕ} (h : c.length = e.length) :
    (cells4 c e).sum = (c.map fun x => 143 + 8 * x).sum + e.sum := by
  induction c generalizing e with
  | nil => cases e <;> simp [cells4] at *
  | cons a c ih =>
    cases e with
    | nil => simp at h
    | cons v e =>
      have := ih (e := e) (by simpa using h)
      simp only [cells4, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at this ⊢
      omega

theorem sum_toNat (a : List Bool) : (a.map Bool.toNat).sum = a.count true := by
  induction a with
  | nil => rfl
  | cons f a ih =>
    cases f
    · simp [ih]
    · simp [ih]
      omega

theorem dot_toNat {a : List Bool} {e : List ℕ} (h : a.length = e.length) :
    dot (a.map Bool.toNat) e = (select a e).sum := by
  induction a generalizing e with
  | nil => cases e <;> simp [dot, select] at *
  | cons flag a ih =>
    cases e with
    | nil => simp at h
    | cons v e =>
      have := ih (e := e) (by simpa using h)
      cases flag <;> simp [dot, select, this]

/-- Multiplicities with one removed at the marked positions. -/
def restMult (a : List Bool) (m : List ℕ) : List ℕ := (m.zip a).map fun p => p.1 - p.2.toNat

theorem restMult_length {a : List Bool} {m : List ℕ} (h : a.length = m.length) :
    (restMult a m).length = m.length := by
  simp [restMult, List.length_zip, h]

theorem restMult_sum_le (a : List Bool) (m : List ℕ) : (restMult a m).sum ≤ m.sum := by
  induction m generalizing a with
  | nil => simp [restMult]
  | cons x m ih =>
    cases a with
    | nil => simp [restMult]
    | cons f a =>
      have := ih a
      simp only [restMult, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem dot_split {a : List Bool} {m e : List ℕ} (ham : a.length = m.length)
    (hme : m.length = e.length) (hm : ∀ x ∈ m, 1 ≤ x) :
    dot (restMult a m) e + dot (a.map Bool.toNat) e = dot m e := by
  induction m generalizing a e with
  | nil =>
    cases a <;> cases e <;> simp [restMult, dot] at *
  | cons x m ih =>
    cases a with
    | nil => simp at ham
    | cons f a =>
      cases e with
      | nil => simp at hme
      | cons v e =>
        have hx := hm x (by simp)
        have h := ih (a := a) (e := e) (by simpa using ham) (by simpa using hme)
          (fun y hy => hm y (by simp [hy]))
        simp only [restMult, List.zip_cons_cons, List.map_cons, dot] at h ⊢
        cases f
        · simp only [Bool.toNat_false, Nat.sub_zero, zero_mul, zero_add]
          omega
        · simp only [Bool.toNat_true]
          have hxx : x - 1 + 1 = x := by omega
          calc (x - 1) * v + dot (List.map (fun p => p.1 - p.2.toNat) (m.zip a)) e +
                (1 * v + dot (List.map Bool.toNat a) e)
              = ((x - 1) * v + 1 * v) + (dot (List.map (fun p => p.1 - p.2.toNat) (m.zip a)) e +
                  dot (List.map Bool.toNat a) e) := by ring
            _ = x * v + dot m e := by
              rw [h, ← Nat.add_mul, hxx]

/-! ### Threshold masks -/

theorem units_bit {d j k : ℕ} (hj : j < 8^d) (hk : k < 24) :
    (units d).testBit (24*j+k) = decide (k = 0) := by
  have hb := congrArg (fun w : ℕ => w.testBit k) (units_digit hj)
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk, decide_true,
    Bool.true_and] at hb
  rw [hb]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem units_high_bit4 {d i : ℕ} (hi : i < 8^d) :
    (units d <<< 23).testBit (24*i+23) = true := by
  have h := units_bit hi (show 0 < 24 by decide)
  rw [Nat.testBit_shiftLeft, show 24*i+23-23 = 24*i+0 by omega, h]
  simp

/-- The high bit of lane `i` of `geMask` records `q ≤ digit sums i`. -/
theorem geMask_bit {d i q S : ℕ} (hi : i < 8^d) (hq : q ≤ 2^23)
    (hs : ∀ j ≤ i, digit S j < 2^23) :
    (geMask (units d) S q).testBit (24*i+23) = true ↔ q ≤ digit S i := by
  have hoff : 2^23-q < 2^24 := by omega
  have hd (j : ℕ) (hj : j ≤ i) : digit ((2^23-q)*units d) j = 2^23-q :=
    units_scaled_digit (hj.trans_lt hi) hoff
  have hc (j : ℕ) (hj : j ≤ i) : digit S j + digit ((2^23-q)*units d) j < 2^24 := by
    rw [hd j hj]
    have := hs j hj
    omega
  unfold geMask
  rw [Nat.testBit_and, units_high_bit4 hi, Bool.and_true, high_bit, digit_add hc, hd i le_rfl]
  omega

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [digit, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 24 <;> simp [hk]

/-- `spread` turns the high bit of every lane into a full lane. -/
theorem spread_digit {d i m : ℕ} (hi : i < 8^d) :
    digit (spread (units d) m) i = if m.testBit (24*i+23) then 2^24 - 1 else 0 := by
  have hw (j : ℕ) (hj : j < 8^d) :
      digit ((m &&& (units d <<< 23)) >>> 23) j = if m.testBit (24*j+23) then 1 else 0 := by
    have key : ∀ k, k < 24 → (((m &&& (units d <<< 23)) >>> 23) >>> (24*j)).testBit k =
        (decide (k = 0) && m.testBit (24*j+23)) := by
      intro k hk
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
        show 23 + (24*j+k) - 23 = 24*j+k by omega, units_bit hj hk]
      by_cases hk0 : k = 0
      · subst hk0
        rw [show 23 + (24*j+0) = 24*j+23 by omega]
        simp
      · simp [hk0]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [digit, Nat.testBit_mod_two_pow]
    by_cases hk : k < 24
    · rw [decide_eq_true hk, Bool.true_and, key k hk]
      cases hb : m.testBit (24*j+23)
      · simp
      · apply Bool.eq_iff_iff.mpr
        simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [decide_eq_false hk, Bool.false_and]
      cases hb : m.testBit (24*j+23)
      · simp
      · have : k ≠ 0 := by omega
        apply Bool.eq_iff_iff.mpr
        simp [Nat.testBit_one_eq_true_iff_self_eq_zero, this]
  unfold spread
  rw [Nat.mul_comm, digit_scale]
  · rw [hw i hi]
    split <;> simp
  · intro j hj
    rw [hw j (hj.trans_lt hi)]
    split <;> simp

/-- Blend two words lane by lane according to a high-bit mask. -/
theorem blend_digit {d T B take i : ℕ} (hi : i < 8^d) :
    digit ((T &&& spread (units d) take) +
        (B &&& spread (units d) ((units d <<< 23) ^^^ take))) i =
      if take.testBit (24*i+23) then digit T i else digit B i := by
  have lane (k : ℕ) (hk : k < 8^d) :
      digit (T &&& spread (units d) take) k = (if take.testBit (24*k+23) then digit T k else 0) ∧
      digit (B &&& spread (units d) ((units d <<< 23) ^^^ take)) k =
        (if take.testBit (24*k+23) then 0 else digit B k) := by
    have hT := digit_lt T k
    have hB := digit_lt B k
    have hx : ((units d <<< 23) ^^^ take).testBit (24*k+23) = !take.testBit (24*k+23) := by
      rw [Nat.testBit_xor, units_high_bit4 hk]
      cases take.testBit (24*k+23) <;> rfl
    rw [digit_and, digit_and, spread_digit hk, spread_digit hk, hx]
    cases hb : take.testBit (24*k+23)
    · simp [Nat.and_two_pow_sub_one_of_lt_two_pow hB]
    · simp [Nat.and_two_pow_sub_one_of_lt_two_pow hT]
  have hc (k : ℕ) (hk : k ≤ i) :
      digit (T &&& spread (units d) take) k +
        digit (B &&& spread (units d) ((units d <<< 23) ^^^ take)) k < 2^24 := by
    obtain ⟨h1, h2⟩ := lane k (hk.trans_lt hi)
    rw [h1, h2]
    have hT := digit_lt T k
    have hB := digit_lt B k
    cases take.testBit (24*k+23) <;> simp <;> omega
  rw [digit_add hc]
  obtain ⟨h1, h2⟩ := lane i hi
  rw [h1, h2]
  cases take.testBit (24*i+23) <;> simp

/-! ### The three-status digit -/

/-- The digit of a mark in a lane: sure `Td`, absent `80000`, straddle `max Td 80000`. -/
def laneDigit (Td C j n r E V : ℕ) : ℕ :=
  if E + C + j ≤ 572 ∨ r + C ≤ 572 + V then Td
  else if 572 ≤ C + E ∨ 572 + n + V ≤ r + C + j then 80000
  else max Td 80000

theorem laneDigit_le (Td C j n r E V : ℕ) : laneDigit Td C j n r E V ≤ max Td 80000 := by
  unfold laneDigit
  split_ifs <;> omega

/-- The lanes of `markWord` that keep the tile digit. -/
def takeMask (U T E V C j n r : ℕ) : ℕ :=
  let all := U <<< 23
  let sure := (all ^^^ geMask U E (573 - j - C)) ||| geMask U V (r + C - 572)
  let gone := geMask U E (572 - C) ||| (all ^^^ geMask U V (r + C + j + 1 - (572 + n)))
  sure ||| (geMask U T 80000 &&& (all ^^^ gone))

theorem markWord_eq (U T E V C j n r : ℕ) :
    markWord U T E V C j n r =
      (T &&& spread U (takeMask U T E V C j n r)) +
        ((80000 * U) &&& spread U ((U <<< 23) ^^^ takeMask U T E V C j n r)) := rfl

theorem takeMask_bit {d T E V C j n r : ℕ}
    (hT : ∀ k < 8^d, digit T k < 2^23) (hE : ∀ k < 8^d, digit E k ≤ 42)
    (hV : ∀ k < 8^d, digit V k ≤ 42) (hbig : C + r + j + n < 2^22)
    {i : ℕ} (hi : i < 8^d) :
    (takeMask (units d) T E V C j n r).testBit (24*i+23) = true ↔
      ((digit E i + C + j ≤ 572 ∨ r + C ≤ 572 + digit V i) ∨
        (80000 ≤ digit T i ∧ ¬ (572 ≤ C + digit E i ∨ 572 + n + digit V i ≤ r + C + j))) := by
  have hq : ∀ q, q ≤ 2^23 → ∀ S : ℕ, (∀ k < 8^d, digit S k < 2^23) →
      (geMask (units d) S q).testBit (24*i+23) = decide (q ≤ digit S i) := by
    intro q hq S hS
    apply Bool.eq_iff_iff.mpr
    rw [geMask_bit hi hq (fun j hj => hS j (hj.trans_lt hi))]
    simp
  have hE' : ∀ k < 8^d, digit E k < 2^23 := fun k hk => by have := hE k hk; omega
  have hV' : ∀ k < 8^d, digit V k < 2^23 := fun k hk => by have := hV k hk; omega
  have hall := units_high_bit4 hi
  have b1 := hq (573 - j - C) (by omega) E hE'
  have b2 := hq (r + C - 572) (by omega) V hV'
  have b3 := hq (572 - C) (by omega) E hE'
  have b4 := hq (r + C + j + 1 - (572 + n)) (by omega) V hV'
  have b5 := hq 80000 (by omega) T hT
  unfold takeMask
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hall, b1, b2, b3, b4, b5]
  simp
  omega

theorem markWord_digit {d T E V C j n r : ℕ}
    (hT : ∀ k < 8^d, digit T k < 2^23) (hE : ∀ k < 8^d, digit E k ≤ 42)
    (hV : ∀ k < 8^d, digit V k ≤ 42) (hbig : C + r + j + n < 2^22)
    {i : ℕ} (hi : i < 8^d) :
    digit (markWord (units d) T E V C j n r) i =
      laneDigit (digit T i) C j n r (digit E i) (digit V i) := by
  rw [markWord_eq, blend_digit hi, units_scaled_digit hi (by norm_num : 80000 < 2^24)]
  have htb := takeMask_bit hT hE hV hbig hi
  generalize (takeMask (units d) T E V C j n r).testBit (24*i+23) = tb at htb ⊢
  unfold laneDigit
  by_cases h1 : digit E i + C + j ≤ 572 ∨ r + C ≤ 572 + digit V i
  · rw [if_pos (htb.mpr (Or.inl h1)), if_pos h1]
  · by_cases h2 : 572 ≤ C + digit E i ∨ 572 + n + digit V i ≤ r + C + j
    · have : ¬ tb = true := fun h => by have := htb.mp h; omega
      rw [if_neg this, if_neg h1, if_pos h2]
    · by_cases h3 : 80000 ≤ digit T i
      · rw [if_pos (htb.mpr (Or.inr ⟨h3, h2⟩)), if_neg h1, if_neg h2]
        omega
      · have : ¬ tb = true := fun h => by have := htb.mp h; omega
        rw [if_neg this, if_neg h1, if_neg h2]
        omega

end Goldbach.SieveRange4Sign
