import Goldbach.SieveRange3SignAuxBroadcast

namespace Goldbach.SieveRange3Sign

theorem residues_lt (d i : ℕ) : ∀ v ∈ residues d i, v < 8 := by
  induction d generalizing i with
  | zero => simp [residues]
  | succ d ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ v hv

theorem radix_residues {d i : ℕ} (hi : i < 8^d) : radix (residues d i) = i := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, residues]
  | succ d ih =>
    have hd : i / 8 < 8^d :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hi)
    rw [residues, radix_cons, ih hd, Nat.mod_add_div]

theorem digit_lt (w i : ℕ) : digit w i < 2^24 :=
  Nat.mod_lt _ (by decide)

@[simp] private theorem digit_zero (w : ℕ) : digit w 0 = w % 2^24 := by simp [digit]

private theorem digit_succ (w i : ℕ) : digit w (i+1) = digit (w / 2^24) i := by
  unfold digit
  rw [show 24*(i+1) = 24+24*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow w 24]

/-- The lanewise rule for addition needs the no-carry bound through the requested lane. -/
theorem digit_add {a b i : ℕ} (h : ∀ j ≤ i, digit a j + digit b j < 2^24) :
    digit (a+b) i = digit a i + digit b i := by
  induction i generalizing a b with
  | zero =>
    have hz := h 0 le_rfl
    simp only [digit_zero] at hz ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hz]
  | succ i ih =>
    have hz : a % 2^24 + b % 2^24 < 2^24 := by simpa using h 0 (Nat.zero_le _)
    simp only [digit_succ]
    rw [Nat.add_div_eq_of_add_mod_lt hz]
    exact ih (fun j hj => by simpa only [digit_succ] using h (j+1) (by omega))

/-- Scaling a word scales each digit up to any position with no carry. -/
theorem digit_scale {k w i : ℕ} (h : ∀ j ≤ i, k * digit w j < 2^24) :
    digit (k*w) i = k * digit w i := by
  induction i generalizing w with
  | zero =>
    have hz := h 0 le_rfl
    simp only [digit_zero] at hz ⊢
    rw [← Nat.mul_mod_mod k w, Nat.mod_eq_of_lt hz]
  | succ i ih =>
    have hz : k * (w % 2^24) < 2^24 := by simpa using h 0 (Nat.zero_le _)
    have hd : (k*w) / 2^24 = k * (w / 2^24) := by
      calc
        _ = (k*(w % 2^24) + 2^24*(k*(w / 2^24))) / 2^24 := by
          rw [← Nat.mul_left_comm k, ← Nat.mul_add, Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hz, zero_add]
    rw [digit_succ, hd, digit_succ]
    exact ih (fun j hj => by simpa only [digit_succ] using h (j+1) (by omega))

theorem digit_sum {words : List ℕ} {i : ℕ}
    (h : ∀ j ≤ i, (words.map fun w => digit w j).sum < 2^24) :
    digit words.sum i = (words.map fun w => digit w i).sum := by
  induction words generalizing i with
  | nil => simp [digit]
  | cons w words ih =>
    have ht (j : ℕ) (hj : j ≤ i) : (words.map fun w => digit w j).sum < 2^24 := by
      have hb := h j hj
      simp only [List.map_cons, List.sum_cons] at hb
      omega
    have hc (j : ℕ) (hj : j ≤ i) : digit w j + digit words.sum j < 2^24 := by
      rw [ih (fun k hk => ht k (hk.trans hj))]
      exact h j hj
    simp only [List.sum_cons, List.map_cons]
    rw [digit_add hc, ih ht]

theorem sum_map_le {α : Type} {xs : List α} {f g : α → ℕ} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sum_map_bound {α : Type} {xs : List α} {f : α → ℕ} {cap : ℕ}
    (h : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  have he : (xs.map fun _ => cap).sum = xs.length * cap := by
    induction xs with
    | nil => simp
    | cons a xs _ => simp [Nat.add_mul, Nat.add_comm]
  rw [← he]
  exact sum_map_le h

theorem units_digit {d i : ℕ} (hi : i < 8^d) : digit (units d) i = 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  apply Bool.eq_iff_iff.mpr
  by_cases hj : j < 24
  · simp only [hj, decide_true, Bool.true_and]
    rw [units, copies_at _ _ _ _ _ hj]
    simp only [Nat.testBit_one_eq_true_iff_self_eq_zero, pow_mul]
    constructor
    · rintro ⟨k, _, _, hk⟩
      omega
    · intro h
      exact ⟨i, hi, le_rfl, by simp [h]⟩
  · have hn : j ≠ 0 := by omega
    simp [hj, Nat.testBit_one_eq_true_iff_self_eq_zero, hn]

theorem units_scaled_digit {d i k : ℕ} (hi : i < 8^d) (hk : k < 2^24) :
    digit (k * units d) i = k := by
  have h (j : ℕ) (hj : j ≤ i) : digit (units d) j = 1 :=
    units_digit (hj.trans_lt hi)
  rw [digit_scale (fun j hj => by simpa only [h j hj, mul_one] using hk), h i le_rfl, mul_one]

private theorem units_high_bit {d i : ℕ} (hi : i < 8^d) :
    (units d <<< 23).testBit (24*i+23) = true := by
  have hb := congrArg (fun w : ℕ => w.testBit 0) (units_digit hi)
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show (0:ℕ) < 24 by decide, decide_true, Bool.true_and, Nat.add_zero, Nat.testBit_one_zero] at hb
  simp [Nat.testBit_shiftLeft, hb]

theorem high_bit {w i : ℕ} : w.testBit (24*i+23) = true ↔ 2^23 ≤ digit w i := by
  have hb : (digit w i).testBit 23 = w.testBit (24*i+23) := by
    simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      show (23:ℕ) < 24 by decide, decide_true, Bool.true_and]
  rw [← hb, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hd := digit_lt w i
  change digit w i / 8388608 % 2 = 1 ↔ 8388608 ≤ digit w i
  omega

private theorem threshold_bit {d i q sums : ℕ} (hi : i < 8^d) (hq : q ≤ 2^23)
    (hs : ∀ j ≤ i, digit sums j ≤ 42) :
    ((sums + (2^23-q)*units d) &&& (units d <<< 23)).testBit (24*i+23) = true ↔
      q ≤ digit sums i := by
  have hoff : 2^23-q < 2^24 := by omega
  have hd (j : ℕ) (hj : j ≤ i) : digit ((2^23-q)*units d) j = 2^23-q :=
    units_scaled_digit (hj.trans_lt hi) hoff
  have hc (j : ℕ) (hj : j ≤ i) : digit sums j + digit ((2^23-q)*units d) j < 2^24 := by
    rw [hd j hj]
    have := hs j hj
    omega
  rw [Nat.testBit_and, units_high_bit hi, Bool.and_true, high_bit, digit_add hc, hd i le_rfl]
  omega

theorem active_bit {d i n r sums : ℕ} (hi : i < 8^d) (hr : r ≤ 2^23)
    (hs : ∀ j ≤ i, digit sums j ≤ 42)
    (hlo : r+1-n ≤ digit sums i) (hhi : digit sums i < r) (_hn : 1 ≤ n) :
    (activeMask n r (units d) sums).testBit (24*i+23) = true := by
  have h₁ := (threshold_bit hi (show r+1-n ≤ 2^23 by omega) hs).mpr hlo
  have h₂ : ((sums + (2^23-r)*units d) &&& (units d <<< 23)).testBit (24*i+23) = false :=
    Bool.eq_false_iff.mpr (fun h => (not_le_of_gt hhi) ((threshold_bit hi hr hs).mp h))
  unfold activeMask
  rw [Nat.testBit_and, h₁, Nat.testBit_xor, units_high_bit hi, h₂]
  rfl

end Goldbach.SieveRange3Sign
