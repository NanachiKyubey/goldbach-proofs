import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
Cut lemma `L-goldbach-cut-aeb44c032e36f43f6c81b588`: on the upper half of a sparse-weight slice of
base-`b` digital numbers, the number of two-Chen exceptions is power-sparse in the slice size.

Method.  For base `b >= 3` the upper half of the slice is empty: all digits `<= 1` force
`x <= (b^k - 1)/(b - 1) <= b^k/2`, with equality only for `b = 3` and the all-ones pattern, whose
weight `k` is excluded by `4j <= 3k`.  For base 2 the slice has at least `C(k-1, j-1)` elements
(bijection with `(j-1)`-subsets of the low digits), `j - 1` lies between `n/4` and `n - n/4` where
`n = k - 1`, and `C(n, n/4) * 3^(n - n/4) * (n+1) >= 4^n`.  Together with the ambient exceptional-set
bound `E(X)^5 <= X^4` of `Conjectures.Goldbach.BinaryShiftExceptionUnion` this yields
`e^100 <= 2^1700 * s^99`, i.e. `e <= 2^17 * (1 + s)^(99/100)` for `e` exceptions in a slice of size `s`.

The digit lemmas were adapted from fleet proofs of the sibling cut lemmas; the sharp binomial
estimate and the numeric endgame were developed for this file.
-/


namespace Conjectures.Cuts.Taskaeb44c032e36f43f6c81b588_aux



private lemma step_up (n i : ℕ) (h : 3 * (i + 1) ≤ n - i) :
    n.choose i * 3 ^ (n - i) ≤ n.choose (i + 1) * 3 ^ (n - (i + 1)) := by
  have h1 : n - (i + 1) + 1 = n - i := by omega
  have h2 : 3 ^ (n - i) = 3 ^ (n - (i + 1)) * 3 := by rw [← h1, pow_succ]
  have key : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) := Nat.choose_succ_right_eq n i
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i + 1)
  calc n.choose i * 3 ^ (n - i) * (i + 1)
      = (n.choose i * (3 * (i + 1))) * 3 ^ (n - (i + 1)) := by rw [h2]; ring
    _ ≤ (n.choose i * (n - i)) * 3 ^ (n - (i + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (n.choose (i + 1) * (i + 1)) * 3 ^ (n - (i + 1)) := by rw [key]
    _ = n.choose (i + 1) * 3 ^ (n - (i + 1)) * (i + 1) := by ring

private lemma step_down (n i : ℕ) (hi : i < n) (h : n - i ≤ 3 * (i + 1)) :
    n.choose (i + 1) * 3 ^ (n - (i + 1)) ≤ n.choose i * 3 ^ (n - i) := by
  have h1 : n - (i + 1) + 1 = n - i := by omega
  have h2 : 3 ^ (n - i) = 3 ^ (n - (i + 1)) * 3 := by rw [← h1, pow_succ]
  have key : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) := Nat.choose_succ_right_eq n i
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i + 1)
  calc n.choose (i + 1) * 3 ^ (n - (i + 1)) * (i + 1)
      = (n.choose (i + 1) * (i + 1)) * 3 ^ (n - (i + 1)) := by ring
    _ = (n.choose i * (n - i)) * 3 ^ (n - (i + 1)) := by rw [key]
    _ ≤ (n.choose i * (3 * (i + 1))) * 3 ^ (n - (i + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = n.choose i * 3 ^ (n - i) * (i + 1) := by rw [h2]; ring

private lemma le_peak (n : ℕ) : ∀ i ≤ n,
    n.choose i * 3 ^ (n - i) ≤ n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4) := by
  have hd : 4 * ((n + 1) / 4) + (n + 1) % 4 = n + 1 := Nat.div_add_mod (n + 1) 4
  have hm : (n + 1) % 4 < 4 := Nat.mod_lt (n + 1) (by norm_num)
  have up : ∀ j i, i ≤ j → j ≤ (n + 1) / 4 →
      n.choose i * 3 ^ (n - i) ≤ n.choose j * 3 ^ (n - j) := by
    intro j
    induction j with
    | zero =>
      intro i hi _
      have h0 : i = 0 := by omega
      rw [h0]
    | succ j ih =>
      intro i hi hj
      have hstep : n.choose j * 3 ^ (n - j) ≤ n.choose (j + 1) * 3 ^ (n - (j + 1)) :=
        step_up n j (by omega)
      rcases Nat.eq_or_lt_of_le hi with heq | hlt
      · rw [heq]
      · exact (ih i (by omega) (by omega)).trans hstep
  have down : ∀ i, i ≤ n → (n + 1) / 4 ≤ i →
      n.choose i * 3 ^ (n - i) ≤ n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4) := by
    intro i
    induction i with
    | zero =>
      intro _ h
      have h0 : (n + 1) / 4 = 0 := by omega
      rw [h0]
    | succ i ih =>
      intro hin h
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · exact (step_down n i (by omega) (by omega)).trans (ih (by omega) (by omega))
  intro i hin
  rcases le_or_gt i ((n + 1) / 4) with h | h
  · exact up ((n + 1) / 4) i h le_rfl
  · exact down i hin (by omega)

/-- Sharp-ish lower bound: `C(n, ⌊n/4⌋) · 3^(n-⌊n/4⌋) · (n+1) ≥ 4^n`. -/
theorem choose_quarter (n : ℕ) : n.choose (n / 4) * 3 ^ (n - n / 4) * (n + 1) ≥ 4 ^ n := by
  have hsum : (∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ (n - i)) = 4 ^ n := by
    calc (∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ (n - i))
        = ∑ i ∈ Finset.range (n + 1), 1 ^ i * 3 ^ (n - i) * n.choose i :=
          Finset.sum_congr rfl (fun i _ => by rw [one_pow, one_mul, mul_comm])
      _ = (1 + 3) ^ n := (add_pow 1 3 n).symm
      _ = 4 ^ n := by norm_num
  have hle : (∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ (n - i)) ≤
      (n + 1) * (n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4)) := by
    calc (∑ i ∈ Finset.range (n + 1), n.choose i * 3 ^ (n - i))
        ≤ ∑ i ∈ Finset.range (n + 1),
            (n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4)) :=
          Finset.sum_le_sum (fun i hi => le_peak n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = (n + 1) * (n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4)) := by simp
  rw [hsum] at hle
  have hq : n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4) ≤
      n.choose (n / 4) * 3 ^ (n - n / 4) := by
    have hmod : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · exact le_of_eq (by rw [show (n + 1) / 4 = n / 4 by omega])
    · exact le_of_eq (by rw [show (n + 1) / 4 = n / 4 by omega])
    · exact le_of_eq (by rw [show (n + 1) / 4 = n / 4 by omega])
    · rw [show (n + 1) / 4 = n / 4 + 1 by omega]
      exact step_down n (n / 4) (by omega) (by omega)
  calc 4 ^ n ≤ (n + 1) * (n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4)) := hle
    _ = (n.choose ((n + 1) / 4) * 3 ^ (n - (n + 1) / 4)) * (n + 1) := by ring
    _ ≤ (n.choose (n / 4) * 3 ^ (n - n / 4)) * (n + 1) := Nat.mul_le_mul_right _ hq
    _ = n.choose (n / 4) * 3 ^ (n - n / 4) * (n + 1) := by ring

/-- Monotonicity of the binomial coefficients between `⌊n/4⌋` and `n - ⌊n/4⌋`. -/
theorem choose_ge_quarter (n m : ℕ) (h1 : n / 4 ≤ m) (h2 : m ≤ n - n / 4) :
    n.choose (n / 4) ≤ n.choose m := by
  have hd4 : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hm4 : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have hd2 : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hm2 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have key : ∀ t q, q ≤ t → t ≤ n / 2 → n.choose q ≤ n.choose t := by
    intro t
    induction t with
    | zero =>
      intro q hq _
      have h0 : q = 0 := by omega
      rw [h0]
    | succ t ih =>
      intro q hq ht
      rcases Nat.eq_or_lt_of_le hq with heq | hlt
      · rw [heq]
      · have hstep : n.choose t ≤ n.choose (t + 1) :=
          Nat.choose_le_succ_of_lt_half_left (by omega)
        exact (ih q (by omega) (by omega)).trans hstep
  rcases le_or_gt m (n / 2) with hm | hm
  · exact key m (n / 4) h1 hm
  · have hmle : m ≤ n := by omega
    refine (key (n - m) (n / 4) (by omega) (by omega)).trans_eq ?_
    exact Nat.choose_symm hmle

theorem three_pow_297 : 3 ^ 297 ≤ 2 ^ 471 := by decide

/-- `n + 1 ≤ 2^(⌊n/512⌋) · 2^10` for every `n` (linear beats logarithmic with a tiny slope). -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ (n / 512) * 2 ^ 10 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 1023
    · have h1 : n + 1 ≤ 2 ^ 10 := by omega
      have h2 : 1 ≤ 2 ^ (n / 512) := Nat.one_le_pow _ _ (by norm_num)
      calc n + 1 ≤ 2 ^ 10 := h1
        _ = 1 * 2 ^ 10 := by ring
        _ ≤ 2 ^ (n / 512) * 2 ^ 10 := Nat.mul_le_mul_right _ h2
    · have hn' : 1023 ≤ n := by omega
      have hsub : n - 512 + 512 = n := by omega
      have hdiv : (n - 512 + 512) / 512 = (n - 512) / 512 + 1 := by omega
      have ih' : n - 512 + 1 ≤ 2 ^ ((n - 512) / 512) * 2 ^ 10 := ih (n - 512) (by omega)
      calc n + 1 ≤ 2 * (n - 512 + 1) := by omega
        _ ≤ 2 * (2 ^ ((n - 512) / 512) * 2 ^ 10) := Nat.mul_le_mul_left _ ih'
        _ = 2 ^ ((n - 512) / 512 + 1) * 2 ^ 10 := by rw [pow_succ]; ring
        _ = 2 ^ (n / 512) * 2 ^ 10 := by rw [← hdiv, hsub]

theorem pow_five_add (a b : ℕ) : (a + b) ^ 5 ≤ 32 * (a ^ 5 + b ^ 5) := by
  rcases le_total a b with h | h
  · have hab : a + b ≤ 2 * b := by omega
    calc (a + b) ^ 5 ≤ (2 * b) ^ 5 := Nat.pow_le_pow_left hab 5
      _ = 32 * b ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) :=
          Nat.mul_le_mul_left 32 (Nat.le_add_left (b ^ 5) (a ^ 5))
  · have hab : a + b ≤ 2 * a := by omega
    calc (a + b) ^ 5 ≤ (2 * a) ^ 5 := Nat.pow_le_pow_left hab 5
      _ = 32 * a ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) :=
          Nat.mul_le_mul_left 32 (Nat.le_add_right (a ^ 5) (b ^ 5))



/-! ### Goldbach representation count -/

def gcount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

lemma gcount_eq_zero {m : ℕ}
    (h : ¬ ∃ p ∈ Finset.range (m + 1), Nat.Prime p ∧ Nat.Prime (m - p)) : gcount m = 0 := by
  unfold gcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact fun hc => h ⟨p, hp, hc⟩

lemma ambient_five (X₀ : ℕ)
    (hX₀ : ∀ X ≥ X₀, let L := Nat.log 2 X / 2;
      let E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
        0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card);
      E.card ^ 5 ≤ X ^ 4)
    (n : ℕ) (hX : X₀ ≤ 2 ^ n) (hX4 : 4 ≤ 2 ^ n) :
    ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun m => Even m ∧ gcount m = 0)).card ^ 5
      ≤ 64 * 16 ^ n := by
  have h2X : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
  set L := Nat.log 2 (2 ^ n) / 2
  set E := (Finset.Ico (2 ^ n) (2 * 2 ^ n)).filter (fun n => Even n ∧
      0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card)
  have h5 : E.card ^ 5 ≤ (2 ^ n) ^ 4 := hX₀ (2 ^ n) hX
  set T := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun m => Even m ∧ gcount m = 0)
  have hlog : 2 ≤ Nat.log 2 (2 ^ n) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hL : 1 ≤ L := by omega
  have hT1 : (T.filter (fun m => m + 2 < 2 ^ (n + 1))).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
    · intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIco, hev, hg⟩ := Finset.mem_filter.mp hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Ico.mp hmIco
      obtain ⟨r, hr⟩ := hev
      have hmem1 : m + 2 ∈ Finset.Ico (2 ^ n) (2 * 2 ^ n) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hev2 : Even (m + 2) := ⟨r + 1, by omega⟩
      refine Finset.mem_filter.mpr ⟨hmem1, hev2, ?_⟩
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩⟩
      show gcount (m + 2 - 2 ^ 1) = 0
      have hsub : m + 2 - 2 ^ 1 = m := by omega
      rw [hsub]
      exact hg
    · intro a _ b _ hab
      dsimp only at hab
      omega
  have hT2 : (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card ≤ 2 := by
    have hsub : T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1)) ⊆
        Finset.Icc (2 ^ (n + 1) - 2) (2 ^ (n + 1) - 1) := by
      intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIco, _, _⟩ := Finset.mem_filter.mp hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Ico.mp hmIco
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card
        ≤ (Finset.Icc (2 ^ (n + 1) - 2) (2 ^ (n + 1) - 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Nat.card_Icc]; omega
  have hcard : T.card ≤ E.card + 2 := by
    have hsplit : (T.filter (fun m => m + 2 < 2 ^ (n + 1))).card +
        (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (fun m => m + 2 < 2 ^ (n + 1))
    omega
  have hn2 : 2 ≤ n := by
    by_contra h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num at hX4
  have hX4eq : (2 ^ n) ^ 4 = 16 ^ n := by
    have h1 : (2 ^ n) ^ 4 = 2 ^ (n * 4) := (pow_mul 2 n 4).symm
    have h2 : (16 : ℕ) ^ n = 2 ^ (4 * n) := by rw [show (16 : ℕ) = 2 ^ 4 from rfl, pow_mul]
    rw [h1, h2, Nat.mul_comm]
  have h243 : (3 : ℕ) ^ 5 ≤ 16 ^ n := by
    have : (3 : ℕ) ^ 5 = 243 := by norm_num
    rw [this]
    have h16 : (16 : ℕ) ^ 2 ≤ 16 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    norm_num at h16
    omega
  show T.card ^ 5 ≤ 64 * 16 ^ n
  calc T.card ^ 5 ≤ (E.card + 2) ^ 5 := Nat.pow_le_pow_left hcard 5
    _ ≤ (E.card + 3) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ 32 * (E.card ^ 5 + 3 ^ 5) := pow_five_add E.card 3
    _ ≤ 32 * ((2 ^ n) ^ 4 + 16 ^ n) := Nat.mul_le_mul_left 32 (Nat.add_le_add h5 h243)
    _ = 64 * 16 ^ n := by rw [hX4eq]; ring






/-- `n % (m * d) = (n / m % d) * m + n % m` for `0 < m`. -/
theorem mod_mul_split (n m d : ℕ) (hm : 0 < m) :
    n % (m * d) = (n / m % d) * m + n % m := by
  have hb : n % m < m := Nat.mod_lt _ hm
  have h1 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have h2 : n / m = d * ((n / m) / d) + (n / m) % d := (Nat.div_add_mod (n / m) d).symm
  have h2' : m * (n / m) + n % m = m * (d * ((n / m) / d) + (n / m) % d) + n % m :=
    congrArg (fun t => m * t + n % m) h2
  have hn : n = ((n / m) % d * m + n % m) + (m * d) * ((n / m) / d) := by
    calc n = m * (n / m) + n % m := h1
      _ = m * (d * ((n / m) / d) + (n / m) % d) + n % m := h2'
      _ = ((n / m) % d * m + n % m) + (m * d) * ((n / m) / d) := by ring
  have hmod : n % (m * d) = ((n / m) % d * m + n % m) % (m * d) := by
    conv_lhs => rw [hn]
    exact Nat.add_mul_mod_self_left ((n / m) % d * m + n % m) (m * d) ((n / m) / d)
  rw [hmod]
  by_cases hd : d = 0
  · subst hd; simp
  · have hq : (n / m) % d < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd)
    have hlt : (n / m) % d * m + n % m < m * d := by
      calc (n / m) % d * m + n % m < (n / m) % d * m + m := Nat.add_lt_add_left hb _
        _ = ((n / m) % d + 1) * m := by ring
        _ ≤ d * m := Nat.mul_le_mul_right m (by omega)
        _ = m * d := Nat.mul_comm d m
    exact Nat.mod_eq_of_lt hlt

/-- Low-digit reconstruction: the weighted digit sum over `Fin k` equals the residue mod `b^k`. -/
theorem digit_sum (b n : ℕ) (hb : 2 ≤ b) :
    ∀ k : ℕ, ∑ i : Fin k, n / b ^ (i : ℕ) % b * b ^ (i : ℕ) = n % b ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 0 < b ^ k := pow_pos (by omega) k
    have hstep := mod_mul_split n (b ^ k) b hpos
    have hpk : b ^ k * b = b ^ (k + 1) := (pow_succ b k).symm
    rw [hpk] at hstep
    omega

/-! ### The upper half is empty for `b ≥ 3` and `4j ≤ 3k` -/

/-- `(b - 1) * (∑ i ∈ range k, b ^ i) + 1 = b ^ k`. -/
theorem geom_key (b k : ℕ) (hb : 2 ≤ b) :
    (b - 1) * (∑ i ∈ Finset.range k, b ^ i) + 1 = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (b - 1) * ((∑ i ∈ Finset.range k, b ^ i) + b ^ k) + 1
        = ((b - 1) * (∑ i ∈ Finset.range k, b ^ i) + 1) + (b - 1) * b ^ k := by ring
      _ = b ^ k + (b - 1) * b ^ k := by rw [ih]
      _ = b ^ k * ((b - 1) + 1) := by ring
      _ = b ^ k * b := by rw [Nat.sub_add_cancel (by omega)]
      _ = b ^ (k + 1) := (pow_succ b k).symm

/-- For base `b ≥ 3` the slice of numbers in the upper half of `[0, b^k)` with all digits ≤ 1 and
exactly `j` digits equal to 1 is empty as soon as `4j ≤ 3k` (the only number that reaches the upper
half is the all-ones pattern, whose weight is `k`). -/
theorem slice_empty (b k j : ℕ) (hb : 3 ≤ b) (hk : 1 ≤ k) (hj : 4 * j ≤ 3 * k) :
    {x9 ∈ Finset.Ico (b ^ k / 2) (b ^ k) |
      (∀ x10 < k, x9 / b ^ x10 % b ≤ 1) ∧
      {x10 ∈ Finset.range k | x9 / b ^ x10 % b = 1}.card = j} = ∅ := by
  ext x9
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hlo, hhi⟩, hd, hcard⟩
  set S := ∑ i ∈ Finset.range k, b ^ i
  have hkey : (b - 1) * S + 1 = b ^ k := geom_key b k (by omega)
  have hSfin : S = ∑ i : Fin k, b ^ (i : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun i => b ^ (i : ℕ)) k).symm
  have hds := digit_sum b x9 (by omega) k
  have hmod : x9 % b ^ k = x9 := Nat.mod_eq_of_lt hhi
  have hx : x9 = ∑ i : Fin k, x9 / b ^ (i : ℕ) % b * b ^ (i : ℕ) := by
    calc x9 = x9 % b ^ k := hmod.symm
      _ = ∑ i : Fin k, x9 / b ^ (i : ℕ) % b * b ^ (i : ℕ) := hds.symm
  have hle : x9 ≤ S := by
    rw [hx, hSfin]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := Nat.mul_le_mul_right (b ^ (i : ℕ)) (hd _ i.isLt)
    simpa using h1
  have hS1 : 1 ≤ S := by
    have h1 : b ^ (0 : ℕ) ≤ S :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    simpa using h1
  have h2x : b ^ k ≤ 2 * x9 + 1 := by omega
  have hbmul : (b - 1) * S ≤ 2 * S := by omega
  have hb3 : b = 3 := by
    have := Nat.le_of_mul_le_mul_right hbmul hS1
    omega
  subst hb3
  have hxS : x9 = S := by omega
  have hsum : ∑ i : Fin k, (1 - x9 / 3 ^ (i : ℕ) % 3) * 3 ^ (i : ℕ) = 0 := by
    have h1 : (∑ i : Fin k, (1 - x9 / 3 ^ (i : ℕ) % 3) * 3 ^ (i : ℕ)) +
        (∑ i : Fin k, x9 / 3 ^ (i : ℕ) % 3 * 3 ^ (i : ℕ)) = ∑ i : Fin k, 3 ^ (i : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hd' : x9 / 3 ^ (i : ℕ) % 3 ≤ 1 := hd _ i.isLt
      calc (1 - x9 / 3 ^ (i : ℕ) % 3) * 3 ^ (i : ℕ) + x9 / 3 ^ (i : ℕ) % 3 * 3 ^ (i : ℕ)
          = ((1 - x9 / 3 ^ (i : ℕ) % 3) + x9 / 3 ^ (i : ℕ) % 3) * 3 ^ (i : ℕ) := by ring
        _ = 1 * 3 ^ (i : ℕ) := by rw [Nat.sub_add_cancel hd']
        _ = 3 ^ (i : ℕ) := one_mul _
    rw [← hx, ← hSfin] at h1
    omega
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      (1 - x9 / 3 ^ (i : ℕ) % 3) * 3 ^ (i : ℕ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum
  have hd1 : ∀ i : Fin k, x9 / 3 ^ (i : ℕ) % 3 = 1 := by
    intro i
    have h0 := hall i (Finset.mem_univ i)
    have hpos : 0 < 3 ^ (i : ℕ) := pow_pos (by omega) _
    have hz : 1 - x9 / 3 ^ (i : ℕ) % 3 = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (Nat.pos_iff_ne_zero.mp hpos)
    have hd' : x9 / 3 ^ (i : ℕ) % 3 ≤ 1 := hd _ i.isLt
    omega
  have hset : {x10 ∈ Finset.range k | x9 / 3 ^ x10 % 3 = 1} = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · rintro hi
      exact ⟨hi, by simpa using hd1 ⟨i, hi⟩⟩
  rw [hset, Finset.card_range] at hcard
  omega

/-! ### The base 2 lower bound -/

theorem sum_range_two_pow (N : ℕ) : ∑ t ∈ Finset.range N, 2 ^ t = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 0 < 2 ^ N := pow_pos (by norm_num) N
    omega

theorem sum_pow_two_lt (N : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range N) :
    ∑ t ∈ T, 2 ^ t < 2 ^ N := by
  have h1 : ∑ t ∈ T, 2 ^ t ≤ ∑ t ∈ Finset.range N, 2 ^ t :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)
  rw [sum_range_two_pow] at h1
  have : 0 < 2 ^ N := pow_pos (by norm_num) N
  omega

/-- The `i`-th binary digit of `2 ^ a + x` is that of `x` when `i < a`. -/
theorem digit_of_pow_add (a i x : ℕ) (h : i < a) :
    (2 ^ a + x) / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  have hsub : a - i + i = a := Nat.sub_add_cancel (by omega)
  have hpow : 2 ^ a = 2 ^ (a - i) * 2 ^ i := by
    conv_lhs => rw [← hsub, pow_add]
  have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
  have hdiv : (2 ^ a + x) / 2 ^ i = 2 ^ (a - i) + x / 2 ^ i := by
    rw [hpow]
    calc (2 ^ (a - i) * 2 ^ i + x) / 2 ^ i
        = (x + 2 ^ i * 2 ^ (a - i)) / 2 ^ i := by rw [add_comm, mul_comm]
      _ = x / 2 ^ i + 2 ^ (a - i) := Nat.add_mul_div_left _ _ hpos
      _ = 2 ^ (a - i) + x / 2 ^ i := add_comm _ _
  have h1 : 1 ≤ a - i := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
  rw [hm, pow_add, pow_one] at hdiv
  rw [hdiv]
  calc (2 * 2 ^ m + x / 2 ^ i) % 2 = (x / 2 ^ i + 2 * 2 ^ m) % 2 := by rw [add_comm]
    _ = x / 2 ^ i % 2 := Nat.add_mul_mod_self_left _ _ _

/-- The `N`-th binary digit of `2 ^ N + x` is 1 when `x < 2 ^ N`. -/
theorem digit_top (N x : ℕ) (hx : x < 2 ^ N) : (2 ^ N + x) / 2 ^ N % 2 = 1 := by
  have hpos : 0 < 2 ^ N := pow_pos (by norm_num) N
  have hdiv : (2 ^ N + x) / 2 ^ N = x / 2 ^ N + 1 := by
    calc (2 ^ N + x) / 2 ^ N = (x + 2 ^ N * 1) / 2 ^ N := by rw [add_comm, mul_one]
      _ = x / 2 ^ N + 1 := Nat.add_mul_div_left _ _ hpos
  rw [hdiv, Nat.div_eq_of_lt hx]

/-- The binary digits of `∑ t ∈ T, 2 ^ t` for `T ⊆ range N`. -/
theorem digit_sum_pow (N : ℕ) : ∀ T : Finset ℕ, T ⊆ Finset.range N → ∀ i < N,
    (∑ t ∈ T, 2 ^ t) / 2 ^ i % 2 = if i ∈ T then 1 else 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T hT i hi
    rcases N with _ | N
    · omega
    · by_cases hN : N ∈ T
      · have hT' : T.erase N ⊆ Finset.range N := by
          intro t ht
          have ht' := Finset.mem_erase.mp ht
          have h1 := hT ht'.2
          simp only [Finset.mem_range] at h1 ⊢
          omega
        have hsum : ∑ t ∈ T, 2 ^ t = 2 ^ N + ∑ t ∈ T.erase N, 2 ^ t := by
          rw [← Finset.sum_erase_add T (fun t => 2 ^ t) hN, add_comm]
        by_cases hlt : i < N
        · rw [hsum, digit_of_pow_add N i _ hlt, ih N (by omega) (T.erase N) hT' i hlt]
          have hiff : i ∈ T.erase N ↔ i ∈ T := by
            rw [Finset.mem_erase]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          by_cases hmem : i ∈ T
          · simp [hmem, hiff]
          · simp [hmem, hiff]
        · have hieq : i = N := by omega
          rw [hieq, hsum, digit_top N _ (sum_pow_two_lt N (T.erase N) hT')]
          simp [hN]
      · have hT' : T ⊆ Finset.range N := by
          intro t ht
          have h1 := hT ht
          simp only [Finset.mem_range] at h1 ⊢
          have hne : t ≠ N := fun h => hN (h ▸ ht)
          omega
        by_cases hlt : i < N
        · rw [ih N (by omega) T hT' i hlt]
        · have hieq : i = N := by omega
          rw [hieq, Nat.div_eq_of_lt (sum_pow_two_lt N T hT'), Nat.zero_mod]
          simp [hN]

/-- The binary digits of `2 ^ (k-1) + ∑ t ∈ T, 2 ^ t`. -/
theorem digit_f (k : ℕ) (hk : 1 ≤ k) (T : Finset ℕ) (hT : T ⊆ Finset.range (k - 1))
    (i : ℕ) (hi : i < k) :
    (2 ^ (k - 1) + ∑ t ∈ T, 2 ^ t) / 2 ^ i % 2 = 1 ↔ i = k - 1 ∨ i ∈ T := by
  have hlt : ∑ t ∈ T, 2 ^ t < 2 ^ (k - 1) := sum_pow_two_lt (k - 1) T hT
  by_cases h : i < k - 1
  · rw [digit_of_pow_add (k - 1) i _ h, digit_sum_pow (k - 1) T hT i h]
    constructor
    · intro hh
      by_cases hmem : i ∈ T
      · exact Or.inr hmem
      · simp [hmem] at hh
    · rintro (h' | hmem)
      · omega
      · simp [hmem]
  · have hieq : i = k - 1 := by omega
    rw [hieq, digit_top (k - 1) _ hlt]
    exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

/-- For base 2 the slice has at least `C(k-1, j-1)` elements: map a `(j-1)`-subset `T` of
`range (k-1)` to `2^(k-1) + ∑ t ∈ T, 2^t`. -/
theorem slice2_card_ge (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ((Finset.range (k - 1)).powersetCard (j - 1)).card ≤
      {x9 ∈ Finset.Ico (2 ^ k / 2) (2 ^ k) |
        (∀ x10 < k, x9 / 2 ^ x10 % 2 ≤ 1) ∧
        {x10 ∈ Finset.range k | x9 / 2 ^ x10 % 2 = 1}.card = j}.card := by
  have hk2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hdiv2 : 2 ^ k / 2 = 2 ^ (k - 1) := by
    rw [hk2]; exact Nat.mul_div_cancel _ (by norm_num)
  refine Finset.card_le_card_of_injOn (fun T : Finset ℕ => 2 ^ (k - 1) + ∑ t ∈ T, 2 ^ t) ?_ ?_
  · intro T hT
    obtain ⟨hsub, hcardT⟩ := Finset.mem_powersetCard.mp hT
    have hlt : ∑ t ∈ T, 2 ^ t < 2 ^ (k - 1) := sum_pow_two_lt (k - 1) T hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [hdiv2]; omega
    · dsimp only
      rw [hk2]; omega
    · dsimp only
      intro i _
      have : (2 ^ (k - 1) + ∑ t ∈ T, 2 ^ t) / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    · dsimp only
      have hset : {x10 ∈ Finset.range k |
          (2 ^ (k - 1) + ∑ t ∈ T, 2 ^ t) / 2 ^ x10 % 2 = 1} = insert (k - 1) T := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hd⟩
          rcases (digit_f k hk T hsub i hi).mp hd with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact ⟨by omega, (digit_f k hk T hsub i (by omega)).mpr (Or.inl h)⟩
          · have hi : i < k := by
              have h1 := hsub h
              simp only [Finset.mem_range] at h1
              omega
            exact ⟨hi, (digit_f k hk T hsub i hi).mpr (Or.inr h)⟩
      rw [hset]
      have hnotmem : k - 1 ∉ T := by
        intro hmem
        have h1 := hsub hmem
        simp only [Finset.mem_range] at h1
        omega
      rw [Finset.card_insert_of_notMem hnotmem, hcardT]
      omega
  · intro T hT T' hT' heq
    dsimp only at heq
    obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨hsub', _⟩ := Finset.mem_powersetCard.mp hT'
    ext i
    constructor
    · intro hmem
      have hi : i < k := by
        have h1 := hsub hmem
        simp only [Finset.mem_range] at h1
        omega
      have hd : (2 ^ (k - 1) + ∑ t ∈ T, 2 ^ t) / 2 ^ i % 2 = 1 :=
        (digit_f k hk T hsub i hi).mpr (Or.inr hmem)
      rw [heq] at hd
      rcases (digit_f k hk T' hsub' i hi).mp hd with h | h
      · exfalso
        have h1 := hsub hmem
        simp only [Finset.mem_range] at h1
        omega
      · exact h
    · intro hmem
      have hi : i < k := by
        have h1 := hsub' hmem
        simp only [Finset.mem_range] at h1
        omega
      have hd : (2 ^ (k - 1) + ∑ t ∈ T', 2 ^ t) / 2 ^ i % 2 = 1 :=
        (digit_f k hk T' hsub' i hi).mpr (Or.inr hmem)
      rw [← heq] at hd
      rcases (digit_f k hk T hsub i hi).mp hd with h | h
      · exfalso
        have h1 := hsub' hmem
        simp only [Finset.mem_range] at h1
        omega
      · exact h




lemma card_le_one_of_zero {b : ℕ} {S E : Finset ℕ}
    (hEsub : E ⊆ S) (hSsub : S ⊆ Finset.Ico (b ^ (0 : ℕ) / 2) (b ^ (0 : ℕ))) : E.card ≤ 1 := by
  calc E.card ≤ S.card := Finset.card_le_card hEsub
    _ ≤ (Finset.Ico (b ^ (0 : ℕ) / 2) (b ^ (0 : ℕ))).card := Finset.card_le_card hSsub
    _ ≤ 1 := by simp

lemma finish {e s : ℕ} (h : e ^ 100 ≤ 2 ^ 1700 * s ^ 99) :
    (e : ℝ) ≤ (2 : ℝ) ^ 17 * (1 + (s : ℝ)) ^ (99 / 100 : ℝ) := by
  have hr : (0 : ℝ) ≤ 1 + (s : ℝ) := by positivity
  have hy : ((1 + (s : ℝ)) ^ (99 / 100 : ℝ)) ^ (100 : ℕ) = (1 + (s : ℝ)) ^ (99 : ℕ) := by
    have h1 : ((1 + (s : ℝ)) ^ (99 / 100 : ℝ)) ^ (100 : ℕ) =
        (1 + (s : ℝ)) ^ ((99 / 100 : ℝ) * ((100 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    rw [h1, show (99 / 100 : ℝ) * ((100 : ℕ) : ℝ) = ((99 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h' : (e : ℝ) ^ 100 ≤ (2 : ℝ) ^ 1700 * (s : ℝ) ^ 99 := by
    have hc : ((e ^ 100 : ℕ) : ℝ) ≤ ((2 ^ 1700 * s ^ 99 : ℕ) : ℝ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hc
  have hs : (s : ℝ) ^ 99 ≤ (1 + (s : ℝ)) ^ 99 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 99
  have hle : (e : ℝ) ^ 100 ≤ ((2 : ℝ) ^ 17 * (1 + (s : ℝ)) ^ (99 / 100 : ℝ)) ^ 100 := by
    rw [mul_pow, hy, ← pow_mul]
    calc (e : ℝ) ^ 100 ≤ (2 : ℝ) ^ 1700 * (s : ℝ) ^ 99 := h'
      _ ≤ (2 : ℝ) ^ (17 * 100) * (1 + (s : ℝ)) ^ 99 := by
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (17 * 100) := pow_nonneg (by norm_num) (17 * 100)
          exact mul_le_mul_of_nonneg_left hs h2
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (100 : ℕ) ≠ 0)).mp hle


/-! ### the numeric endgame: `e^5 ≤ 2^6·16^n` and `C(n,⌊n/4⌋) ≤ s` give `e^100 ≤ 2^1700·s^99` -/

lemma endgame {e s n C : ℕ} (he : e ^ 5 ≤ 64 * 16 ^ n)
    (hCs : C ≤ s)
    (hC : C * 3 ^ (n - n / 4) * (n + 1) ≥ 4 ^ n) :
    e ^ 100 ≤ 2 ^ 1700 * s ^ 99 := by
  have hnq : n - n / 4 ≤ 3 * (n / 4) + 3 := by omega
  have hb : ((16 : ℕ) ^ n) ^ 20 = 2 ^ (80 * n) := by
    calc ((16 : ℕ) ^ n) ^ 20 = 16 ^ (n * 20) := (pow_mul 16 n 20).symm
      _ = (2 ^ 4) ^ (n * 20) := by rw [show (16 : ℕ) = 2 ^ 4 from rfl]
      _ = 2 ^ (4 * (n * 20)) := (pow_mul 2 4 (n * 20)).symm
      _ = 2 ^ (80 * n) := by congr 1 <;> ring
  have he100 : e ^ 100 ≤ 2 ^ (120 + 80 * n) := by
    calc e ^ 100 = (e ^ 5) ^ 20 := by ring
      _ ≤ (64 * 16 ^ n) ^ 20 := Nat.pow_le_pow_left he 20
      _ = (64 : ℕ) ^ 20 * ((16 : ℕ) ^ n) ^ 20 := mul_pow _ _ 20
      _ = 2 ^ 120 * 2 ^ (80 * n) := by rw [show (64 : ℕ) ^ 20 = 2 ^ 120 by norm_num, hb]
      _ = 2 ^ (120 + 80 * n) := (pow_add 2 120 (80 * n)).symm
  have h4 : ((4 : ℕ) ^ n) ^ 99 = 2 ^ (198 * n) := by
    calc ((4 : ℕ) ^ n) ^ 99 = 4 ^ (n * 99) := (pow_mul 4 n 99).symm
      _ = (2 ^ 2) ^ (n * 99) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      _ = 2 ^ (2 * (n * 99)) := (pow_mul 2 2 (n * 99)).symm
      _ = 2 ^ (198 * n) := by congr 1 <;> ring
  have hC99 : C ^ 99 * (3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99 ≥ 2 ^ (198 * n) := by
    have h := Nat.pow_le_pow_left hC 99
    rw [h4] at h
    calc 2 ^ (198 * n) ≤ (C * 3 ^ (n - n / 4) * (n + 1)) ^ 99 := h
      _ = C ^ 99 * (3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99 := by rw [mul_pow, mul_pow]
  have h3pow : ((3 : ℕ) ^ (n - n / 4)) ^ 99 = 3 ^ (99 * (n - n / 4)) := by
    calc ((3 : ℕ) ^ (n - n / 4)) ^ 99 = 3 ^ ((n - n / 4) * 99) := (pow_mul 3 (n - n / 4) 99).symm
      _ = 3 ^ (99 * (n - n / 4)) := by rw [Nat.mul_comm]
  have h3a : (3 : ℕ) ^ (99 * (n - n / 4)) ≤ 2 ^ (471 * (n / 4) + 471) := by
    have hstep : 99 * (n - n / 4) ≤ 99 * (3 * (n / 4) + 3) := Nat.mul_le_mul_left 99 hnq
    calc (3 : ℕ) ^ (99 * (n - n / 4)) ≤ 3 ^ (99 * (3 * (n / 4) + 3)) :=
          Nat.pow_le_pow_right (by norm_num) hstep
      _ = 3 ^ (297 * (n / 4 + 1)) := by congr 1 <;> ring
      _ = (3 ^ 297) ^ (n / 4 + 1) := pow_mul 3 297 (n / 4 + 1)
      _ ≤ (2 ^ 471) ^ (n / 4 + 1) := Nat.pow_le_pow_left three_pow_297 _
      _ = 2 ^ (471 * (n / 4 + 1)) := (pow_mul 2 471 (n / 4 + 1)).symm
      _ = 2 ^ (471 * (n / 4) + 471) := by congr 1 <;> ring
  have h4q : 4 * (n / 4) + 4 ≤ 2 ^ ((n / 4) / 128 + 11) := by
    have h := succ_le_two_pow (4 * (n / 4) + 3)
    have hd : (4 * (n / 4) + 3) / 512 ≤ (n / 4) / 128 + 1 := by omega
    calc 4 * (n / 4) + 4 ≤ 2 ^ ((4 * (n / 4) + 3) / 512) * 2 ^ 10 := by omega
      _ ≤ 2 ^ ((n / 4) / 128 + 1) * 2 ^ 10 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd)
      _ = 2 ^ ((n / 4) / 128 + 1 + 10) := (pow_add 2 ((n / 4) / 128 + 1) 10).symm
      _ = 2 ^ ((n / 4) / 128 + 11) := by congr 1 <;> ring
  have hr99 : 99 * ((n / 4) / 128) ≤ n / 4 := by
    have h := Nat.div_mul_le_self (n / 4) 128
    omega
  have h99b : (n + 1) ^ 99 ≤ 2 ^ (n / 4 + 1089) := by
    have hexp : ((n / 4) / 128 + 11) * 99 ≤ n / 4 + 1089 := by
      calc ((n / 4) / 128 + 11) * 99 = 99 * ((n / 4) / 128) + 1089 := by ring
        _ ≤ n / 4 + 1089 := Nat.add_le_add_right hr99 1089
    calc (n + 1) ^ 99 ≤ (2 ^ ((n / 4) / 128 + 11)) ^ 99 := Nat.pow_le_pow_left (by omega) 99
      _ = 2 ^ (((n / 4) / 128 + 11) * 99) := (pow_mul 2 ((n / 4) / 128 + 11) 99).symm
      _ ≤ 2 ^ (n / 4 + 1089) := Nat.pow_le_pow_right (by norm_num) hexp
  have hden : (3 : ℕ) ^ (99 * (n - n / 4)) * (n + 1) ^ 99 ≤ 2 ^ (472 * (n / 4) + 1560) := by
    calc (3 : ℕ) ^ (99 * (n - n / 4)) * (n + 1) ^ 99
        ≤ 2 ^ (471 * (n / 4) + 471) * 2 ^ (n / 4 + 1089) := Nat.mul_le_mul h3a h99b
      _ = 2 ^ (471 * (n / 4) + 471 + (n / 4 + 1089)) :=
          (pow_add 2 (471 * (n / 4) + 471) (n / 4 + 1089)).symm
      _ = 2 ^ (472 * (n / 4) + 1560) := by
          rw [show 471 * (n / 4) + 471 + (n / 4 + 1089) = 472 * (n / 4) + 1560 by ring]
  have hCs99 : C ^ 99 ≤ s ^ 99 := Nat.pow_le_pow_left hCs 99
  have hD : 2 ^ (198 * n) ≤ s ^ 99 * ((3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99) := by
    calc 2 ^ (198 * n) ≤ C ^ 99 * (3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99 := hC99
      _ = C ^ 99 * ((3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99) := by ring
      _ ≤ s ^ 99 * ((3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99) := Nat.mul_le_mul_right _ hCs99
  have hD3 : (3 ^ (n - n / 4)) ^ 99 * (n + 1) ^ 99 ≤ 2 ^ (472 * (n / 4) + 1560) := by
    rw [h3pow]; exact hden
  have hD5 : 2 ^ (198 * n) ≤ s ^ 99 * 2 ^ (472 * (n / 4) + 1560) :=
    hD.trans (Nat.mul_le_mul_left _ hD3)
  have hq472 : 472 * (n / 4) + 1560 ≤ 118 * n + 1560 := by
    have h4n : 4 * (n / 4) ≤ n := by
      have := Nat.div_mul_le_self n 4
      omega
    have h1 : 472 * (n / 4) ≤ 118 * n := by
      calc 472 * (n / 4) = 118 * (4 * (n / 4)) := by ring
        _ ≤ 118 * n := Nat.mul_le_mul_left 118 h4n
    omega
  have hD7 : 2 ^ (198 * n) ≤ s ^ 99 * 2 ^ (118 * n + 1560) :=
    hD5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq472))
  have he2 : e ^ 100 * 2 ^ (118 * n + 1560) ≤ 2 ^ (198 * n + 1680) := by
    calc e ^ 100 * 2 ^ (118 * n + 1560) ≤ 2 ^ (120 + 80 * n) * 2 ^ (118 * n + 1560) :=
          Nat.mul_le_mul_right _ he100
      _ = 2 ^ (120 + 80 * n + (118 * n + 1560)) :=
          (pow_add 2 (120 + 80 * n) (118 * n + 1560)).symm
      _ = 2 ^ (198 * n + 1680) := by
          rw [show 120 + 80 * n + (118 * n + 1560) = 198 * n + 1680 by ring]
  have he3 : e ^ 100 * 2 ^ (118 * n + 1560) ≤ (2 ^ 1700 * s ^ 99) * 2 ^ (118 * n + 1560) := by
    calc e ^ 100 * 2 ^ (118 * n + 1560) ≤ 2 ^ (198 * n + 1680) := he2
      _ ≤ 2 ^ (198 * n + 1700) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (198 * n) * 2 ^ 1700 := pow_add 2 (198 * n) 1700
      _ = 2 ^ 1700 * 2 ^ (198 * n) := by ring
      _ ≤ 2 ^ 1700 * (s ^ 99 * 2 ^ (118 * n + 1560)) := Nat.mul_le_mul_left _ hD7
      _ = (2 ^ 1700 * s ^ 99) * 2 ^ (118 * n + 1560) := by ring
  exact Nat.le_of_mul_le_mul_right he3 (by positivity)

end Conjectures.Cuts.Taskaeb44c032e36f43f6c81b588_aux

open Conjectures.Cuts.Taskaeb44c032e36f43f6c81b588_aux in
theorem Conjectures.Cuts.Taskaeb44c032e36f43f6c81b588 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x5 / (2 : ℕ)) (x1 ^ x5) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x5 / (2 : ℕ)) (x1 ^ x5) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3) := by
  intro x1 hx1
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  let K1 := max (X₀ + 2) 4
  have hK1a : X₀ + 2 ≤ K1 := Nat.le_max_left _ _
  have hK1b : 4 ≤ K1 := Nat.le_max_right _ _
  refine ⟨1 / 100, (2 : ℝ) ^ max 17 K1, by norm_num, by norm_num, by positivity, ?_⟩
  intro x5 x6 hk1 hk2
  rw [show (1 : ℝ) - (1 / 100 : ℝ) = 99 / 100 by norm_num]
  rcases Nat.eq_or_lt_of_le hx1 with h2 | h3
  · subst h2
    set S : Finset ℕ :=
      {x9 ∈ Finset.Ico ((2 : ℕ) ^ x5 / (2 : ℕ)) ((2 : ℕ) ^ x5) |
        (∀ x10 < x5, x9 / (2 : ℕ) ^ x10 % (2 : ℕ) ≤ (1 : ℕ)) ∧
        {x10 ∈ Finset.range x5 | x9 / (2 : ℕ) ^ x10 % (2 : ℕ) = (1 : ℕ)}.card = x6}
    set E : Finset ℕ :=
      {x9 ∈ S | Even x9 ∧
        ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}
    have hEsub : E ⊆ S := fun a ha => (Finset.mem_filter.mp ha).1
    have hSsub : S ⊆ Finset.Ico ((2 : ℕ) ^ x5 / (2 : ℕ)) ((2 : ℕ) ^ x5) :=
      fun a ha => (Finset.mem_filter.mp ha).1
    have hrpow1 : (1 : ℝ) ≤ (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hrpow0 : (0 : ℝ) ≤ (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) := by positivity
    by_cases hk0 : x5 = 0
    · subst hk0
      have hE1 : E.card ≤ 1 := card_le_one_of_zero hEsub hSsub
      calc (E.card : ℝ) ≤ 1 := by exact_mod_cast hE1
        _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) := by
            have hx4 : (1 : ℝ) ≤ (2 : ℝ) ^ max 17 K1 := one_le_pow₀ (by norm_num)
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
                  mul_le_mul hx4 hrpow1 (by norm_num) (pow_nonneg (by norm_num) _)
    · have hk5 : 1 ≤ x5 := by omega
      have hx6 : 1 ≤ x6 := by omega
      have hx6k : x6 ≤ x5 := by omega
      obtain ⟨n, hxn⟩ : ∃ n : ℕ, x5 = n + 1 := ⟨x5 - 1, by omega⟩
      have hx5n : x5 - 1 = n := by omega
      have hq1 : n / 4 ≤ x6 - 1 := by omega
      have hq2 : x6 - 1 ≤ n - n / 4 := by omega
      have hpow : (2 : ℕ) ^ x5 = 2 ^ n * 2 := by rw [hxn, pow_succ]
      have hIco : Finset.Ico ((2 : ℕ) ^ x5 / 2) ((2 : ℕ) ^ x5) =
          Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)) := by
        rw [hpow, Nat.mul_div_cancel _ (by norm_num), ← pow_succ]
      have hEsub2 : E ⊆ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)) := by
        rw [← hIco]; exact hEsub.trans hSsub
      by_cases hsmall : x5 < K1
      · have hEcard : E.card ≤ 2 ^ K1 := by
          calc E.card ≤ (Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))).card :=
                Finset.card_le_card hEsub2
            _ = 2 ^ (n + 1) - 2 ^ n := Nat.card_Ico _ _
            _ ≤ 2 ^ (n + 1) := Nat.sub_le _ _
            _ = 2 ^ x5 := by rw [hxn]
            _ ≤ 2 ^ K1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc (E.card : ℝ) ≤ (2 : ℝ) ^ K1 := by exact_mod_cast hEcard
          _ ≤ (2 : ℝ) ^ max 17 K1 := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right 17 K1)
          _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) := by
              calc (2 : ℝ) ^ max 17 K1 = (2 : ℝ) ^ max 17 K1 * 1 := by ring
                _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
                    mul_le_mul_of_nonneg_left hrpow1 (pow_nonneg (by norm_num) _)
      · have hnK : K1 - 1 ≤ n := by omega
        have hX : X₀ ≤ 2 ^ n :=
          le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
        have hX4 : 4 ≤ (2 : ℕ) ^ n := by
          have h3n : 3 ≤ n := by omega
          calc 4 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3n
        have hT := ambient_five X₀ hX₀ n hX hX4
        have hET : E ⊆ (Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))).filter
            (fun m => Even m ∧ gcount m = 0) := by
          intro a ha
          obtain ⟨haS, hev, hnp⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hEsub2 ha, hev, gcount_eq_zero hnp⟩
        have hE5 : E.card ^ 5 ≤ 64 * 16 ^ n :=
          (Nat.pow_le_pow_left (Finset.card_le_card hET) 5).trans hT
        have hchoose : n.choose (n / 4) ≤ S.card := by
          calc n.choose (n / 4) ≤ n.choose (x6 - 1) := choose_ge_quarter n (x6 - 1) hq1 hq2
            _ = ((Finset.range n).powersetCard (x6 - 1)).card := by
                rw [Finset.card_powersetCard, Finset.card_range]
            _ = ((Finset.range (x5 - 1)).powersetCard (x6 - 1)).card := by rw [hx5n]
            _ ≤ S.card := slice2_card_ge x5 x6 hk5 hx6 hx6k
        have hfin : E.card ^ 100 ≤ 2 ^ 1700 * S.card ^ 99 :=
          endgame hE5 hchoose (choose_quarter n)
        have hreal : (E.card : ℝ) ≤ (2 : ℝ) ^ 17 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
          finish hfin
        calc (E.card : ℝ) ≤ (2 : ℝ) ^ 17 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) := hreal
          _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_max_left 17 K1))
                hrpow0
  · set S : Finset ℕ :=
      {x9 ∈ Finset.Ico (x1 ^ x5 / (2 : ℕ)) (x1 ^ x5) |
        (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧
        {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6}
    set E : Finset ℕ :=
      {x9 ∈ S | Even x9 ∧
        ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}
    have hEsub : E ⊆ S := fun a ha => (Finset.mem_filter.mp ha).1
    have hSsub : S ⊆ Finset.Ico (x1 ^ x5 / (2 : ℕ)) (x1 ^ x5) :=
      fun a ha => (Finset.mem_filter.mp ha).1
    have hrpow1 : (1 : ℝ) ≤ (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    by_cases hk0 : x5 = 0
    · subst hk0
      have hE1 : E.card ≤ 1 := card_le_one_of_zero hEsub hSsub
      calc (E.card : ℝ) ≤ 1 := by exact_mod_cast hE1
        _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) := by
            have hx4 : (1 : ℝ) ≤ (2 : ℝ) ^ max 17 K1 := one_le_pow₀ (by norm_num)
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (2 : ℝ) ^ max 17 K1 * (1 + (S.card : ℝ)) ^ (99 / 100 : ℝ) :=
                  mul_le_mul hx4 hrpow1 (by norm_num) (pow_nonneg (by norm_num) _)
    · have hk5 : 1 ≤ x5 := by omega
      have hS : S = ∅ := slice_empty x1 x5 x6 (by omega) hk5 hk2
      have hE0 : E.card ≤ 0 := by
        calc E.card ≤ (∅ : Finset ℕ).card :=
              Finset.card_le_card (by rw [hS] at hEsub; exact hEsub)
          _ = 0 := Finset.card_empty
      rw [Nat.le_zero.mp hE0]
      positivity
