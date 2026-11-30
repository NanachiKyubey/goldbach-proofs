import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

namespace Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux


/- The radix word lemmas are adapted from Conjectures.Cuts.Task1559a0531ab98e6c76942c1a. -/

theorem sparseRadixTrunc : (∀ (b k n : ℕ), 2 ≤ b → (∑ i : Fin k, ((n/b^(i:ℕ)) % b)*b^(i:ℕ)) = n % b^k) := by
  intro b k n hb
  have tel (j : ℕ) : (∑ i : Fin j, ((n/b^(i:ℕ)) % b)*b^(i:ℕ)) + (n/b^j)*b^j = n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      rw [← Nat.div_div_eq_div_mul]
      have hd := congrArg (fun z : ℕ => z*b^j) (Nat.mod_add_div (n/b^j) b)
      nlinarith only [ih,hd]
  have ht := tel k
  have hm := Nat.mod_add_div n (b^k)
  rw [Nat.mul_comm (b^k)] at hm
  omega

theorem sparseRadixWord : (∀ (b k : ℕ), 2 ≤ b → ∀ w : Fin k → ℕ, (∀ i, w i < b) →
    let n := ∑ i : Fin k, w i*b^(i:ℕ)
    n < b^k ∧ ∀ i : Fin k, (n/b^(i:ℕ)) % b = w i) := by
  intro b k hb
  induction k with
  | zero =>
    intro w _
    simp
  | succ k ih =>
    intro w hw
    let a := ∑ i : Fin k, w i.succ * b^(i:ℕ)
    have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
    change a < b^k ∧ ∀ i : Fin k, (a/b^(i:ℕ)) % b = w i.succ at htail
    have splitSum : (∑ i : Fin (k+1), w i*b^(i:ℕ)) = w 0 + b*a := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      dsimp only [a]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    dsimp only
    rw [splitSum]
    have h0 := hw 0
    have hpos : 0 < b := by omega
    have hdiv : (w 0 + b*a)/b = a := by simp [Nat.add_mul_div_left, hpos, Nat.div_eq_of_lt h0]
    constructor
    · rw [pow_succ']
      calc
        w 0+b*a < b+b*a := Nat.add_lt_add_right h0 _
        _ = b*(a+1) := by ring
        _ ≤ b*b^k := Nat.mul_le_mul_left _ htail.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.add_mod, Nat.mod_eq_of_lt h0]
      · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact htail.2 j

/-! ### binomial estimates -/

lemma sum_range_two_pow (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    omega

/-- The monotone step `choose n m ≤ choose (n+1) (m+1)`. -/
lemma choose_le_succ_succ (n m : ℕ) : n.choose m ≤ (n + 1).choose (m + 1) := by
  rw [Nat.choose_succ_succ]
  omega

/-- Increasing the top argument. -/
lemma choose_le_choose_top {a b c : ℕ} (h : a ≤ b) : a.choose c ≤ b.choose c :=
  Nat.choose_le_choose c h

/-- Unimodality on the quarter window. -/
lemma choose_quarter_le {n m : ℕ} (h1 : n / 4 ≤ m) (h2 : m ≤ n - n / 4) :
    n.choose (n / 4) ≤ n.choose m := by
  by_cases hm : m ≤ n / 2
  · have hstep : ∀ d : ℕ, n / 4 + d ≤ m → n.choose (n / 4) ≤ n.choose (n / 4 + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : n / 4 + d < n / 2 := by omega
        have hprev : n.choose (n / 4) ≤ n.choose (n / 4 + d) := ih (by omega)
        have hstep : n.choose (n / 4 + d) ≤ n.choose (n / 4 + (d + 1)) := by
          have h := Nat.choose_le_succ_of_lt_half_left hlt
          have heq : n / 4 + (d + 1) = (n / 4 + d) + 1 := by omega
          rw [heq]; exact h
        exact hprev.trans hstep
    have := hstep (m - n / 4) (by omega)
    have heq : n / 4 + (m - n / 4) = m := by omega
    rwa [heq] at this
  · have hn : m ≤ n := by omega
    rw [← Nat.choose_symm hn]
    have hstep : ∀ d : ℕ, n / 4 + d ≤ n - m → n.choose (n / 4) ≤ n.choose (n / 4 + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : n / 4 + d < n / 2 := by omega
        have hprev : n.choose (n / 4) ≤ n.choose (n / 4 + d) := ih (by omega)
        have hstep : n.choose (n / 4 + d) ≤ n.choose (n / 4 + (d + 1)) := by
          have h := Nat.choose_le_succ_of_lt_half_left hlt
          have heq : n / 4 + (d + 1) = (n / 4 + d) + 1 := by omega
          rw [heq]; exact h
        exact hprev.trans hstep
    have := hstep (n - m - n / 4) (by omega)
    have heq : n / 4 + (n - m - n / 4) = n - m := by omega
    rwa [heq] at this

/-- The type-count bound for `choose (4t) t`. -/
lemma choose_four_mul_bound (t : ℕ) : (4 * t).choose t * 3 ^ (3 * t) * (4 * t + 1) ≥ 4 ^ (4 * t) := by
  have hsum : (∑ i ∈ Finset.range (4 * t + 1), (4 * t).choose i * 3 ^ (4 * t - i)) = 4 ^ (4 * t) := by
    have h := add_pow (1 : ℕ) 3 (4 * t)
    have h4 : (1 : ℕ) + 3 = 4 := rfl
    rw [h4] at h
    rw [h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [mul_comm]
  have hsucc_up : ∀ i : ℕ, i < t →
      (4 * t).choose i * 3 ^ (4 * t - i) ≤ (4 * t).choose (i + 1) * 3 ^ (4 * t - (i + 1)) := by
    intro i hi
    have h1 : (4 * t).choose (i + 1) * (i + 1) = (4 * t).choose i * (4 * t - i) :=
      Nat.choose_succ_right_eq _ _
    have h2 : (4 * t).choose i * (3 * (i + 1)) ≤ (4 * t).choose i * (4 * t - i) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (4 * t).choose i * 3 * (i + 1) ≤ (4 * t).choose (i + 1) * (i + 1) := by
      rw [h1]; simpa [Nat.mul_assoc] using h2
    have h4 : (4 * t).choose i * 3 ≤ (4 * t).choose (i + 1) :=
      Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos i)
    have hexp : 4 * t - i = (4 * t - (i + 1)) + 1 := by omega
    calc (4 * t).choose i * 3 ^ (4 * t - i)
        = (4 * t).choose i * 3 * 3 ^ (4 * t - (i + 1)) := by rw [hexp, pow_succ]; ring
      _ ≤ (4 * t).choose (i + 1) * 3 ^ (4 * t - (i + 1)) :=
          Nat.mul_le_mul_right _ h4
  have hsucc_down : ∀ i : ℕ, t ≤ i → i < 4 * t →
      (4 * t).choose (i + 1) * 3 ^ (4 * t - (i + 1)) ≤ (4 * t).choose i * 3 ^ (4 * t - i) := by
    intro i hi hil
    have h1 : (4 * t).choose (i + 1) * (i + 1) = (4 * t).choose i * (4 * t - i) :=
      Nat.choose_succ_right_eq _ _
    have h2 : (4 * t).choose i * (4 * t - i) ≤ (4 * t).choose i * (3 * (i + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (4 * t).choose (i + 1) * (i + 1) ≤ (4 * t).choose i * 3 * (i + 1) := by
      rw [h1]; simpa [Nat.mul_assoc] using h2
    have h4 : (4 * t).choose (i + 1) ≤ (4 * t).choose i * 3 :=
      Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos i)
    have hexp : 4 * t - i = (4 * t - (i + 1)) + 1 := by omega
    calc (4 * t).choose (i + 1) * 3 ^ (4 * t - (i + 1))
        ≤ (4 * t).choose i * 3 * 3 ^ (4 * t - (i + 1)) := Nat.mul_le_mul_right _ h4
      _ = (4 * t).choose i * 3 ^ (4 * t - i) := by rw [hexp, pow_succ]; ring
  have hleft : ∀ i : ℕ, i ≤ t →
      (4 * t).choose i * 3 ^ (4 * t - i) ≤ (4 * t).choose t * 3 ^ (3 * t) := by
    intro i hi
    have key : ∀ d : ℕ, i + d ≤ t →
        (4 * t).choose i * 3 ^ (4 * t - i) ≤ (4 * t).choose (i + d) * 3 ^ (4 * t - (i + d)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hsucc_up (i + d) (by omega)
        have hprev := ih (by omega)
        have heq : i + (d + 1) = (i + d) + 1 := by omega
        rw [heq]
        exact hprev.trans hstep
    have := key (t - i) (by omega)
    have heq : i + (t - i) = t := by omega
    have hexp : 4 * t - t = 3 * t := by omega
    rw [heq, hexp] at this
    exact this
  have hright : ∀ i : ℕ, t ≤ i → i ≤ 4 * t →
      (4 * t).choose i * 3 ^ (4 * t - i) ≤ (4 * t).choose t * 3 ^ (3 * t) := by
    intro i hi hil
    have key : ∀ d : ℕ, t + d ≤ i →
        (4 * t).choose (t + d) * 3 ^ (4 * t - (t + d)) ≤ (4 * t).choose t * 3 ^ (3 * t) := by
      intro d hd
      induction d with
      | zero =>
        rw [Nat.add_zero, show 4 * t - t = 3 * t by omega]
      | succ d ih =>
        have hstep := hsucc_down (t + d) (by omega) (by omega)
        have hprev := ih (by omega)
        have heq : t + (d + 1) = (t + d) + 1 := by omega
        rw [heq]
        exact hstep.trans hprev
    have := key (i - t) (by omega)
    have heq : t + (i - t) = i := by omega
    rw [heq] at this
    exact this
  have hmax : ∀ i ∈ Finset.range (4 * t + 1),
      (4 * t).choose i * 3 ^ (4 * t - i) ≤ (4 * t).choose t * 3 ^ (3 * t) := by
    intro i hi
    have hil : i ≤ 4 * t := by simpa using hi
    rcases Nat.lt_or_ge i t with h | h
    · exact hleft i (by omega)
    · exact hright i h hil
  have hcard := Finset.sum_le_card_nsmul (Finset.range (4 * t + 1))
    (fun i => (4 * t).choose i * 3 ^ (4 * t - i)) ((4 * t).choose t * 3 ^ (3 * t)) hmax
  rw [hsum] at hcard
  have hcard' : 4 ^ (4 * t) ≤ (4 * t + 1) * ((4 * t).choose t * 3 ^ (3 * t)) := by
    simpa [Finset.card_range] using hcard
  simpa [mul_comm] using hcard'

/-! ### the digit slice and the injection from weight-`(j-1)` subsets -/

def slice (k j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k / 4) (2 ^ k / 2)).filter
    (fun x7 => (∀ x8 < k, x7 / 2 ^ x8 % 2 ≤ 1) ∧
      ((Finset.range k).filter (fun x8 => x7 / 2 ^ x8 % 2 = 1)).card = j)

def word (k : ℕ) (T : Finset ℕ) : Fin k → ℕ :=
  fun i => if (i : ℕ) ∈ insert (k - 2) T then 1 else 0

def val (k : ℕ) (T : Finset ℕ) : ℕ := 2 ^ (k - 2) + ∑ i ∈ T, 2 ^ i

lemma word_lt_two (k : ℕ) (T : Finset ℕ) (i : Fin k) : word k T i < 2 := by
  dsimp [word]; split_ifs <;> omega

lemma val_eq_sum_word {k : ℕ} (hk : 3 ≤ k) {T : Finset ℕ} (hT : T ⊆ Finset.range (k - 2)) :
    val k T = ∑ i : Fin k, word k T i * 2 ^ (i : ℕ) := by
  have hsub : insert (k - 2) T ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · exact Finset.mem_range.mpr (by omega)
    · have := Finset.mem_range.mp (hT hiT)
      exact Finset.mem_range.mpr (by omega)
  have hnotmem : k - 2 ∉ T := by
    intro hmem; have := Finset.mem_range.mp (hT hmem); omega
  have hstep1 : (∑ i : Fin k, word k T i * 2 ^ (i : ℕ)) =
      ∑ i : Fin k, (if (i : ℕ) ∈ insert (k - 2) T then 2 ^ (i : ℕ) else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [word]
    split_ifs <;> simp
  have hstep2 : (∑ i : Fin k, (if (i : ℕ) ∈ insert (k - 2) T then 2 ^ (i : ℕ) else 0)) =
      ∑ i ∈ Finset.filter (fun i : Fin k => (i : ℕ) ∈ insert (k - 2) T)
        (Finset.univ : Finset (Fin k)), 2 ^ (i : ℕ) := by
    rw [← Finset.sum_filter]
  have himg : (Finset.filter (fun i : Fin k => (i : ℕ) ∈ insert (k - 2) T)
      (Finset.univ : Finset (Fin k))).image (fun i : Fin k => (i : ℕ)) = insert (k - 2) T := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj
      exact ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, hj, rfl⟩
  have hstep3 : (∑ i ∈ Finset.filter (fun i : Fin k => (i : ℕ) ∈ insert (k - 2) T)
      (Finset.univ : Finset (Fin k)), 2 ^ (i : ℕ)) = ∑ j ∈ insert (k - 2) T, 2 ^ j := by
    refine Finset.sum_bij (fun (i : Fin k) _ => (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; exact Fin.val_injective hij
    · intro j hj
      exact ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · intro i _; rfl
  rw [hstep1, hstep2, hstep3, Finset.sum_insert hnotmem]
  rfl

lemma val_bit {k : ℕ} (hk : 3 ≤ k) {T : Finset ℕ} (hT : T ⊆ Finset.range (k - 2))
    (i : Fin k) : val k T / 2 ^ (i : ℕ) % 2 = word k T i := by
  rw [val_eq_sum_word hk hT]
  exact (sparseRadixWord 2 k (by norm_num) (word k T) (word_lt_two k T)).2 i

lemma val_lt_two_pow {k : ℕ} (hk : 3 ≤ k) {T : Finset ℕ} (hT : T ⊆ Finset.range (k - 2)) :
    val k T < 2 ^ k := by
  rw [val_eq_sum_word hk hT]
  exact (sparseRadixWord 2 k (by norm_num) (word k T) (word_lt_two k T)).1

lemma val_lt_half {k : ℕ} (hk : 3 ≤ k) {T : Finset ℕ} (hT : T ⊆ Finset.range (k - 2)) :
    val k T < 2 ^ (k - 1) := by
  have h1 : (∑ i ∈ T, 2 ^ i) ≤ ∑ i ∈ Finset.range (k - 2), 2 ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)
  rw [sum_range_two_pow] at h1
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
    have hk' : k - 1 = (k - 2) + 1 := by omega
    rw [hk', pow_succ]
  have hpos : 1 ≤ 2 ^ (k - 2) := by
    have : 0 < 2 ^ (k - 2) := by positivity
    omega
  dsimp [val]
  omega

lemma val_mem_slice {k j : ℕ} (hk : 3 ≤ k) (hj : 1 ≤ j) {T : Finset ℕ}
    (hT : T ⊆ Finset.range (k - 2)) (hcard : T.card = j - 1) :
    val k T ∈ slice k j := by
  have hnotmem : k - 2 ∉ T := by
    intro hmem; have := Finset.mem_range.mp (hT hmem); omega
  rw [slice, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h4 : 2 ^ k / 4 = 2 ^ (k - 2) := by
      have h1 : 2 ^ k = 2 ^ (k - 2) * 4 := by
        have h2 := pow_add (2 : ℕ) (k - 2) 2
        have hk' : (k - 2) + 2 = k := by omega
        rw [hk'] at h2
        simpa using h2
      rw [h1, Nat.mul_comm, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h4]
    dsimp [val]
    omega
  · have h2 : 2 ^ k / 2 = 2 ^ (k - 1) := by
      have h1 : 2 ^ k = 2 ^ (k - 1) * 2 := by
        have h3 := pow_succ (2 : ℕ) (k - 1)
        have hk' : (k - 1) + 1 = k := by omega
        rw [hk'] at h3
        exact h3
      rw [h1, Nat.mul_comm, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h2]
    exact val_lt_half hk hT
  · intro x8 hx8
    rw [val_bit hk hT ⟨x8, hx8⟩]
    dsimp [word]
    split_ifs <;> omega
  · have hset : (Finset.range k).filter (fun x8 => val k T / 2 ^ x8 % 2 = 1) = insert (k - 2) T := by
      ext x8
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hx8, hx⟩
        rw [val_bit hk hT ⟨x8, hx8⟩] at hx
        dsimp [word] at hx
        by_cases hc : x8 ∈ insert (k - 2) T
        · exact Finset.mem_insert.mp hc
        · rw [if_neg hc] at hx; omega
      · rintro (rfl | hxT)
        · have hlt : k - 2 < k := by omega
          refine ⟨hlt, ?_⟩
          rw [val_bit hk hT ⟨k - 2, hlt⟩]
          simp [word]
        · have hx8 : x8 < k := by have := Finset.mem_range.mp (hT hxT); omega
          refine ⟨hx8, ?_⟩
          rw [val_bit hk hT ⟨x8, hx8⟩]
          simp [word, hxT]
    rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
    omega

lemma val_inj {k : ℕ} (hk : 3 ≤ k) {T T' : Finset ℕ}
    (hT : T ⊆ Finset.range (k - 2)) (hT' : T' ⊆ Finset.range (k - 2))
    (h : val k T = val k T') : T = T' := by
  ext i
  constructor
  · intro hi
    have hik : i < k := by have := Finset.mem_range.mp (hT hi); omega
    have h1 : word k T ⟨i, hik⟩ = 1 := by
      simp [word, hi]
    have h2 : word k T' ⟨i, hik⟩ = 1 := by
      rw [← val_bit hk hT' ⟨i, hik⟩, ← h, val_bit hk hT ⟨i, hik⟩]
      exact h1
    have h3 : i ∈ insert (k - 2) T' := by
      by_contra hc
      have hz : word k T' ⟨i, hik⟩ = 0 := by simp [word, hc]
      omega
    rcases Finset.mem_insert.mp h3 with rfl | h3'
    · have := Finset.mem_range.mp (hT hi); omega
    · exact h3'
  · intro hi
    have hik : i < k := by have := Finset.mem_range.mp (hT' hi); omega
    have h1 : word k T' ⟨i, hik⟩ = 1 := by
      simp [word, hi]
    have h2 : word k T ⟨i, hik⟩ = 1 := by
      rw [← val_bit hk hT ⟨i, hik⟩, h, val_bit hk hT' ⟨i, hik⟩]
      exact h1
    have h3 : i ∈ insert (k - 2) T := by
      by_contra hc
      have hz : word k T ⟨i, hik⟩ = 0 := by simp [word, hc]
      omega
    rcases Finset.mem_insert.mp h3 with rfl | h3'
    · have := Finset.mem_range.mp (hT' hi); omega
    · exact h3'

lemma slice_card_ge {k j : ℕ} (hk : 3 ≤ k) (hkj : k ≤ 4 * j) :
    (k - 2).choose (j - 1) ≤ (slice k j).card := by
  have hj : 1 ≤ j := by omega
  have hcard : ((Finset.range (k - 2)).powersetCard (j - 1)).card = (k - 2).choose (j - 1) := by
    rw [Finset.card_powersetCard, Finset.card_range]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (val k) ?_ ?_
  · intro T hT
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hT
    exact val_mem_slice hk hj hsub hc
  · intro T hT T' hT' hval
    exact val_inj hk (Finset.mem_powersetCard.mp hT).1 (Finset.mem_powersetCard.mp hT').1 hval

/-! ### real powers -/

lemma three_pow_le_two_pow (t : ℕ) :
    (3:ℝ)^((3*t : ℕ):ℝ) ≤ (2:ℝ)^((195/41:ℝ)*(t:ℝ)) := by
  have h1 : (3:ℝ)^(41:ℕ) ≤ (2:ℝ)^(65:ℕ) := by norm_num
  have h2 : (3:ℝ)^((41*t : ℕ):ℝ) ≤ (2:ℝ)^((65*t : ℕ):ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_mul, pow_mul]
    gcongr
  have h3 : ((3:ℝ)^((41*t : ℕ):ℝ))^(3/41:ℝ) ≤ ((2:ℝ)^((65*t : ℕ):ℝ))^(3/41:ℝ) :=
    Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h4 : ((3:ℝ)^((41*t : ℕ):ℝ))^(3/41:ℝ) = (3:ℝ)^((3*t : ℕ):ℝ) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h5 : ((2:ℝ)^((65*t : ℕ):ℝ))^(3/41:ℝ) = (2:ℝ)^((195/41:ℝ)*(t:ℝ)) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h4, h5] at h3
  exact h3

lemma four_pow_div_three_pow (t : ℕ) :
    (2:ℝ)^((133/41:ℝ)*(t:ℝ)) ≤ (4:ℝ)^((4*t : ℕ):ℝ)/(3:ℝ)^((3*t : ℕ):ℝ) := by
  have h4 : (4:ℝ)^((4*t : ℕ):ℝ) = (2:ℝ)^(8*(t:ℝ)) := by
    have hb : (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h4, le_div_iff₀ (by positivity)]
  calc (2:ℝ)^((133/41:ℝ)*(t:ℝ)) * (3:ℝ)^((3*t : ℕ):ℝ)
      ≤ (2:ℝ)^((133/41:ℝ)*(t:ℝ)) * (2:ℝ)^((195/41:ℝ)*(t:ℝ)) := by
        gcongr
        exact three_pow_le_two_pow t
    _ = (2:ℝ)^(((133/41:ℝ)*(t:ℝ)) + ((195/41:ℝ)*(t:ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    _ = (2:ℝ)^(8*(t:ℝ)) := by
        congr 1
        ring

lemma nat_le_two_pow_div (n : ℕ) (hn : 4000 ≤ n) : n ≤ 2 ^ (n / 200) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n < 4200
    · have h20 : 20 ≤ n / 200 := by omega
      calc n ≤ 4199 := by omega
        _ ≤ 2 ^ 20 := by norm_num
        _ ≤ 2 ^ (n / 200) := Nat.pow_le_pow_right (by norm_num) h20
    · have h2 : 4000 ≤ n - 200 := by omega
      have ih' := ih (n - 200) (by omega) h2
      have hdiv : n / 200 = (n - 200) / 200 + 1 := by omega
      calc n ≤ 2 * (n - 200) := by omega
        _ ≤ 2 * 2 ^ ((n - 200) / 200) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ ((n - 200) / 200 + 1) := by rw [pow_succ]; ring
        _ = 2 ^ (n / 200) := by rw [hdiv]

lemma nat_le_two_rpow (n : ℕ) (hn : 4000 ≤ n) : (n : ℝ) ≤ (2:ℝ) ^ ((n : ℝ) / 200) := by
  have h := nat_le_two_pow_div n hn
  have h'' : ((n : ℕ) : ℝ) ≤ (2:ℝ) ^ ((n / 200 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h
  exact h''.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    simpa using Nat.cast_div_le (α := ℝ) (m := n) (n := 200)))


/-! ### the exceptional-set input -/

/-- Fifth root of a fifth-power bound. -/
lemma card_le_rpow {a b : ℕ} (h : a ^ 5 ≤ b ^ 4) :
    (a : ℝ) ≤ (b : ℝ) ^ (4 / 5 : ℝ) := by
  have hc : (a : ℝ) ^ (5 : ℕ) ≤ (b : ℝ) ^ (4 : ℕ) := by
    have hc' : ((a ^ 5 : ℕ) : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_pow] using hc'
  have hroot : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hc (by norm_num)
  have h1 : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = (a : ℝ) := by
    rw [← Real.rpow_natCast (a : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg a)]
    have he : ((5 : ℕ) : ℝ) * (1 / 5) = 1 := by norm_num
    rw [he, Real.rpow_one]
  have h2 : ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) = (b : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (b : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b)]
    have he : ((4 : ℕ) : ℝ) * (1 / 5) = 4 / 5 := by norm_num
    rw [he]
  rw [h1, h2] at hroot
  exact hroot

lemma pow_div_four (k : ℕ) (hk : 2 ≤ k) : 2 ^ k / 4 = 2 ^ (k - 2) := by
  have h1 : 2 ^ k = 2 ^ (k - 2) * 4 := by
    have h2 := pow_add (2 : ℕ) (k - 2) 2
    have hk' : (k - 2) + 2 = k := by omega
    rw [hk'] at h2
    simpa using h2
  rw [h1, Nat.mul_comm, Nat.mul_div_cancel_left _ (by norm_num)]

lemma pow_div_two (k : ℕ) (hk : 1 ≤ k) : 2 ^ k / 2 = 2 ^ (k - 1) := by
  have h1 : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have h3 := pow_succ (2 : ℕ) (k - 1)
    have hk' : (k - 1) + 1 = k := by omega
    rw [hk'] at h3
    exact h3
  rw [h1, Nat.mul_comm, Nat.mul_div_cancel_left _ (by norm_num)]

end Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux


open Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux

theorem Conjectures.Cuts.Task16efd0237886da3bd13ba9b9 :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∀ (x3 x4 : ℕ), x3 ≤ (4 : ℕ) * x4 → (4 : ℕ) * x4 ≤ (3 : ℕ) * x3 → ↑{x7 ∈ {x7 ∈ Finset.Ico ((2 : ℕ) ^ x3 / (4 : ℕ)) ((2 : ℕ) ^ x3 / (2 : ℕ)) | (∀ x8 < x3, x7 / (2 : ℕ) ^ x8 % (2 : ℕ) ≤ (1 : ℕ)) ∧ {x8 ∈ Finset.range x3 | x7 / (2 : ℕ) ^ x8 % (2 : ℕ) = (1 : ℕ)}.card = x4} | Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x2 * ((1 : ℝ) + ↑{x7 ∈ Finset.Ico ((2 : ℕ) ^ x3 / (4 : ℕ)) ((2 : ℕ) ^ x3 / (2 : ℕ)) | (∀ x8 < x3, x7 / (2 : ℕ) ^ x8 % (2 : ℕ) ≤ (1 : ℕ)) ∧ {x8 ∈ Finset.range x3 | x7 / (2 : ℕ) ^ x8 % (2 : ℕ) = (1 : ℕ)}.card = x4}.card) ^ ((1 : ℝ) - x1) := by
  classical
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  set K : ℕ := max 1000000 (max (X₀ + 10) 4)
  refine ⟨1 / 1000, (2 : ℝ) ^ (K : ℕ), by norm_num, by norm_num, pow_pos (by norm_num) K, ?_⟩
  intro k j hkj hjk
  have hex : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
  rw [hex]
  set Exc : Finset ℕ := (Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).filter
    (fun x7 => Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + 1), Nat.Prime x8 ∧ Nat.Prime (x7 - x8))
  change ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K : ℕ) *
    ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000)
  have hbase : (1 : ℝ) ≤ ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hk : k < K
  · have hsub : Exc ⊆ Finset.Ico (2 ^ k / 4) (2 ^ k / 2) := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hcard1 : Exc.card ≤ (Finset.Ico (2 ^ k / 4) (2 ^ k / 2)).card :=
      Finset.card_le_card hsub
    have hcard2 : (Finset.Ico (2 ^ k / 4) (2 ^ k / 2)).card ≤ 2 ^ K := by
      rw [Nat.card_Ico]
      have hp : 2 ^ k / 2 ≤ 2 ^ K := by
        calc 2 ^ k / 2 ≤ 2 ^ k := Nat.div_le_self _ _
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ^ k / 2 - 2 ^ k / 4 ≤ 2 ^ k / 2 := Nat.sub_le _ _
        _ ≤ 2 ^ K := hp
    have hreal : ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K : ℕ) := by
      have hc : ((Exc.card : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hcard1.trans hcard2
      simpa using hc
    calc ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K : ℕ) := hreal
      _ = (2 : ℝ) ^ (K : ℕ) * 1 := by ring
      _ ≤ (2 : ℝ) ^ (K : ℕ) * ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000) := by
          gcongr
  · obtain ⟨hkM, hk2⟩ := max_le_iff.mp (by omega : K ≤ k)
    obtain ⟨hkX, hk4⟩ := max_le_iff.mp hk2
    have hX4 : 2 ^ k / 4 = 2 ^ (k - 2) := Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.pow_div_four k (by omega)
    have hX2 : 2 ^ k / 2 = 2 ^ (k - 1) := Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.pow_div_two k (by omega)
    set X : ℕ := 2 ^ k / 4
    have hXval : X = 2 ^ (k - 2) := hX4
    have h2X : 2 * X = 2 ^ k / 2 := by
      rw [hX2, hXval]
      have hk' : k - 1 = (k - 2) + 1 := by omega
      rw [hk', pow_succ]
      ring
    have hXge : X₀ ≤ X := by
      rw [hXval]
      have hlt : k - 2 < 2 ^ (k - 2) := (k - 2).lt_two_pow_self
      omega
    have hX4ge : 4 ≤ X := by
      rw [hXval]
      have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    let G : ℕ → ℕ := fun m =>
      ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card
    let L : ℕ := Nat.log 2 X / 2
    let E : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
      0 < ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card)
    have hE5 : E.card ^ 5 ≤ X ^ 4 := hX₀ X hXge
    have hL : 1 ≤ Nat.log 2 X / 2 := by
      have hlog : 2 ≤ Nat.log 2 X := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
        omega
      omega
    have hT1 : (Exc.filter (fun m => m + 2 < 2 * X)).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
      · intro m hm
        obtain ⟨hmE, hlt⟩ := Finset.mem_filter.mp hm
        obtain ⟨hms, hev, hno⟩ := Finset.mem_filter.mp hmE
        obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hms).1
        have hG : G m = 0 := by
          unfold G
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp
          rintro ⟨hpp, hqp⟩
          exact hno ⟨p, hp, hpp, hqp⟩
        have hsub : m + 2 - 2 ^ 1 = m := by norm_num
        have hzero : G (m + 2 - 2 ^ 1) = 0 := by rw [hsub]; exact hG
        have hev2 : Even (m + 2) := by
          obtain ⟨a, ha⟩ := hev
          exact ⟨a + 1, by omega⟩
        have hmem : m + 2 ∈ E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hev2, ?_⟩
          refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩⟩
          exact hzero
        exact hmem
      · intro a _ b _ hab
        dsimp only at hab
        omega
    have hT2 : (Exc.filter (fun m => ¬ m + 2 < 2 * X)).card ≤ 2 := by
      have hsub : Exc.filter (fun m => ¬ m + 2 < 2 * X) ⊆ Finset.Icc (2 * X - 2) (2 * X - 1) := by
        intro m hm
        obtain ⟨hmE, hlt⟩ := Finset.mem_filter.mp hm
        obtain ⟨hms, _, _⟩ := Finset.mem_filter.mp hmE
        obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hms).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc (Exc.filter (fun m => ¬ m + 2 < 2 * X)).card
          ≤ (Finset.Icc (2 * X - 2) (2 * X - 1)).card := Finset.card_le_card hsub
        _ = 2 := by
            rw [Nat.card_Icc]
            omega
    have hcard : Exc.card ≤ E.card + 2 := by
      have hsplit : (Exc.filter (fun m => m + 2 < 2 * X)).card +
          (Exc.filter (fun m => ¬ m + 2 < 2 * X)).card = Exc.card :=
        Finset.card_filter_add_card_filter_not (s := Exc) (fun m => m + 2 < 2 * X)
      omega
    have hEreal : (E.card : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.card_le_rpow hE5
    have hExc : ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k : ℝ) - 2)) + 2 := by
      have h1 : ((Exc.card : ℕ) : ℝ) ≤ (E.card : ℝ) + 2 := by
        have hc : ((Exc.card : ℕ) : ℝ) ≤ ((E.card + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
        simpa using hc
      have hXrpow : (X : ℝ) = (2 : ℝ) ^ ((k - 2 : ℕ) : ℝ) := by
        rw [hXval, Real.rpow_natCast, Nat.cast_pow]
        norm_num
      have h2 : (X : ℝ) ^ (4 / 5 : ℝ) = (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k : ℝ) - 2)) := by
        rw [hXrpow, ← Real.rpow_mul (by norm_num)]
        congr 1
        rw [Nat.cast_sub (by omega)]
        ring
      linarith
    have hbig : (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k : ℝ) - 2)) + 2 ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ)) := by
      have hsplit : (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k : ℝ) - 2)) * (2 : ℝ) ^ (8 / 5 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have h8 : (2 : ℝ) ≤ (2 : ℝ) ^ (8 / 5 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 : ℝ) ≤ 8 / 5)
        rwa [Real.rpow_one] at h
      have hge1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * ((k : ℝ) - 2)) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
          have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          linarith : (1 : ℝ) ≤ (4 / 5 : ℝ) * ((k : ℝ) - 2))
        rwa [Real.rpow_one] at h
      rw [hsplit]
      nlinarith
    have hExc2 : ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ)) := by
      linarith
    set t : ℕ := (k - 2) / 4
    have h4t : 4 * t ≤ k - 2 := by omega
    have h4t' : k - 2 ≤ 4 * t + 3 := by omega
    have hchoose : (4 * t).choose t ≤ (Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card := by
      have h1 : (4 * t).choose t ≤ (k - 2).choose t := Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.choose_le_choose_top h4t
      have ht : t = (k - 2) / 4 := rfl
      rw [ht] at h1
      have h2 : (k - 2).choose ((k - 2) / 4) ≤ (k - 2).choose (j - 1) :=
        Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.choose_quarter_le (by omega) (by omega)
      have h3 : (k - 2).choose (j - 1) ≤ (Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card := Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice_card_ge (by omega) hkj
      exact h1.trans (h2.trans h3)
    have hB : (4 : ℝ) ^ ((4 * t : ℕ) : ℝ) ≤
        (((4 * t).choose t : ℕ) : ℝ) * (3 : ℝ) ^ ((3 * t : ℕ) : ℝ) * ((4 * t + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast choose_four_mul_bound t
    have hC : (2 : ℝ) ^ ((133 / 41 : ℝ) * (t : ℝ)) ≤
        (((4 * t).choose t : ℕ) : ℝ) * ((4 * t + 1 : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ ((133 / 41 : ℝ) * (t : ℝ))
          ≤ (4 : ℝ) ^ ((4 * t : ℕ) : ℝ) / (3 : ℝ) ^ ((3 * t : ℕ) : ℝ) :=
            Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.four_pow_div_three_pow t
        _ ≤ (((4 * t).choose t : ℕ) : ℝ) * ((4 * t + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            calc (4 : ℝ) ^ ((4 * t : ℕ) : ℝ)
                ≤ (((4 * t).choose t : ℕ) : ℝ) * (3 : ℝ) ^ ((3 * t : ℕ) : ℝ) *
                    ((4 * t + 1 : ℕ) : ℝ) := hB
              _ = (((4 * t).choose t : ℕ) : ℝ) * ((4 * t + 1 : ℕ) : ℝ) *
                    (3 : ℝ) ^ ((3 * t : ℕ) : ℝ) := by ring
    have hD : ((4 * t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((4 * t + 1 : ℕ) : ℝ) / 200) :=
      Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.nat_le_two_rpow (4 * t + 1) (by omega)
    have hN : (2 : ℝ) ^ ((133 / 41 : ℝ) * (t : ℝ) - ((4 * t + 1 : ℕ) : ℝ) / 200) ≤
        ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) := by
      rw [Real.rpow_sub (by norm_num), div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ ((133 / 41 : ℝ) * (t : ℝ))
          ≤ (((4 * t).choose t : ℕ) : ℝ) * ((4 * t + 1 : ℕ) : ℝ) := hC
        _ ≤ (((4 * t).choose t : ℕ) : ℝ) * (2 : ℝ) ^ (((4 * t + 1 : ℕ) : ℝ) / 200) := by
            gcongr
        _ ≤ ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) * (2 : ℝ) ^ (((4 * t + 1 : ℕ) : ℝ) / 200) := by
            have hc : (((4 * t).choose t : ℕ) : ℝ) ≤ ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) := by
              exact_mod_cast hchoose
            gcongr
    have hexp : (4 / 5 : ℝ) * (k : ℝ) ≤
        (999 / 1000 : ℝ) * ((133 / 41 : ℝ) * (t : ℝ) - ((4 * t + 1 : ℕ) : ℝ) / 200) := by
      have htk : (k : ℝ) - 5 ≤ 4 * (t : ℝ) := by
        have h1 : ((k - 2 : ℕ) : ℝ) ≤ ((4 * t + 3 : ℕ) : ℝ) := Nat.cast_le.mpr h4t'
        rw [Nat.cast_sub (by omega)] at h1
        push_cast at h1
        linarith
      have hkMr : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
      push_cast
      linarith
    have hfin : (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ)) ≤
        ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000) := by
      calc (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ))
          ≤ (2 : ℝ) ^ ((999 / 1000 : ℝ) * ((133 / 41 : ℝ) * (t : ℝ) -
              ((4 * t + 1 : ℕ) : ℝ) / 200)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 : ℝ) ^ ((133 / 41 : ℝ) * (t : ℝ) - ((4 * t + 1 : ℕ) : ℝ) / 200)) ^
              ((999 / 1000 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
        _ ≤ (((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) : ℝ) ^ ((999 / 1000 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hN (by norm_num)
        _ ≤ ((1 : ℝ) + (((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) : ℝ)) ^ ((999 : ℝ) / 1000) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hx2 : (1 : ℝ) ≤ (2 : ℝ) ^ (K : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg K)
    calc ((Exc.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * (k : ℝ)) := hExc2
      _ ≤ ((1 : ℝ) + (((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ) : ℝ)) ^ ((999 : ℝ) / 1000) := hfin
      _ = 1 * ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000) := by ring
      _ ≤ (2 : ℝ) ^ (K : ℕ) * ((1 : ℝ) + ((Conjectures.Cuts.Task16efd0237886da3bd13ba9b9_aux.slice k j).card : ℕ)) ^ ((999 : ℝ) / 1000) := by
          gcongr
