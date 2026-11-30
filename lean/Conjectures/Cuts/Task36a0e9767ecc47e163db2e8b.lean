import Mathlib

/-!
Boundary case of the forbidden-neighbour digit cut: if the allowed digit set has
exactly two elements, then every admissible digit string of length `k` is forced
to alternate, hence is determined by its lowest digit.  Therefore at most two
admissible numbers live below `b ^ k`, and in particular in the lower half
interval.

zh: 数字集恰有两个元素时，允许位串必然交替，故由最低位唯一决定。
en: With exactly two allowed digits, admissible strings alternate and are determined by the lowest digit.
-/

private theorem digit_det {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ} (_hDb : D ⊆ Finset.range b)
    (hD2 : D.card = 2) :
    ∀ (k n m : ℕ), n < b ^ k → m < b ^ k →
      (∀ i < k, n / b ^ i % b ∈ D) →
      (∀ i < k, i + 1 < k → n / b ^ i % b ≠ n / b ^ (i + 1) % b) →
      (∀ i < k, m / b ^ i % b ∈ D) →
      (∀ i < k, i + 1 < k → m / b ^ i % b ≠ m / b ^ (i + 1) % b) →
      n % b = m % b → n = m := by
  intro k
  induction k with
  | zero =>
    intro n m hltn hltm _ _ _ _ _
    rw [pow_zero] at hltn hltm
    omega
  | succ j ih =>
    intro n m hltn hltm hn hna hm hma h0
    cases j with
    | zero =>
      have hltn1 : n < b := by simpa using hltn
      have hltm1 : m < b := by simpa using hltm
      calc n = n % b := (Nat.mod_eq_of_lt hltn1).symm
        _ = m % b := h0
        _ = m := Nat.mod_eq_of_lt hltm1
    | succ t =>
      have hbpos : 0 < b := by omega
      have keyn : ∀ i : ℕ, (n / b) / b ^ i = n / b ^ (i + 1) := by
        intro i
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
      have keym : ∀ i : ℕ, (m / b) / b ^ i = m / b ^ (i + 1) := by
        intro i
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
      have hn' : ∀ i < t + 1, (n / b) / b ^ i % b ∈ D := by
        intro i hi
        rw [keyn i]
        exact hn (i + 1) (by omega)
      have hna' : ∀ i < t + 1, i + 1 < t + 1 →
          (n / b) / b ^ i % b ≠ (n / b) / b ^ (i + 1) % b := by
        intro i hi hi1
        rw [keyn i, keyn (i + 1)]
        exact hna (i + 1) (by omega) (by omega)
      have hm' : ∀ i < t + 1, (m / b) / b ^ i % b ∈ D := by
        intro i hi
        rw [keym i]
        exact hm (i + 1) (by omega)
      have hma' : ∀ i < t + 1, i + 1 < t + 1 →
          (m / b) / b ^ i % b ≠ (m / b) / b ^ (i + 1) % b := by
        intro i hi hi1
        rw [keym i, keym (i + 1)]
        exact hma (i + 1) (by omega) (by omega)
      have hmul : b ^ (t + 1) * b = b ^ (t + 2) := by
        rw [← Nat.pow_succ]
      have hnb : n / b < b ^ (t + 1) := by
        rw [Nat.div_lt_iff_lt_mul hbpos, hmul]
        exact hltn
      have hmb : m / b < b ^ (t + 1) := by
        rw [Nat.div_lt_iff_lt_mul hbpos, hmul]
        exact hltm
      have hdD : n % b ∈ D := by simpa using hn 0 (by omega)
      have hne_n : n / b % b ≠ n % b := by
        have h : n % b ≠ n / b % b := by simpa using hna 0 (by omega) (by omega)
        exact h.symm
      have hne_m : m / b % b ≠ n % b := by
        have h : m % b ≠ m / b % b := by simpa using hma 0 (by omega) (by omega)
        rw [← h0] at h
        exact h.symm
      have hcard : (D.erase (n % b)).card = 1 := by
        rw [Finset.card_erase_of_mem hdD, hD2]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hd1 : n / b % b ∈ D := by simpa using hn 1 (by omega)
      have hd2 : m / b % b ∈ D := by simpa using hm 1 (by omega)
      have e1 : n / b % b = x := by
        have hmem : n / b % b ∈ ({x} : Finset ℕ) := by
          rw [← hx]
          exact Finset.mem_erase.mpr ⟨hne_n, hd1⟩
        simpa using hmem
      have e2 : m / b % b = x := by
        have hmem : m / b % b ∈ ({x} : Finset ℕ) := by
          rw [← hx]
          exact Finset.mem_erase.mpr ⟨hne_m, hd2⟩
        simpa using hmem
      have hlow : n / b % b = m / b % b := by rw [e1, e2]
      have hih := ih (n / b) (m / b) hnb hmb hn' hna' hm' hma' hlow
      calc n = n / b * b + n % b := (Nat.div_add_mod' n b).symm
        _ = m / b * b + m % b := by rw [hih, h0]
        _ = m := Nat.div_add_mod' m b

theorem Conjectures.Cuts.Task36a0e9767ecc47e163db2e8b :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → x3.card = (2 : ℕ) → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), (2 : ℕ) ≤ x9 → ↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ x9 / (2 : ℕ)) | (∀ x12 < x9, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x9, x12 + (1 : ℕ) < x9 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x8 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ x9 / (2 : ℕ)) | (∀ x12 < x9, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x9, x12 + (1 : ℕ) < x9 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7) := by
  intro b hb D hsub hc hD2
  refine ⟨(1 / 2 : ℝ), 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k hk
  let S : Finset ℕ := {n ∈ Finset.range (b ^ k / 2) | (∀ i < k, n / b ^ i % b ∈ D) ∧ ∀ i < k, i + 1 < k → n / b ^ i % b ≠ n / b ^ (i + 1) % b}
  let B : Finset ℕ := {n ∈ S | Even n ∧ ¬∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)}
  let A : Finset ℕ := {n ∈ Finset.range (b ^ k) | (∀ i < k, n / b ^ i % b ∈ D) ∧ ∀ i < k, i + 1 < k → n / b ^ i % b ≠ n / b ^ (i + 1) % b}
  have hA : A.card ≤ 2 := by
    rw [← hD2]
    refine Finset.card_le_card_of_injOn (fun n : ℕ => n % b) ?_ ?_
    · intro n hn
      have hmem := (Finset.mem_filter.mp hn).2.1 0 (by omega)
      simpa using hmem
    · intro n hn m hm heq
      exact digit_det hb hsub hD2 k n m
        (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        (fun i hi => (Finset.mem_filter.mp hn).2.1 i hi)
        (fun i hi hi1 => (Finset.mem_filter.mp hn).2.2 i hi hi1)
        (fun i hi => (Finset.mem_filter.mp hm).2.1 i hi)
        (fun i hi hi1 => (Finset.mem_filter.mp hm).2.2 i hi hi1) heq
  have hSA : S ⊆ A := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h1) (Nat.div_le_self _ _)), h2⟩
  have hBA : B ⊆ A := by
    intro n hn
    exact hSA (Finset.mem_filter.mp hn).1
  have hB2 : B.card ≤ 2 := le_trans (Finset.card_le_card hBA) hA
  change (B.card : ℝ) ≤ 2 * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - 1 / 2)
  have hBreal : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB2
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  have hbase : (1 : ℝ) ≤ 1 + (S.card : ℝ) := by linarith
  have hpow : (1 : ℝ) ≤ (1 + (S.card : ℝ)) ^ ((1 : ℝ) - 1 / 2) := by
    apply Real.one_le_rpow hbase
    norm_num
  nlinarith
