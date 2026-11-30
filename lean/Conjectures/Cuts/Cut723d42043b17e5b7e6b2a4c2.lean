import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Cut723d42043b17e5b7e6b2a4c2 :
  (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ¬Even x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) →
  (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → Even x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → (∃ d ∈ x3, Even d) → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) →
  ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (4 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6) := by
  classical
  intro hOddBase hEvenBase b hb D hD hcard
  let digit (n i : ℕ) : ℕ := n / b ^ i % b
  let T (k : ℕ) : Finset ℕ := (Finset.range (b ^ k / 4)).filter (fun n =>
    (∀ i < k, digit n i ∈ D) ∧ ∀ i < k, i + 1 < k → digit n i ≠ digit n (i + 1))
  let bad (n : ℕ) : Prop := Even n ∧ ¬∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)
  by_cases bounded : ∀ k, ((T k).filter bad).card ≤ 2
  · refine ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro k
    change (↑((T k).filter bad).card : ℝ) ≤ 2 * (1 + (↑(T k).card : ℝ)) ^ (1 - 1 / 2 : ℝ)
    have hK : (↑((T k).filter bad).card : ℝ) ≤ 2 := by exact_mod_cast bounded k
    have hOne : (1 : ℝ) ≤ 1 + (↑(T k).card : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hPow := Real.one_le_rpow hOne (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num)
    linarith only [hK, hPow]
  · have hThree : 3 ≤ D.card := by
      by_contra hsmall
      have hTwo : D.card = 2 := by omega
      obtain ⟨d, e, hde, hpair⟩ := Finset.card_eq_two.mp hTwo
      have alt {u v w : ℕ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D)
          (huv : u ≠ v) (huw : u ≠ w) : v = w := by
        rw [hpair] at hu hv hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;> omega
      apply bounded
      intro k
      by_cases hz : k = 0
      · subst k
        norm_num [T]
      have inj : (T k).card ≤ D.card := by
        apply Finset.card_le_card_of_injOn (fun n : ℕ => n % b)
        · intro n hn
          obtain ⟨_, hd, _⟩ := Finset.mem_filter.mp (show n ∈ T k from hn)
          simpa [digit] using hd 0 (by omega)
        · intro n hn m hm hnm
          obtain ⟨rn, dn, an⟩ := Finset.mem_filter.mp (show n ∈ T k from hn)
          obtain ⟨rm, dm, am⟩ := Finset.mem_filter.mp (show m ∈ T k from hm)
          have first : n % b = m % b := hnm
          have digits (i : ℕ) : i < k → digit n i = digit m i := by
            induction i with
            | zero => intro _; simpa [digit] using first
            | succ i ih =>
              intro hi
              have hik : i < k := by omega
              apply alt (dn i hik) (dn (i+1) hi) (dm (i+1) hi) (an i hik hi)
              rw [ih hik]
              exact am i hik hi
          have recover (j : ℕ) (hj : j ≤ k) : n / b ^ j = m / b ^ j := by
            refine Nat.decreasingInduction' (m := j) (n := k)
              (motive := fun i => n / b ^ i = m / b ^ i) ?_ hj ?_
            · intro i hik _ hup
              have hq : n / b ^ i / b = m / b ^ i / b := by
                simpa only [Nat.div_div_eq_div_mul, pow_succ] using hup
              have hd : n / b ^ i % b = m / b ^ i % b := digits i hik
              calc
                n / b ^ i = n / b ^ i % b + b * (n / b ^ i / b) := (Nat.mod_add_div _ _).symm
                _ = m / b ^ i % b + b * (m / b ^ i / b) := by rw [hd, hq]
                _ = m / b ^ i := Nat.mod_add_div _ _
            · have htop : b ^ k / 4 ≤ b ^ k := Nat.div_le_self _ _
              rw [Nat.div_eq_of_lt ((Finset.mem_range.mp rn).trans_le htop),
                Nat.div_eq_of_lt ((Finset.mem_range.mp rm).trans_le htop)]
          simpa using recover 0 (Nat.zero_le k)
      exact (Finset.card_filter_le _ _).trans (inj.trans hTwo.le)
    by_cases he : Even b
    · apply hEvenBase b hb he D hD hThree
      by_contra none
      apply bounded
      intro k
      by_cases hz : k = 0
      · subst k
        norm_num [T]
      have h2b : 2 ∣ b := by obtain ⟨v, hv⟩ := he; exact ⟨v, by omega⟩
      have hEmpty : (T k).filter bad = ∅ := by
        ext n
        constructor
        · intro hn
          obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hn
          obtain ⟨_, hd, _⟩ := Finset.mem_filter.mp (show n ∈ T k from hm)
          have hd0 : n % b ∈ D := by simpa [digit] using hd 0 (by omega)
          have hEven : Even n := hbad.1
          have hEven0 : Even (n % b) := Nat.even_iff.mpr
            ((Nat.mod_mod_of_dvd n h2b).trans (Nat.even_iff.mp hEven))
          exact False.elim (none ⟨n % b, hd0, hEven0⟩)
        · simp
      simp [hEmpty]
    · exact hOddBase b hb he D hD hThree
