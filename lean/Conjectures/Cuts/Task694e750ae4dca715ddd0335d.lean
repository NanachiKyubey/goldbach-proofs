import Mathlib

namespace Conjectures.Cuts.Task694e750ae4dca715ddd0335d_aux

private def dig (b n i : ℕ) : ℕ := n / b ^ i % b

private theorem eq_of_digits_eq (b : ℕ) (hb : 0 < b) :
    ∀ (k n m : ℕ), n < b ^ k → m < b ^ k → (∀ i < k, dig b n i = dig b m i) → n = m := by
  intro k
  induction k with
  | zero =>
    intro n m hn hm _
    simp only [pow_zero] at hn hm
    omega
  | succ k ih =>
    intro n m hn hm hd
    have hd0 : n % b = m % b := by
      have h := hd 0 (Nat.succ_pos k)
      simpa [dig] using h
    have hn' : n / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb]
      have hp : b ^ (k + 1) = b ^ k * b := by rw [pow_succ]
      omega
    have hm' : m / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb]
      have hp : b ^ (k + 1) = b ^ k * b := by rw [pow_succ]
      omega
    have hd' : ∀ i < k, dig b (n / b) i = dig b (m / b) i := by
      intro i hi
      have h := hd (i + 1) (by omega)
      have hp : b * b ^ i = b ^ (i + 1) := by rw [pow_succ']
      simp only [dig, Nat.div_div_eq_div_mul, hp] at h ⊢
      exact h
    have hq : n / b = m / b := ih (n / b) (m / b) hn' hm' hd'
    have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have h2 : b * (m / b) + m % b = m := Nat.div_add_mod m b
    rw [hq] at h1
    omega

private theorem other_eq {a b u v w : ℕ} (hab : a ≠ b)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) (hw : w = a ∨ w = b)
    (huw : u ≠ w) (hvw : v ≠ w) : u = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

private theorem card_le_two {b : ℕ} (hb : 0 < b) {x3 : Finset ℕ} (hx3 : x3.card = 2)
    {x8 : ℕ} {x9 : Finset ℕ}
    (h : ∀ (n : ℕ), n ∈ x9 ↔ n < b ^ x8 ∧ (∀ i < x8, n / b ^ i % b ∈ x3) ∧
      ∀ (i : ℕ), i + (1 : ℕ) < x8 → n / b ^ i % b ≠ n / b ^ (i + (1 : ℕ)) % b) :
    x9.card ≤ 2 := by
  rcases Nat.eq_zero_or_pos x8 with rfl | hx8
  · have hsub : x9 ⊆ {0} := by
      intro n hn
      have hn' := (h n).mp hn
      simp only [pow_zero] at hn'
      have h0 : n = 0 := by omega
      simp [h0]
    calc x9.card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := by simp
  · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hx3
    have hmaps : Set.MapsTo (fun n => n % b) (x9 : Set ℕ) ({a, c} : Finset ℕ) := by
      intro n hn
      have hn' := (h n).mp hn
      have h0 : n / b ^ 0 % b ∈ ({a, c} : Finset ℕ) := hn'.2.1 0 hx8
      simpa using h0
    have hinj : Set.InjOn (fun n => n % b) (x9 : Set ℕ) := by
      intro n hn m hm hnm
      have hn' := (h n).mp hn
      have hm' := (h m).mp hm
      have hd : ∀ i, i < x8 → dig b n i = dig b m i := by
        intro i
        induction i with
        | zero =>
          intro _
          simpa [dig] using hnm
        | succ i ih =>
          intro hi
          have hi' : i < x8 := by omega
          have hw : dig b n i = dig b m i := ih hi'
          have hu : dig b n (i + 1) = a ∨ dig b n (i + 1) = c := by
            simpa [dig] using hn'.2.1 (i + 1) hi
          have hv : dig b m (i + 1) = a ∨ dig b m (i + 1) = c := by
            simpa [dig] using hm'.2.1 (i + 1) hi
          have hwmem : dig b n i = a ∨ dig b n i = c := by
            simpa [dig] using hn'.2.1 i hi'
          have huw : dig b n (i + 1) ≠ dig b n i := Ne.symm (hn'.2.2 i hi)
          have hvw : dig b m (i + 1) ≠ dig b n i :=
            fun hEq => hm'.2.2 i hi (hEq.trans hw).symm
          exact other_eq hac hu hv hwmem huw hvw
      exact eq_of_digits_eq b hb x8 n m hn'.1 hm'.1 hd
    have hcard := Finset.card_le_card_of_injOn (fun n => n % b) hmaps hinj
    calc x9.card ≤ ({a, c} : Finset ℕ).card := hcard
      _ = 2 := hx3

end Conjectures.Cuts.Task694e750ae4dca715ddd0335d_aux

theorem Conjectures.Cuts.Task694e750ae4dca715ddd0335d :
∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, x3.card = (2 : ℕ) → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6) := by
  intro x1 hx1 x3 _ hx3
  refine ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x8 x9 hx9 x11 hsub _
  have h9 : x9.card ≤ 2 :=
    Conjectures.Cuts.Task694e750ae4dca715ddd0335d_aux.card_le_two (by omega) hx3 hx9
  have h11 : x11.card ≤ x9.card := Finset.card_le_card hsub
  have h11r : (x11.card : ℝ) ≤ 2 := by exact_mod_cast le_trans h11 h9
  have hbase : (1 : ℝ) ≤ 1 + (x9.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (x9.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow : (1 : ℝ) ≤ ((1 : ℝ) + (x9.card : ℝ)) ^ ((1 : ℝ) - 1 / 2) :=
    Real.one_le_rpow hbase (by norm_num)
  linarith
