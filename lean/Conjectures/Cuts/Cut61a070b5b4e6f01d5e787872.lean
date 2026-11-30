import Mathlib

-- child 1 en: At every sufficiently large even Goldbach exception m, strictly fewer than half of the exponents e from 3 to m with 4^e at most m give another exception at m+4-2^e.
-- child 1 zh: 对每个充分大的哥德巴赫例外偶数 m，在从 3 到 m 且满足 4^e ≤ m 的指数中，使 m+4−2^e 也是例外的指数严格少于一半。
-- child 2 en: At every sufficiently large even Goldbach exception m, for each d equal to 2 or 6 separately, at most half of the exponents e from 3 to m with 4^e at most m give an exception at m+d-2^e.
-- child 2 zh: 对每个充分大的哥德巴赫例外偶数 m，分别取 d 为 2 和 6，在从 3 到 m 且满足 4^e ≤ m 的指数中，使 m+d−2^e 也是例外的指数至多占一半。

theorem Conjectures.Cuts.Cut61a070b5b4e6f01d5e787872
    (h₁ : let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
          let K := fun m : ℕ => (Finset.Icc 3 m).filter (fun e => ((2:ℕ)^e)^2 ≤ m)
          ∃ M : ℕ, ∀ m ≥ M, Even m → G m = 0 →
            2 * ((K m).filter (fun e => G (m+4-2^e) = 0)).card < (K m).card)
    (h₂ : let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
          let K := fun m : ℕ => (Finset.Icc 3 m).filter (fun e => ((2:ℕ)^e)^2 ≤ m)
          ∃ M : ℕ, ∀ m ≥ M, Even m → G m = 0 → ∀ d : ℕ, d = 2 ∨ d = 6 →
            2 * ((K m).filter (fun e => G (m+d-2^e) = 0)).card ≤ (K m).card) :
    (let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ N : ℕ, ∀ n ≥ N, Even n → ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧ 0 < G (n-2^e) ∧ 0 < G (n+2-2^e)) := by
  classical
  let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
  let K := fun m : ℕ => (Finset.Icc 3 m).filter (fun e => ((2:ℕ)^e)^2 ≤ m)
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  have rescue (m d : ℕ) (hmA : A ≤ m) (hmB : B ≤ m) (hm : Even m)
      (hz : G m = 0) (hd : d = 2 ∨ d = 6) :
      ∃ e ∈ K m, 0 < G (m+4-2^e) ∧ 0 < G (m+d-2^e) := by
    let same := (K m).filter (fun e => G (m+4-2^e) = 0)
    let other := (K m).filter (fun e => G (m+d-2^e) = 0)
    have hs : 2 * same.card < (K m).card := hA m hmA hm hz
    have ho : 2 * other.card ≤ (K m).card := hB m hmB hm hz d hd
    by_contra! h
    have hc : K m ⊆ same ∪ other := by
      intro e he
      by_cases hzero : G (m+4-2^e) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hzero⟩)
      · have hp := h e he (Nat.pos_of_ne_zero hzero)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by omega⟩)
    have hu := (Finset.card_le_card hc).trans (Finset.card_union_le same other)
    omega
  refine ⟨max A B + 16, ?_⟩
  intro n hn hEven
  obtain ⟨k,hk⟩ := hEven
  change ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧ 0 < G (n-2^e) ∧ 0 < G (n+2-2^e)
  have ha : A ≤ max A B := le_max_left _ _
  have hb : B ≤ max A B := le_max_right _ _
  by_cases hleft : G (n-4) = 0
  · have hm : Even (n-4) := ⟨k-2, by omega⟩
    obtain ⟨e,he,hg,hg'⟩ := rescue (n-4) 6 (by omega) (by omega) hm hleft (Or.inr rfl)
    obtain ⟨hrange,hsq⟩ := Finset.mem_filter.mp he
    have he3 := (Finset.mem_Icc.mp hrange).1
    rw [show n-4+4 = n by omega] at hg
    rw [show n-4+6 = n+2 by omega] at hg'
    exact ⟨e, by omega, by omega, hg, hg'⟩
  · by_cases hright : G (n-2) = 0
    · have hm : Even (n-2) := ⟨k-1, by omega⟩
      obtain ⟨e,he,hg,hg'⟩ := rescue (n-2) 2 (by omega) (by omega) hm hright (Or.inl rfl)
      obtain ⟨hrange,hsq⟩ := Finset.mem_filter.mp he
      have he3 := (Finset.mem_Icc.mp hrange).1
      rw [show n-2+4 = n+2 by omega] at hg
      rw [show n-2+2 = n by omega] at hg'
      exact ⟨e, by omega, by omega, hg', hg⟩
    · exact ⟨2, by decide, by norm_num; omega, by simpa using Nat.pos_of_ne_zero hleft,
        by simpa [show n+2-4 = n-2 by omega] using Nat.pos_of_ne_zero hright⟩
