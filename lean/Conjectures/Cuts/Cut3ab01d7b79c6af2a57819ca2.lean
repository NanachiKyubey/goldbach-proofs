import Mathlib

-- child 1 zh: 对充分大的偶数 n，可行移位中使 n 不能写成两素数之和的指数少于一半。
-- child 1 en: For every large even n, fewer than half of the admissible shifts fail to write n as a sum of two primes.
-- child 2 zh: 对充分大的偶数 n，可行移位中使 n+2 不能写成两素数之和的指数少于一半。
-- child 2 en: For every large even n, fewer than half of the admissible shifts fail to write n+2 as a sum of two primes.

theorem Conjectures.Cuts.Cut3ab01d7b79c6af2a57819ca2
    (h1 : let A := fun n : ℕ => (Finset.range (n+1)).filter (fun e => 2 ≤ e ∧ (2^e)^2 ≤ n)
          let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
          let B := fun n : ℕ => (A n).filter (fun e => G (n - 2^e) = 0)
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → 2 * (B n).card < (A n).card)
    (h2 : let A := fun n : ℕ => (Finset.range (n+1)).filter (fun e => 2 ≤ e ∧ (2^e)^2 ≤ n)
          let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
          let B := fun n : ℕ => (A n).filter (fun e => G (n - 2^e) = 0)
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → 2 * (B (n+2)).card < (A n).card) :
    (let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ N : ℕ, ∀ n ≥ N, Even n → ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧ 0 < G (n-2^e) ∧ 0 < G (n+2-2^e)) := by
  classical
  let G : ℕ → ℕ := fun m => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
  let A : ℕ → Finset ℕ := fun n => (Finset.range (n+1)).filter (fun e => 2 ≤ e ∧ (2^e)^2 ≤ n)
  let B : ℕ → Finset ℕ := fun n => (A n).filter (fun e => G (n - 2^e) = 0)
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → 2 * (B n).card < (A n).card at h1
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → 2 * (B (n+2)).card < (A n).card at h2
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧ 0 < G (n-2^e) ∧ 0 < G (n+2-2^e)
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn hev
  have hn1 : N1 ≤ n := (le_max_left N1 N2).trans hn
  have hn2 : N2 ≤ n := (le_max_right N1 N2).trans hn
  have hb1 : 2 * (B n).card < (A n).card := h1 n hn1 hev
  have hb2 : 2 * (B (n+2)).card < (A n).card := h2 n hn2 hev
  have hUnion : (B n ∪ B (n+2)).card < (A n).card := by
    have h := Finset.card_union_add_card_inter (B n) (B (n+2))
    omega
  have hex : ∃ e, e ∈ A n ∧ e ∉ B n ∪ B (n+2) := by
    by_contra h
    have hsub : A n ⊆ B n ∪ B (n+2) := by
      intro e he
      by_contra hne
      exact h ⟨e, he, hne⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨e, heA, heB⟩ := hex
  have he2 : 2 ≤ e := (Finset.mem_filter.mp heA).2.1
  have hpow : (2^e)^2 ≤ n := (Finset.mem_filter.mp heA).2.2
  have hG1 : 0 < G (n - 2^e) := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact heB (by
      simp only [Finset.mem_union]
      exact Or.inl (Finset.mem_filter.mpr ⟨heA, h0⟩))
  have heA2 : e ∈ A (n+2) := by
    change e ∈ (Finset.range (n+2+1)).filter (fun e => 2 ≤ e ∧ (2^e)^2 ≤ n+2)
    have h1' : e ∈ (Finset.range (n+1)).filter (fun e => 2 ≤ e ∧ (2^e)^2 ≤ n) := heA
    simp only [Finset.mem_filter, Finset.mem_range] at h1' ⊢
    obtain ⟨h1a, h1b, h1c⟩ := h1'
    exact ⟨by omega, h1b, by omega⟩
  have hG2 : 0 < G (n+2 - 2^e) := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact heB (by
      simp only [Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr ⟨heA2, h0⟩))
  exact ⟨e, he2, hpow, hG1, hG2⟩
