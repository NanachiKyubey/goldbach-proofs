import Mathlib

/-!
Refutation of `L-goldbach-cut-80952cc01bfc30360e60c7a6`.

The cut claims: there is a threshold `x1` such that for every `x2, x3` with `x1 ≤ x2`,
`x2 ≤ x3^2`, `x3 ≤ x2`, one has

  `13 * x3 ≤ 100 * #{x7 ∈ Ico (x2 + 3*x3/4) (x2 + x3) | Odd x7 ∧ (Romanov condition)}`.

The filtered finset is contained in the odd elements of that interval, whose length is `x3/4`;
hence the count is at most `x3/8 + O(1)`, so the right-hand side is at most `12.5 * x3 + O(1)`,
while the left-hand side is `13 * x3`: impossible for large `x3`.  The hypotheses are
compatible with arbitrarily large `x3` (take `x2 = x3`), so no threshold works.

Concretely, for `K ≥ 1` take `x2 = x3 = 8K`.  Then `3 * x3 / 4 = 6K`, so the window is
`Ico (14K) (16K)`, which contains exactly `K` odd numbers (they are `2k+1` with `7K ≤ k < 8K`).
Hence the count is `≤ K` and `100 * count ≤ 100K < 104K = 13 * x3`.  Choosing `K = x1 + 1`
makes `x1 ≤ x2`, `x2 ≤ x3^2` and `x3 ≤ x2` hold, so no threshold can work.

Method adapted from the fleet refutations of the sibling cuts `L-goldbach-cut-7c48ea5d04503bb8fe8daba7`
and `L-goldbach-cut-14bcb4545c036633e9c459ef` (same parent, same quarter-window shape).
-/

namespace Refute80952cc01bfc30360e60c7a6

/-- The odd elements of `Ico (14K) (16K)` inject into `Ico (7K) (8K)` via `n ↦ n / 2`. -/
lemma card_odd_Ico_le (K : ℕ) :
    ((Finset.Ico (14 * K) (16 * K)).filter Odd).card ≤ K := by
  have hinj : Set.InjOn (fun n : ℕ => n / 2) ↑((Finset.Ico (14 * K) (16 * K)).filter Odd) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    rcases hx.2 with ⟨a, rfl⟩
    rcases hy.2 with ⟨b, rfl⟩
    have h1 : (2 * a + 1) / 2 = a := by omega
    have h2 : (2 * b + 1) / 2 = b := by omega
    dsimp only at hxy
    rw [h1, h2] at hxy
    omega
  have hsub : ((Finset.Ico (14 * K) (16 * K)).filter Odd).image (fun n : ℕ => n / 2) ⊆
      Finset.Ico (7 * K) (8 * K) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn.2 with ⟨a, rfl⟩
    rw [Finset.mem_Ico]
    have h1 : (2 * a + 1) / 2 = a := by omega
    omega
  have hcard : ((Finset.Ico (14 * K) (16 * K)).filter Odd).card =
      (((Finset.Ico (14 * K) (16 * K)).filter Odd).image (fun n : ℕ => n / 2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  calc (((Finset.Ico (14 * K) (16 * K)).filter Odd).image (fun n : ℕ => n / 2)).card
      ≤ (Finset.Ico (7 * K) (8 * K)).card := Finset.card_le_card hsub
    _ = K := by rw [Nat.card_Ico]; omega

/-- The filtered finset of the cut statement, at `x2 = x3 = 8K`, has at most `K` elements. -/
lemma card_filter_le (K : ℕ) :
    {x7 ∈ Finset.Ico ((8 : ℕ) * K + (3 : ℕ) * ((8 : ℕ) * K) / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card ≤ K := by
  have hsub : {x7 ∈ Finset.Ico ((8 : ℕ) * K + (3 : ℕ) * ((8 : ℕ) * K) / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card} ⊆
      (Finset.Ico (14 * K) (16 * K)).filter Odd := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, hx.2.1⟩
    rw [Finset.mem_Ico] at hx ⊢
    have e1 : (3 : ℕ) * ((8 : ℕ) * K) / 4 = 6 * K := by omega
    omega
  exact (Finset.card_le_card hsub).trans (card_odd_Ico_le K)

theorem not_cut :
    ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 →
      (13 : ℕ) * x3 ≤ (100 : ℕ) *
        {x7 ∈ Finset.Ico (x2 + (3 : ℕ) * x3 / (4 : ℕ)) (x2 + x3) |
          Odd x7 ∧ (0 : ℕ) <
            {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
              Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  rintro ⟨x1, h⟩
  set K := x1 + 1
  have hK : 1 ≤ K := by omega
  have hsq : (8 : ℕ) * K ≤ ((8 : ℕ) * K) ^ (2 : ℕ) := by
    have hpos : 1 ≤ (8 : ℕ) * K := by omega
    calc (8 : ℕ) * K = (8 : ℕ) * K * 1 := (Nat.mul_one _).symm
      _ ≤ (8 : ℕ) * K * ((8 : ℕ) * K) := Nat.mul_le_mul_left _ hpos
      _ = ((8 : ℕ) * K) ^ (2 : ℕ) := by ring
  have hmain := h ((8 : ℕ) * K) ((8 : ℕ) * K) (by omega) hsq (le_refl _)
  have hcard := card_filter_le K
  have hlt : (100 : ℕ) * {x7 ∈ Finset.Ico ((8 : ℕ) * K + (3 : ℕ) * ((8 : ℕ) * K) / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card ≤ 100 * K :=
    Nat.mul_le_mul_left 100 hcard
  omega

end Refute80952cc01bfc30360e60c7a6

open Refute80952cc01bfc30360e60c7a6 in
theorem Conjectures.Cuts.Refutec9f54071a0fffc9b0c26dea5 : ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico (x2 + (3 : ℕ) * x3 / (4 : ℕ)) (x2 + x3) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  first
  | exact Refute80952cc01bfc30360e60c7a6.not_cut
  | exact Refute80952cc01bfc30360e60c7a6.card_filter_le
  | exact Refute80952cc01bfc30360e60c7a6.card_odd_Ico_le
