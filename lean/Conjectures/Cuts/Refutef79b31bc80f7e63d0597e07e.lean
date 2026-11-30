import Mathlib

/-!
Refutation of `L-goldbach-cut-7c48ea5d04503bb8fe8daba7`.

The cut claims: there is a threshold `x1` such that for every `x2, x3` with
`x1 ≤ x2`, `x2 ≤ x3^2`, `x3 ≤ x2`, one has

  `13 * x3 ≤ 100 * #{x7 ∈ Ico (x2 + x3/4) (x2 + x3/2) | Odd x7 ∧ (Romanov condition)}`.

The filtered finset is a subset of the odd elements of that interval, and the interval has
length `x3/4`, hence at most about `x3/8` odd elements.  So the right-hand side is at most
`100 * (x3/8 + O(1)) = 12.5 * x3 + O(1)`, while the left-hand side is `13 * x3`: the
inequality is impossible for large `x3`.

Concretely, for `K ≥ 1` take `x2 = x3 = 8K`.  Then `x3/4 = 2K`, `x3/2 = 4K`, so the window is
`Ico (10K) (12K)`, which contains exactly `K` odd numbers (they are `2k+1` with `5K ≤ k < 6K`).
Hence the count is `≤ K` and `100 * count ≤ 100K < 104K = 13 * x3`.  Choosing `K = x1 + 1`
makes `x1 ≤ x2` and `x2 ≤ x3^2`, `x3 ≤ x2` hold, so no threshold works.
-/

namespace Refute7c48ea5d04503bb8fe8daba7

/-- The odd elements of `Ico (10K) (12K)` inject into `Ico (5K) (6K)` via `n ↦ n / 2`. -/
lemma card_odd_Ico_le (K : ℕ) :
    ((Finset.Ico (10 * K) (12 * K)).filter Odd).card ≤ K := by
  have hinj : Set.InjOn (fun n : ℕ => n / 2) ↑((Finset.Ico (10 * K) (12 * K)).filter Odd) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    rcases hx.2 with ⟨a, rfl⟩
    rcases hy.2 with ⟨b, rfl⟩
    have h1 : (2 * a + 1) / 2 = a := by omega
    have h2 : (2 * b + 1) / 2 = b := by omega
    dsimp only at hxy
    rw [h1, h2] at hxy
    omega
  have hsub : ((Finset.Ico (10 * K) (12 * K)).filter Odd).image (fun n : ℕ => n / 2) ⊆
      Finset.Ico (5 * K) (6 * K) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn.2 with ⟨a, rfl⟩
    rw [Finset.mem_Ico]
    have h1 : (2 * a + 1) / 2 = a := by omega
    omega
  have hcard : ((Finset.Ico (10 * K) (12 * K)).filter Odd).card =
      (((Finset.Ico (10 * K) (12 * K)).filter Odd).image (fun n : ℕ => n / 2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  calc (((Finset.Ico (10 * K) (12 * K)).filter Odd).image (fun n : ℕ => n / 2)).card
      ≤ (Finset.Ico (5 * K) (6 * K)).card := Finset.card_le_card hsub
    _ = K := by rw [Nat.card_Ico]; omega

/-- The filtered finset of the cut statement, at `x2 = x3 = 8K`, has at most `K` elements. -/
lemma card_filter_le (K : ℕ) :
    {x7 ∈ Finset.Ico ((8 : ℕ) * K + (8 : ℕ) * K / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K / (2 : ℕ)) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card ≤ K := by
  have hsub : {x7 ∈ Finset.Ico ((8 : ℕ) * K + (8 : ℕ) * K / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K / (2 : ℕ)) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card} ⊆
      (Finset.Ico (10 * K) (12 * K)).filter Odd := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, hx.2.1⟩
    rw [Finset.mem_Ico] at hx ⊢
    have e1 : (8 : ℕ) * K / 4 = 2 * K := by omega
    have e2 : (8 : ℕ) * K / 2 = 4 * K := by omega
    omega
  exact (Finset.card_le_card hsub).trans (card_odd_Ico_le K)

theorem not_cut :
    ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 →
      (13 : ℕ) * x3 ≤ (100 : ℕ) *
        {x7 ∈ Finset.Ico (x2 + x3 / (4 : ℕ)) (x2 + x3 / (2 : ℕ)) |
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
  have hlt : (100 : ℕ) * {x7 ∈ Finset.Ico ((8 : ℕ) * K + (8 : ℕ) * K / (4 : ℕ))
        ((8 : ℕ) * K + (8 : ℕ) * K / (2 : ℕ)) |
      Odd x7 ∧ (0 : ℕ) <
        {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) |
          Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card ≤ 100 * K :=
    Nat.mul_le_mul_left 100 hcard
  omega

end Refute7c48ea5d04503bb8fe8daba7

open Refute7c48ea5d04503bb8fe8daba7 in
theorem Conjectures.Cuts.Refutef79b31bc80f7e63d0597e07e : ¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico (x2 + x3 / (4 : ℕ)) (x2 + x3 / (2 : ℕ)) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  first
  | exact Refute7c48ea5d04503bb8fe8daba7.not_cut
  | exact Refute7c48ea5d04503bb8fe8daba7.card_filter_le
  | exact Refute7c48ea5d04503bb8fe8daba7.card_odd_Ico_le
