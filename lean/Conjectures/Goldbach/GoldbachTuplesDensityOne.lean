import Mathlib
import Conjectures.Goldbach.GoldbachTwinsDensityOne

/-!
# Goldbach tuples have density one

The verified theorem `Conjectures.Goldbach.BinaryShiftExceptionUnion` (through
`Conjectures.Goldbach.GoldbachTwins.goldbach_twins_density_one`) shows that for all but
`O(Y^(4/5))` even `m ∈ [Y, 2Y − 2)` both `m` and `m − 2` are sums of two primes.  Applying
this at `Y = X + 2j` for `0 ≤ j ≤ K` shows: for every `K` and every large `X`, all but
`(K + 1) · 32^(1/5) · (X + 2K)^(4/5)` even `n ∈ [X, 2X − 2K − 2)` have
`n, n + 2, …, n + 2K` all sums of two primes.  The theorem is stated with fifth powers to
avoid real roots.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace GoldbachTwins

open Finset Classical

/-- There is `X₀` such that for every `K` and every `X ≥ X₀ + 2K`, the number of even
`n ∈ [X, 2X − 2K − 2)` for which some `n + 2j` (`0 ≤ j ≤ K`) is not a sum of two primes,
raised to the fifth power, is at most `(K + 1)^5 · 32 · (X + 2K)^4`. -/
theorem goldbach_tuples_density_one :
    ∃ X₀ : ℕ, ∀ K X : ℕ, X₀ + 2 * K ≤ X →
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧
        ∃ j : ℕ, j ≤ K ∧ G (n + 2 * j) = 0)).card : ℝ) ^ 5 ≤
        ((K + 1 : ℕ) : ℝ) ^ 5 * 32 * ((X + 2 * K : ℕ) : ℝ) ^ 4 := by
  obtain ⟨X₀, hT⟩ := goldbach_twins_density_one
  refine ⟨X₀, ?_⟩
  intro K X hX
  set Ymax := X + 2 * K
  set M : ℝ := (32 * (Ymax : ℝ) ^ 4) ^ (1 / 5 : ℝ)
  have hM5 : M ^ 5 = 32 * (Ymax : ℝ) ^ 4 := by
    dsimp [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hA : ∀ j : ℕ, j ≤ K →
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ≤ M := by
    intro j hj
    have hY : X₀ ≤ X + 2 * j := by omega
    have hT' := hT (X + 2 * j) hY
    have hinj : Set.InjOn (fun n => n + 2 * j)
        ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)) := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    have himg : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).image
        (fun n => n + 2 * j) ⊆
        (Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0)) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnI, heven, hG0⟩
      have hnI' := Finset.mem_Ico.mp hnI
      have heven' : Even (n + 2 * j) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨r + j, by omega⟩
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heven', Or.inl hG0⟩
    have hcard : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card ≤
        ((Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card := by
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg
      omega
    have hle : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ≤
        (((Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card : ℝ) := by
      exact_mod_cast hcard
    have h5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ^ 5 ≤
        32 * ((X + 2 * j : ℕ) : ℝ) ^ 4 := by
      have hp := pow_le_pow_left₀ (by positivity) hle 5
      linarith [hp, hT']
    have hYle : ((X + 2 * j : ℕ) : ℝ) ≤ (Ymax : ℝ) := by
      have : X + 2 * j ≤ Ymax := by dsimp [Ymax]; omega
      exact_mod_cast this
    have hle5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ^ 5 ≤
        M ^ 5 := by
      have h4 : ((X + 2 * j : ℕ) : ℝ) ^ 4 ≤ (Ymax : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hYle 4
      linarith [h5, hM5, h4]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity : (0 : ℝ) ≤ M)
      (by norm_num : (5 : ℕ) ≠ 0)).mp hle5
  set B := (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧
    ∃ j : ℕ, j ≤ K ∧ G (n + 2 * j) = 0)
  have hsub : B ⊆ (Finset.range (K + 1)).biUnion (fun j =>
      (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, ⟨j, hj, hG0⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hnI, heven, hG0⟩
  have hcardB : B.card ≤ ∑ j ∈ Finset.range (K + 1),
      ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (K + 1)) (t := fun j =>
      (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0))
    exact h1.trans h2
  have hsum : (∑ j ∈ Finset.range (K + 1),
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ)) ≤
      ((K + 1 : ℕ) : ℝ) * M := by
    calc (∑ j ∈ Finset.range (K + 1),
          (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range (K + 1), M :=
          Finset.sum_le_sum fun j hj => hA j (by have := Finset.mem_range.mp hj; omega)
      _ = ((K + 1 : ℕ) : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_range]
          simp
  have hB : (B.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * M := by
    have h1 : (B.card : ℝ) ≤ ∑ j ∈ Finset.range (K + 1),
        (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) := by
      exact_mod_cast hcardB
    linarith
  have hpow : (B.card : ℝ) ^ 5 ≤ (((K + 1 : ℕ) : ℝ) * M) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hB 5
  have hexp : (((K + 1 : ℕ) : ℝ) * M) ^ 5 = ((K + 1 : ℕ) : ℝ) ^ 5 * 32 * (Ymax : ℝ) ^ 4 := by
    rw [mul_pow, hM5]
    ring
  linarith

/-- Symmetric form: there is `X₀` such that for every `K` and every `X ≥ X₀ + 2K`, the
number of even `n ∈ [X, 2X − 2K − 2)` for which some `n + 2j` or `n − 2j` (`0 ≤ j ≤ K`) is
not a sum of two primes, raised to the fifth power, is at most
`(2(K + 1))^5 · 32 · (X + 2K)^4`. -/
theorem goldbach_symmetric_tuples_density_one :
    ∃ X₀ : ℕ, ∀ K X : ℕ, X₀ + 2 * K ≤ X →
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧
        ∃ j : ℕ, j ≤ K ∧ (G (n + 2 * j) = 0 ∨ G (n - 2 * j) = 0))).card : ℝ) ^ 5 ≤
        ((2 * (K + 1) : ℕ) : ℝ) ^ 5 * 32 * ((X + 2 * K : ℕ) : ℝ) ^ 4 := by
  obtain ⟨X₀, hT⟩ := goldbach_twins_density_one
  refine ⟨X₀, ?_⟩
  intro K X hX
  set Ymax := X + 2 * K
  set M : ℝ := (32 * (Ymax : ℝ) ^ 4) ^ (1 / 5 : ℝ)
  have hM5 : M ^ 5 = 32 * (Ymax : ℝ) ^ 4 := by
    dsimp [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hAminus : ∀ j : ℕ, j ≤ K →
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).card : ℝ) ≤ M := by
    intro j hj
    have hY : X₀ ≤ X - 2 * j := by omega
    have hT' := hT (X - 2 * j) hY
    have hinj : Set.InjOn (fun n => n - 2 * j)
        ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      omega
    have himg : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).image
        (fun n => n - 2 * j) ⊆
        (Finset.Ico (X - 2 * j) (2 * (X - 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0)) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnI, heven, hG0⟩
      have hnI' := Finset.mem_Ico.mp hnI
      have heven' : Even (n - 2 * j) := by
        obtain ⟨r, hr⟩ := heven
        refine ⟨r - j, ?_⟩
        omega
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heven', Or.inl hG0⟩
    have hcard : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).card ≤
        ((Finset.Ico (X - 2 * j) (2 * (X - 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card := by
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg
      omega
    have hle : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).card : ℝ) ≤
        (((Finset.Ico (X - 2 * j) (2 * (X - 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card : ℝ) := by
      exact_mod_cast hcard
    have h5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).card : ℝ) ^ 5 ≤
        32 * ((X - 2 * j : ℕ) : ℝ) ^ 4 := by
      have hp := pow_le_pow_left₀ (by positivity) hle 5
      linarith [hp, hT']
    have hYle : ((X - 2 * j : ℕ) : ℝ) ≤ (Ymax : ℝ) := by
      have : X - 2 * j ≤ Ymax := by dsimp [Ymax]; omega
      exact_mod_cast this
    have hle5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)).card : ℝ) ^ 5 ≤
        M ^ 5 := by
      have h4 : ((X - 2 * j : ℕ) : ℝ) ^ 4 ≤ (Ymax : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hYle 4
      linarith [h5, hM5, h4]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity : (0 : ℝ) ≤ M)
      (by norm_num : (5 : ℕ) ≠ 0)).mp hle5
  have hAplus : ∀ j : ℕ, j ≤ K →
      (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ≤ M := by
    intro j hj
    have hY : X₀ ≤ X + 2 * j := by omega
    have hT' := hT (X + 2 * j) hY
    have hinj : Set.InjOn (fun n => n + 2 * j)
        ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)) := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    have himg : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).image
        (fun n => n + 2 * j) ⊆
        (Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0)) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnI, heven, hG0⟩
      have hnI' := Finset.mem_Ico.mp hnI
      have heven' : Even (n + 2 * j) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨r + j, by omega⟩
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heven', Or.inl hG0⟩
    have hcard : ((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card ≤
        ((Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card := by
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg
      omega
    have hle : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ≤
        (((Finset.Ico (X + 2 * j) (2 * (X + 2 * j) - 2)).filter (fun m => Even m ∧
          (G m = 0 ∨ G (m - 2) = 0))).card : ℝ) := by
      exact_mod_cast hcard
    have h5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ^ 5 ≤
        32 * ((X + 2 * j : ℕ) : ℝ) ^ 4 := by
      have hp := pow_le_pow_left₀ (by positivity) hle 5
      linarith [hp, hT']
    have hYle : ((X + 2 * j : ℕ) : ℝ) ≤ (Ymax : ℝ) := by
      have : X + 2 * j ≤ Ymax := by dsimp [Ymax]; omega
      exact_mod_cast this
    have hle5 : (((Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)).card : ℝ) ^ 5 ≤
        M ^ 5 := by
      have h4 : ((X + 2 * j : ℕ) : ℝ) ^ 4 ≤ (Ymax : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hYle 4
      linarith [h5, hM5, h4]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity : (0 : ℝ) ≤ M)
      (by norm_num : (5 : ℕ) ≠ 0)).mp hle5
  set B := (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧
    ∃ j : ℕ, j ≤ K ∧ (G (n + 2 * j) = 0 ∨ G (n - 2 * j) = 0))
  let A : ℕ → Finset ℕ := fun j =>
    (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n + 2 * j) = 0)
  let Am : ℕ → Finset ℕ := fun j =>
    (Finset.Ico X (2 * X - 2 * K - 2)).filter (fun n => Even n ∧ G (n - 2 * j) = 0)
  have hsub : B ⊆ (Finset.range (K + 1)).biUnion (fun j => A j ∪ Am j) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, ⟨j, hj, hbad⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [A, Am]
    rcases hbad with hG0 | hG0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, heven, hG0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, heven, hG0⟩)
  have hcardB : B.card ≤ ∑ j ∈ Finset.range (K + 1), (A j ∪ Am j).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (K + 1)) (t := fun j => A j ∪ Am j)
    exact h1.trans h2
  have hsum : (∑ j ∈ Finset.range (K + 1), (((A j ∪ Am j).card : ℕ) : ℝ)) ≤
      ((2 * (K + 1) : ℕ) : ℝ) * M := by
    calc (∑ j ∈ Finset.range (K + 1), (((A j ∪ Am j).card : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range (K + 1),
            ((((A j).card : ℕ) : ℝ) + (((Am j).card : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := Finset.card_union_le (A j) (Am j)
          exact_mod_cast this
      _ ≤ ∑ _j ∈ Finset.range (K + 1), (M + M) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ K := by have := Finset.mem_range.mp hj; omega
          have h1 := hAplus j hj'
          have h2 := hAminus j hj'
          linarith
      _ = ((2 * (K + 1) : ℕ) : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_range]
          simp
          ring
  have hB : (B.card : ℝ) ≤ ((2 * (K + 1) : ℕ) : ℝ) * M := by
    have h1 : (B.card : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), (((A j ∪ Am j).card : ℕ) : ℝ) := by
      exact_mod_cast hcardB
    linarith
  have hpow : (B.card : ℝ) ^ 5 ≤ (((2 * (K + 1) : ℕ) : ℝ) * M) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hB 5
  have hexp : (((2 * (K + 1) : ℕ) : ℝ) * M) ^ 5 = ((2 * (K + 1) : ℕ) : ℝ) ^ 5 * 32 * (Ymax : ℝ) ^ 4 := by
    rw [mul_pow, hM5]
    ring
  linarith

end GoldbachTwins
end Conjectures.Goldbach
