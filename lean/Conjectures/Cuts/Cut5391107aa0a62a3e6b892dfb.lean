import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Cut5391107aa0a62a3e6b892dfb :
    (∀ ε : ℝ, 0 < ε → ∃ (B : ℝ) (T : ℕ), 0 < B ∧ ∀ N : ℕ, T ≤ N →
      ∀ S : Finset ℕ, (∀ m ∈ S,
        (m ∈ Finset.Icc 4 N ∧ Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=m) ∧
          (3 : ℕ) ∣ m) → (S.card : ℝ) ≤ B * ((N : ℝ) + 1)^((4/7 : ℝ) + ε)) →
    (∀ ε : ℝ, 0 < ε → ∃ (B : ℝ) (T : ℕ), 0 < B ∧ ∀ N : ℕ, T ≤ N →
      ∀ S : Finset ℕ, (∀ m ∈ S,
        (m ∈ Finset.Icc 4 N ∧ Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=m) ∧
          ¬ (3 : ℕ) ∣ m) → (S.card : ℝ) ≤ B * ((N : ℝ) + 1)^((4/7 : ℝ) + ε)) →
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), ↑{x5 ∈ Finset.Icc (4 : ℕ) x4 | (4 : ℕ) ≤ x5 ∧ Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}.card ≤ x3 * (↑x4 + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1) := by
  classical
  intro divisible other ε hε
  have reprIff (m : ℕ) :
      (∃ p ∈ Finset.range (m+1), Nat.Prime p ∧ Nat.Prime (m-p)) ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=m := by
    constructor
    · rintro ⟨p, hmem, hp, hq⟩
      have ple := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
      exact ⟨p, m-p, hp, hq, by omega⟩
    · rintro ⟨p, q, hp, hq, hsum⟩
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_⟩
      rwa [show m-p=q by omega]
  let E (N : ℕ) := @Finset.filter ℕ
    (fun m : ℕ => 4 ≤ m ∧ Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=m)
    (Classical.decPred _) (Finset.Icc 4 N)
  let w (N : ℕ) : ℝ := ((N:ℝ)+1)^((4/7:ℝ)+ε)
  have wpos (N : ℕ) : 0 < w N :=
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one) _
  obtain ⟨A, T, hA, hdiv⟩ := divisible ε hε
  obtain ⟨B, U, hB, hother⟩ := other ε hε
  let M := max T U
  let ratios := (Finset.range (M+1)).image (fun N => ((E N).card:ℝ) / w N)
  have inRatios (N : ℕ) (hn : N ≤ M) : ((E N).card:ℝ) / w N ∈ ratios :=
    Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
  have nonempty : ratios.Nonempty := ⟨_, inRatios 0 (Nat.zero_le _)⟩
  let C := max (A+B) (ratios.max' nonempty)
  have tailC : A+B ≤ C := le_max_left _ _
  refine ⟨C, (add_pos hA hB).trans_le tailC, ?_⟩
  intro N
  have bridge : ((Finset.Icc 4 N).filter (fun m : ℕ => 4 ≤ m ∧ Even m ∧
      ¬ ∃ p ∈ Finset.range (m+1), Nat.Prime p ∧ Nat.Prime (m-p))) = E N := by
    ext m
    simp only [E, Finset.mem_filter, reprIff]
  rw [bridge]
  change ((E N).card:ℝ) ≤ C * w N
  by_cases hn : M ≤ N
  · have common {m : ℕ} (hm : m ∈ E N) :
        m ∈ Finset.Icc 4 N ∧ Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=m := by
      simp only [E, Finset.mem_filter] at hm
      exact ⟨hm.1, hm.2.2⟩
    have l := hdiv N ((le_max_left T U).trans hn) ((E N).filter (fun m : ℕ => 3 ∣ m)) (by
      intro m hm
      obtain ⟨hin, hmod⟩ := Finset.mem_filter.mp hm
      exact ⟨common hin, hmod⟩)
    have r := hother N ((le_max_right T U).trans hn) ((E N).filter (fun m : ℕ => ¬ 3 ∣ m)) (by
      intro m hm
      obtain ⟨hin, hmod⟩ := Finset.mem_filter.mp hm
      exact ⟨common hin, hmod⟩)
    have split := Finset.card_filter_add_card_filter_not (s := E N) (fun m : ℕ => 3 ∣ m)
    calc
      ((E N).card:ℝ) = (((E N).filter (fun m : ℕ => 3 ∣ m)).card:ℝ) +
          (((E N).filter (fun m : ℕ => ¬ 3 ∣ m)).card:ℝ) := by exact_mod_cast split.symm
      _ ≤ A * w N + B * w N := add_le_add l r
      _ = (A+B) * w N := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right tailC (wpos N).le
  · have hmax := Finset.le_max' ratios _ (inRatios N (le_of_lt (Nat.lt_of_not_ge hn)))
    exact (div_le_iff₀ (wpos N)).mp (hmax.trans (le_max_right _ _))
