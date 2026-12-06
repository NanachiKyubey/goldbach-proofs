import Mathlib

/-!
# Goldbach.DigitsSieveAuxFarey: the abstract Farey counting lemma (module M6)

Pure real analysis, no digits.  Notation: `nr u = min (fract u) (1 - fract u)` is the distance to
the nearest integer, `env D u = 1 / max 1 (2 D nr u)` is the envelope of the normalised Dirichlet
kernel of length `D`, and `cw m = 1 / max 1 (2 m)` is the weight of the `m`-th cell.

`farey_count`: a finite family of points `x i` which are pairwise `1/N`-separated modulo `1`
(`N ≥ 1`), any centre `y` and any `D ≥ N` satisfy
`∑_i env D (x i - y) ≤ 3 + log N`.
Proof: the cell `⌊N fract(x i - y)⌋` is injective on the family (two points in one cell are closer
than `1/N`), a point in cell `m` has `nr ≥ min (m, N - 1 - m) / N`, hence
`env ≤ cw m + cw (N - 1 - m)`, and `2 ∑_{m < N} cw m = 2 + H_{N-1} ≤ 3 + log N`.
-/

namespace Goldbach
namespace DigitsSieve

open Finset

/-- Distance to the nearest integer, written with the fractional part. -/
noncomputable def nr (u : ℝ) : ℝ := min (Int.fract u) (1 - Int.fract u)

/-- Envelope `1 / max 1 (2 D ‖u‖)` of the normalised Dirichlet kernel of length `D`. -/
noncomputable def env (D u : ℝ) : ℝ := 1 / max 1 (2 * D * nr u)

/-- The weight `1 / max 1 (2 m)` of the `m`-th cell. -/
noncomputable def cw (m : ℕ) : ℝ := 1 / max 1 (2 * (m : ℝ))

lemma one_le_max_pos (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le one_pos (le_max_left 1 x)

lemma nr_nonneg (u : ℝ) : 0 ≤ nr u :=
  le_min (Int.fract_nonneg u) (by linarith [Int.fract_lt_one u])

lemma env_nonneg (D u : ℝ) : 0 ≤ env D u := by
  unfold env
  exact div_nonneg zero_le_one (one_le_max_pos _).le

lemma cw_nonneg (m : ℕ) : 0 ≤ cw m := by
  unfold cw
  exact div_nonneg zero_le_one (one_le_max_pos _).le

/-- `2 ∑_{m < N} cw m ≤ 3 + log N`. -/
lemma sum_cw_le (N : ℕ) (hN : 1 ≤ N) : 2 * ∑ m ∈ range N, cw m ≤ 3 + Real.log N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ']
  have h0 : cw 0 = 1 := by simp [cw]
  have h1 : ∀ m ∈ range n, cw (m + 1) = (1 / 2) * ((m : ℝ) + 1)⁻¹ := by
    intro m _
    unfold cw
    have hm : (1 : ℝ) ≤ 2 * (((m + 1 : ℕ)) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      linarith
    rw [max_eq_right hm]
    push_cast
    field_simp
  rw [sum_congr rfl h1, ← mul_sum, h0]
  have hh : ∑ m ∈ range n, ((m : ℝ) + 1)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic]
  rw [hh]
  have hle := harmonic_le_one_add_log n
  have hlog : Real.log (n : ℝ) ≤ Real.log (((n + 1 : ℕ)) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
  linarith

lemma cell_lt (N : ℕ) (hN : 1 ≤ N) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    ⌊(N : ℝ) * f⌋₊ < N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_lt (mul_nonneg hN'.le hf0)]
  exact mul_lt_of_lt_one_right hN' hf1

/-- A point in cell `c = ⌊N f⌋` has envelope at most `cw c + cw (N - 1 - c)`. -/
lemma env_aux (N : ℕ) (hN : 1 ≤ N) (D f : ℝ) (hD : (N : ℝ) ≤ D) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    1 / max 1 (2 * D * min f (1 - f)) ≤
      cw ⌊(N : ℝ) * f⌋₊ + cw (N - 1 - ⌊(N : ℝ) * f⌋₊) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcN := cell_lt N hN f hf0 hf1
  obtain ⟨c, hc⟩ : ∃ c, c = ⌊(N : ℝ) * f⌋₊ := ⟨_, rfl⟩
  rw [← hc] at hcN ⊢
  have hc1 : (c : ℝ) ≤ N * f := by rw [hc]; exact Nat.floor_le (mul_nonneg hN'.le hf0)
  have hc2 : (N : ℝ) * f < c + 1 := by rw [hc]; exact Nat.lt_floor_add_one _
  have hD0 : 0 ≤ D := le_trans hN'.le hD
  have hcw1 := cw_nonneg c
  have hcw2 := cw_nonneg (N - 1 - c)
  rcases le_total f (1 - f) with h | h
  · rw [min_eq_left h]
    have hh : 1 / max 1 (2 * D * f) ≤ cw c := by
      unfold cw
      apply one_div_le_one_div_of_le (one_le_max_pos _)
      apply max_le_max (le_refl 1)
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hf0]
    linarith
  · rw [min_eq_right h]
    have hcast : ((N - 1 - c : ℕ) : ℝ) = (N : ℝ) - 1 - c := by
      have h1 : c + 1 ≤ N := hcN
      rw [show N - 1 - c = N - (c + 1) by omega, Nat.cast_sub h1]
      push_cast; ring
    have hh : 1 / max 1 (2 * D * (1 - f)) ≤ cw (N - 1 - c) := by
      unfold cw
      apply one_div_le_one_div_of_le (one_le_max_pos _)
      apply max_le_max (le_refl 1)
      rw [hcast]
      nlinarith [mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hf1.le)]
    linarith

/-- **Abstract Farey counting lemma.** A finite family of points that are pairwise `1/N`-separated
modulo `1` has total kernel envelope at most `3 + log N` around any centre `y`, for `D ≥ N`. -/
theorem farey_count {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℤ, (1 : ℝ) / N ≤ |x i - x j - n|)
    (y D : ℝ) (hD : (N : ℝ) ≤ D) :
    ∑ i ∈ s, env D (x i - y) ≤ 3 + Real.log N := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨c, hc⟩ : ∃ c : ι → ℕ, ∀ i, c i = ⌊(N : ℝ) * Int.fract (x i - y)⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hcN : ∀ i, c i < N := fun i => by
    rw [hc i]; exact cell_lt N hN _ (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hinj : Set.InjOn c s := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i hi j hj hne (⌊x i - y⌋ - ⌊x j - y⌋)
    have hfi := Int.floor_add_fract (x i - y)
    have hfj := Int.floor_add_fract (x j - y)
    have hdiff : x i - x j - (((⌊x i - y⌋ - ⌊x j - y⌋ : ℤ) : ℝ)) =
        Int.fract (x i - y) - Int.fract (x j - y) := by
      push_cast; linarith
    rw [hdiff] at h
    have hi1 : (c i : ℝ) ≤ N * Int.fract (x i - y) := by
      rw [hc i]; exact Nat.floor_le (mul_nonneg hN'.le (Int.fract_nonneg _))
    have hi2 : (N : ℝ) * Int.fract (x i - y) < c i + 1 := by
      rw [hc i]; exact Nat.lt_floor_add_one _
    have hj1 : (c j : ℝ) ≤ N * Int.fract (x j - y) := by
      rw [hc j]; exact Nat.floor_le (mul_nonneg hN'.le (Int.fract_nonneg _))
    have hj2 : (N : ℝ) * Int.fract (x j - y) < c j + 1 := by
      rw [hc j]; exact Nat.lt_floor_add_one _
    have hcij : (c i : ℝ) = c j := by exact_mod_cast hij
    have h3 : |(N : ℝ) * (Int.fract (x i - y) - Int.fract (x j - y))| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hN'] at h3
    have hlt : |Int.fract (x i - y) - Int.fract (x j - y)| < 1 / N := by
      rw [lt_div_iff₀ hN']; linarith
    exact absurd h (not_le.2 hlt)
  calc ∑ i ∈ s, env D (x i - y)
      ≤ ∑ i ∈ s, (cw (c i) + cw (N - 1 - c i)) := by
        refine sum_le_sum (fun i _ => ?_)
        rw [hc i]
        unfold env nr
        exact env_aux N hN D _ hD (Int.fract_nonneg _) (Int.fract_lt_one _)
    _ = ∑ m ∈ s.image c, (cw m + cw (N - 1 - m)) :=
        (sum_image (f := fun m => cw m + cw (N - 1 - m)) hinj).symm
    _ ≤ ∑ m ∈ range N, (cw m + cw (N - 1 - m)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨i, _, rfl⟩ := mem_image.1 hm
          exact mem_range.2 (hcN i)
        · intro m _ _
          exact add_nonneg (cw_nonneg _) (cw_nonneg _)
    _ = 2 * ∑ m ∈ range N, cw m := by
        rw [sum_add_distrib, sum_range_reflect cw N]; ring
    _ ≤ 3 + Real.log N := sum_cw_le N hN

end DigitsSieve
end Goldbach
