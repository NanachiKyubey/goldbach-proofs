import Goldbach.SubrootQuarterModel

/-! Retain both bounds on the witnesses constructed for the fourfold difference set. -/

namespace Goldbach.SubrootQuarter
open Finset Bogolyubov
open scoped Classical Pointwise

private theorem separate_parameters {n u r t : ℕ} (hu : 0 < u) (hn : 0 < n)
    (hsize : n ≤ 2 ^ (1 + t * ((128 * (t + 5 + 1)) ^ 2 * (t + 2))) * u)
    (hr : (r : ℝ) ≤ 128 * Real.log ((n : ℝ) / u)) :
    (r : ℝ) + 1 ≤ 2 ^ 30 * ((t : ℝ) + 1) ^ (4 : ℕ) ∧
    Real.log (8 * (↑(16 * 2 ^ t * (r + 1) : ℕ) : ℝ)) ≤ 256 * ((t : ℝ) + 1) := by
  let q := 1 + t * ((128 * (t + 5 + 1)) ^ 2 * (t + 2))
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hdiv : (n : ℝ) / u ≤ (2 : ℝ) ^ q := (div_le_iff₀ hu').2 (by exact_mod_cast hsize)
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) / u) hdiv
  rw [Real.log_pow] at hlog
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hq : Real.log ((n : ℝ) / u) ≤ q := hlog.trans (by
    simpa using mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) q))
  let B : ℝ := 2 ^ 30 * (t + 1 : ℝ) ^ (4 : ℕ)
  have hB : (r : ℝ) + 1 ≤ B := by
    refine (show (r : ℝ) + 1 ≤ 128 * (q : ℝ) + 1 by linarith).trans ?_
    dsimp [q, B]
    push_cast
    ring_nf
    nlinarith [Nat.cast_nonneg (α := ℝ) t, sq_nonneg (t : ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 3, pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 4]
  have hlogr : Real.log ((r : ℝ) + 1) ≤ 30 + 4 * t := by
    have h := Real.log_le_log (by positivity) hB
    dsimp [B] at h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (t : ℝ) + 1)
    push_cast at h
    linarith
  have hK : 1 + Real.log (8 * (↑(16 * 2 ^ t * (r + 1) : ℕ) : ℝ)) ≤
      256 * ((t : ℝ) + 1) := by
    push_cast
    rw [show 8 * (16 * (2 : ℝ)^t * (↑r+1)) = 128 * 2^t * (↑r+1) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) t)
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 128), Nat.cast_nonneg (α := ℝ) t]
  exact ⟨hB, by linarith only [hK]⟩

/-- The rank and reciprocal radius of the witnesses of `cyclicBohrStatement`. -/
theorem cyclic_separate (N : ℕ) [Fact N.Prime] (A : Finset (ZMod N)) (t : ℕ)
    (hA : A.Nonempty) (ht : N ≤ 2 ^ t * A.card) :
    ∃ (F : Finset (AddChar (ZMod N) ℂ)) (K : ℕ), 0 < K ∧
      (∀ x, InBohr F (1 / (K : ℝ)) x → x ∈ (A+A) - (A+A)) ∧
      (F.card : ℝ) + 1 ≤ 2 ^ 30 * ((t : ℝ) + 1) ^ (4 : ℕ) ∧
      Real.log (8 * (K : ℝ)) ≤ 256 * ((t : ℝ) + 1) := by
  classical
  have hden : Fintype.card (ZMod N) ≤ 2 ^ t * A.card := by simpa [ZMod.card] using ht
  obtain ⟨T, hT, hsize, hp⟩ := croot_sisask A hA (sumIndicator A) (sumIndicator_bounds A)
    t (t + 5) hden
  obtain ⟨F, hF, hin⟩ := bohr_in_difference A T hA hT t hden (by simpa only [Nat.cast_add,
    Nat.cast_ofNat] using hp)
  refine ⟨F, 16 * 2 ^ t * (F.card + 1), by positivity, ?_,
    separate_parameters hT.card_pos Fintype.card_pos hsize hF⟩
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hin

theorem covered_fifth : ∃ W : ℝ, 0 < W ∧ Covered 5 W := by
  refine ⟨9 + (2 : ℝ)^30 * 202^4 * (256 * 202 + 1), by positivity, ?_⟩
  intro B D hB hD hdiff
  obtain ⟨N, hN, S, f, t, hSB, hf, hA, hden, hbN, ht⟩ :=
    model_data B hB (s := 6) (by decide) (by decide) hD hdiff
  let : Fact N.Prime := ⟨hN⟩
  obtain ⟨F, K, hK, hin, hr, hq⟩ := cyclic_separate N _ t hA hden
  obtain ⟨d, L, hd, hdir, hlen⟩ := bohr_progression F hK
  obtain ⟨e, he, hmem⟩ := pullback_progression hf.invFunOn hd (fun j hj => hin _ (hdir j hj))
  obtain ⟨a₀, d', hd', hside⟩ := ACInput.exists_translate_of_homogeneous he (fun j hj =>
    sub_subset_sub (add_subset_add hSB hSB) (add_subset_add hSB hSB) (hmem j hj))
  obtain ⟨a, hcover⟩ := ACInput.exists_dense_translate hB (zero_le_one.trans hD) hdiff a₀ d' _ hside
  refine ⟨a, d', 2*L+1, hd', by omega, ?_, hcover.trans ?_⟩
  · push_cast
    exact model_log_bound hN.pos hK hB.card_pos hbN hD ht (by positivity) (by norm_num) hr hq
      (by simpa [ZMod.card] using hlen)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by decide : 5 ≤ 7)) (Nat.cast_nonneg _)

end Goldbach.SubrootQuarter
