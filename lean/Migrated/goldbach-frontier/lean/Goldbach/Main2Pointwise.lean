import Goldbach.Main2

/-!
# Goldbach.Main2Pointwise: a statement about every even number

Goldbach's conjecture concerns each even `n`.  The progression bounds give, for each even `n`,
a nearby number with both representations: under GRH there are `C, B` such that for every even
`n`, every step `d ≥ 1` and every `J > C (log 2n)^B` with `4 d J ≤ n`, some `1 ≤ j ≤ J` makes
`n + 2 d j` both a sum of two primes and a difference `q − p` of two primes with `q ≤ 4n`.

For `d = 1` this says that an even number with both representations lies within
`2 C (log 2n)^B + 2` of every large even `n`.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- If `x ≤ c · x^(2/3) · m` with `x > 0`, then `x ≤ (c m)^3`. -/
private theorem le_cube_of_le_mul_rpow' {x c m : ℝ} (hx : 0 < x)
    (h : x ≤ c * x ^ (2 / 3 : ℝ) * m) : x ≤ (c * m) ^ 3 := by
  have hpow : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx.le]
    norm_num
  have h3 : x ^ 3 ≤ (c * x ^ (2 / 3 : ℝ) * m) ^ 3 := pow_le_pow_left₀ hx.le h 3
  have h4 : (c * x ^ (2 / 3 : ℝ) * m) ^ 3 = (c * m) ^ 3 * x ^ 2 := by
    rw [show c * x ^ (2 / 3 : ℝ) * m = (c * m) * x ^ (2 / 3 : ℝ) by ring, mul_pow, hpow]
  rw [h4] at h3
  have hx2 : 0 < x ^ 2 := by positivity
  have h5 : x * x ^ 2 ≤ (c * m) ^ 3 * x ^ 2 := by
    calc x * x ^ 2 = x ^ 3 := by ring
      _ ≤ (c * m) ^ 3 * x ^ 2 := h3
  exact le_of_mul_le_mul_right h5 hx2

/-- **Near every even number.**  Under GRH there are `C, B` such that for every even `n`, every
step `d ≥ 1` and every `J > C (log 2n)^B` with `4 d J ≤ n`, some `1 ≤ j ≤ J` makes `n + 2 d j` a
sum of two primes and also a difference `q − p` of two primes with `q ≤ 4n`. -/
theorem goldbach_nearby_both (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n d J : ℕ), Even n → 0 < d →
      C * (Real.log (2 * n)) ^ B < (J : ℝ) → 4 * d * J ≤ n →
      ∃ j, 1 ≤ j ∧ j ≤ J ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * d * j) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * d * j) = q) := by
  obtain ⟨C₁, B₁, hC₁, h₁⟩ := goldbach_progression_sum H
  obtain ⟨C₂, B₂, hC₂, h₂⟩ := goldbach_progression_diff H
  refine ⟨(C₁ + C₂) ^ 3, 3 * max B₁ B₂, by positivity, fun n d J hn hd hJ hsmall => ?_⟩
  -- `J ≥ 1`, hence `n ≥ 4`
  have hJpos : 0 < J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    subst hJ0
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases Nat.eq_zero_or_pos n with hz | hz
    · subst hz
      simp at hJ
      have : (0 : ℝ) ≤ (C₁ + C₂) ^ 3 * (0 : ℝ) ^ (3 * max B₁ B₂) := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hz
        linarith
      have : (0 : ℝ) ≤ (C₁ + C₂) ^ 3 * (Real.log (2 * (n : ℝ))) ^ (3 * max B₁ B₂) :=
        mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg h1) _)
      simp at hJ
      linarith
  have hn4 : 4 ≤ n := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) hJpos]
  have hX : 3 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  -- `L = log(2n) ≥ 1`
  have hL1 : (1 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    have he : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) he
  set L := Real.log (2 * (n : ℝ)) with hLdef
  have hLB₁ : L ^ B₁ ≤ L ^ max B₁ B₂ := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hLB₂ : L ^ B₂ ≤ L ^ max B₁ B₂ := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hLm : 0 ≤ L ^ max B₁ B₂ := pow_nonneg (by linarith) _
  -- the two exceptional index sets
  let S₁ := (range J).filter (fun j => (n + 2 * d) + (2 * d) * j ∈ sumFailures n)
  let S₂ := (range J).filter (fun j => (n + 2 * d) + (2 * d) * j ∈ diffFailuresAt n)
  have hd2 : 0 < 2 * d := by omega
  have b₁ : (S₁.card : ℝ) ≤ C₁ * (J : ℝ) ^ (2 / 3 : ℝ) * L ^ B₁ := h₁ n (n + 2 * d) (2 * d) J hX hd2
  have b₂ : (S₂.card : ℝ) ≤ C₂ * (J : ℝ) ^ (2 / 3 : ℝ) * L ^ B₂ := h₂ n (n + 2 * d) (2 * d) J hX hd2
  have hJr : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hJ23 : 0 ≤ (J : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hJr.le _
  have hcard : (S₁ ∪ S₂).card < J := by
    by_contra hge
    have hge' : J ≤ (S₁ ∪ S₂).card := by omega
    have hsum : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S₁ S₂
    have e₁ : (S₁.card : ℝ) ≤ C₁ * (J : ℝ) ^ (2 / 3 : ℝ) * L ^ max B₁ B₂ :=
      b₁.trans (mul_le_mul_of_nonneg_left hLB₁ (mul_nonneg hC₁.le hJ23))
    have e₂ : (S₂.card : ℝ) ≤ C₂ * (J : ℝ) ^ (2 / 3 : ℝ) * L ^ max B₁ B₂ :=
      b₂.trans (mul_le_mul_of_nonneg_left hLB₂ (mul_nonneg hC₂.le hJ23))
    have hJle : (J : ℝ) ≤ (C₁ + C₂) * (J : ℝ) ^ (2 / 3 : ℝ) * L ^ max B₁ B₂ := by
      have : (J : ℝ) ≤ ((S₁ ∪ S₂).card : ℝ) := by exact_mod_cast hge'
      nlinarith
    have hcube := le_cube_of_le_mul_rpow' hJr hJle
    have hrw : ((C₁ + C₂) * L ^ max B₁ B₂) ^ 3 = (C₁ + C₂) ^ 3 * L ^ (3 * max B₁ B₂) := by
      rw [mul_pow, ← pow_mul, mul_comm (max B₁ B₂) 3]
    rw [hrw] at hcube
    linarith
  have hlt : (S₁ ∪ S₂).card < (range J).card := by rwa [Finset.card_range]
  obtain ⟨j, hjJ, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjlt : j < J := Finset.mem_range.mp hjJ
  have hnot₁ : (n + 2 * d) + (2 * d) * j ∉ sumFailures n := fun hmem =>
    hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjJ, hmem⟩))
  have hnot₂ : (n + 2 * d) + (2 * d) * j ∉ diffFailuresAt n := fun hmem =>
    hjnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjJ, hmem⟩))
  have hm : n + 2 * d * (j + 1) = (n + 2 * d) + (2 * d) * j := by ring
  have heven : Even ((n + 2 * d) + (2 * d) * j) := by
    rw [← hm]
    exact hn.add ⟨d * (j + 1), by ring⟩
  have hlo : n ≤ (n + 2 * d) + (2 * d) * j := by omega
  have hhi : (n + 2 * d) + (2 * d) * j ≤ 2 * n := by
    have h1 : d * (j + 1) ≤ d * J := Nat.mul_le_mul_left d (by omega)
    nlinarith
  refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
  · rw [hm]
    by_contra hno
    exact hnot₁ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, heven, hno⟩)
  · rw [hm]
    by_contra hno
    exact hnot₂ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, heven, hno⟩)

end Goldbach
