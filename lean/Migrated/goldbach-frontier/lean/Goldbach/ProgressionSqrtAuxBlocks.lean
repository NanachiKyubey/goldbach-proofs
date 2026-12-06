import Goldbach.ProgressionAuxFourier

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

private def blockLength (T K j : ℕ) : ℕ :=
  if j < T / K then K else T % K

private lemma sum_range_blocks {G : Type*} [AddCommMonoid G] (f : ℕ → G) (T K : ℕ) :
    ∑ t ∈ range T, f t =
      ∑ j ∈ range (T / K + 1), ∑ t ∈ range (blockLength T K j), f (j * K + t) := by
  have hfull (J : ℕ) : ∑ t ∈ range (J * K), f t =
      ∑ j ∈ range J, ∑ t ∈ range K, f (j * K + t) := by
    induction J with
    | zero => simp
    | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  have hsplit : T / K * K + T % K = T := by
    simpa only [mul_comm (T / K) K, add_comm] using Nat.mod_add_div T K
  conv_lhs => rw [← hsplit, sum_range_add, hfull]
  rw [sum_range_succ]
  simp only [blockLength, lt_self_iff_false, if_false]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]

private lemma block_length_bounds {T K j : ℕ} (hK : 0 < K) (hj : j < T / K + 1) :
    blockLength T K j ≤ K ∧ j * K + blockLength T K j ≤ T := by
  by_cases h : j < T / K
  · rw [blockLength, if_pos h]
    exact ⟨le_rfl, (by simpa [Nat.succ_mul] using
      (Nat.mul_le_mul_right K (show j + 1 ≤ T / K by omega)).trans (Nat.div_mul_le_self T K))⟩
  · have he : j = T / K := by omega
    rw [he, blockLength, if_neg (lt_irrefl _)]
    refine ⟨(Nat.mod_lt T hK).le, ?_⟩
    simpa only [mul_comm (T / K) K, add_comm] using (Nat.mod_add_div T K).le

private lemma exists_block_length (T : ℕ) {β : ℝ} (hβ : |β| ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) * |β| ≤ 1 ∧ ((T / K : ℕ) : ℝ) ≤ 2 * T * |β| := by
  by_cases h : β = 0
  · subst β
    refine ⟨T + 1, by omega, ?_, ?_⟩ <;> simp [Nat.div_eq_of_lt (Nat.lt_succ_self T)]
  have hb : 0 < |β| := abs_pos.mpr h
  let K := ⌊1 / |β|⌋₊
  have hK : 1 ≤ K := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hb).mpr (by simpa using hβ))
  refine ⟨K, hK, (le_div_iff₀ hb).mp (Nat.floor_le (by positivity)), ?_⟩
  have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hround : (1 / |β| : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkβ : 1 ≤ (2 * (K : ℝ)) * |β| := ((div_lt_iff₀ hb).mp hround).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) hb.le)
  have hdiv : (((T / K : ℕ) : ℝ) * (K : ℝ)) ≤ (T : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self T K
  calc
    _ ≤ ((T / K : ℕ) : ℝ) * ((2 * (K : ℝ)) * |β|) := le_mul_of_one_le_right (by positivity) hkβ
    _ = (((T / K : ℕ) : ℝ) * (K : ℝ)) * (2 * |β|) := by ring
    _ ≤ (T : ℝ) * (2 * |β|) := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = _ := by ring

/-- Subdivision into intervals on which the twist varies by a bounded amount. The prefix
hypothesis is required at each translated starting index. -/
lemma abel_rows_blocks {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℂ) (T : ℕ) (β B : ℝ)
    (hβ : |β| ≤ 1) (hB : 0 ≤ B)
    (hprefix : ∀ l u : ℕ, l + u ≤ T →
      ∑ i ∈ I, ‖∑ t ∈ range u, f i (l + t)‖ ^ 2 ≤ B * u) :
    ∑ i ∈ I, ‖rowSum (f i) T β‖ ^ 2 ≤
      2 * (1 + 2 * Real.pi) ^ 2 * (1 + (T : ℝ) * |β|) * B * T := by
  obtain ⟨K, hK, hKβ, hJ⟩ := exists_block_length T hβ
  let J := T / K + 1
  let u := blockLength T K
  let W (j : ℕ) (i : ι) := e (((j * K : ℕ) : ℝ) * β) *
    rowSum (fun t => f i (j * K + t)) (u j) β
  have hsum (i : ι) : rowSum (f i) T β = ∑ j ∈ range J, W j i := by
    unfold rowSum
    rw [sum_range_blocks _ T K]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [W, rowSum, u]
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.cast_add, add_mul, Fourier.e_add]
    ring
  have hblock (j : ℕ) (hj : j ∈ range J) :
      ∑ i ∈ I, ‖W j i‖ ^ 2 ≤ (1 + 2 * Real.pi) ^ 2 * (B * u j) := by
    obtain ⟨huK, huT⟩ := block_length_bounds hK (mem_range.mp hj)
    have hp := abel_rows I (fun i t => f i (j * K + t)) (u j) β (B * u j)
      (fun v hv => (hprefix (j * K) v ((Nat.add_le_add_left hv _).trans huT)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hB))
    simp only [W, norm_mul, norm_e, one_mul]
    refine hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity))
    have huβ : (u j : ℝ) * |β| ≤ 1 := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr huK) (abs_nonneg β)).trans hKβ
    have h := mul_le_mul_of_nonneg_left huβ (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h]
  have hlength : ∑ j ∈ range J, (u j : ℝ) = (T : ℝ) := by
    simpa only [u, J, sum_const, card_range, nsmul_eq_mul, mul_one] using
      (sum_range_blocks (fun _ => (1 : ℝ)) T K).symm
  have hJ' : (J : ℝ) ≤ 2 * (1 + (T : ℝ) * |β|) := by
    dsimp [J]
    push_cast
    linarith only [hJ]
  calc
    _ ≤ ∑ i ∈ I, (J : ℝ) * ∑ j ∈ range J, ‖W j i‖ ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [hsum]
      simpa only [one_mul, mul_one, norm_one, one_pow, sum_const, card_range, nsmul_eq_mul] using
        norm_sum_mul_sq_le (range J) (fun _ => (1 : ℂ)) (fun j => W j i)
    _ = (J : ℝ) * ∑ j ∈ range J, ∑ i ∈ I, ‖W j i‖ ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ (J : ℝ) * ∑ j ∈ range J, ((1 + 2 * Real.pi) ^ 2 * B) * (u j : ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
      rw [mul_assoc]
      exact hblock j hj
    _ = (J : ℝ) * (((1 + 2 * Real.pi) ^ 2 * B) * T) := by rw [← mul_sum, hlength]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hJ' (by positivity)).trans_eq (by ring)

end Goldbach.ProgressionSqrt
