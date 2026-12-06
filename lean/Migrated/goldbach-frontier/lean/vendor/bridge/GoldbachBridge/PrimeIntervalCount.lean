import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

namespace GoldbachBridge.RoughReflection

/-- The primes in the real half-open interval `(x, 4*x]`. -/
noncomputable def primesInQuadInterval (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊4*x⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem mem_primesInQuadInterval {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesInQuadInterval x ↔ x < (p : ℝ) ∧ (p : ℝ) ≤ 4*x ∧ Nat.Prime p := by
  simp only [primesInQuadInterval, Finset.mem_sdiff, Nat.mem_primesLE]
  have hx₄ : 0 ≤ 4*x := by positivity
  constructor
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨lt_of_not_ge (fun h => hl ⟨(Nat.le_floor_iff hx).mpr h, hp⟩),
      (Nat.le_floor_iff hx₄).mp hu, hp⟩
  · rintro ⟨hl,hu,hp⟩
    exact ⟨⟨(Nat.le_floor_iff hx₄).mpr hu, hp⟩, fun h => hl.not_ge ((Nat.le_floor_iff hx).mp h.1)⟩

/-- For all sufficiently large real `x`, the interval `(x,4*x]` contains at least
`x / log x` primes. Chebyshev's bounds give coefficients `5/2` and `3/2` at the two endpoints
when both counts are measured in units of `x / log x`. -/
theorem prime_interval_count_lower :
    ∃ L₀ : ℝ, ∀ x : ℝ, L₀ ≤ x → x / Real.log x ≤ ((primesInQuadInterval x).card : ℝ) := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1/10))
  refine ⟨max X (4^16), ?_⟩
  intro x hx
  have hlarge : (4 : ℝ)^16 ≤ x := (le_max_right _ _).trans hx
  have h8192 : (8192 : ℝ) ≤ x := (by norm_num : (8192 : ℝ) ≤ 4^16).trans hlarge
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog₄ : 0 < Real.log (4*x) := Real.log_pos (by linarith)
  have hc₁ : (11 : ℝ)/16 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc₂ : Real.log 2 ≤ (7 : ℝ)/10 := by linarith [Real.log_two_lt_d9]
  have hdouble : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hshift : Real.log (4*x) ≤ (17/16)*Real.log x := by
    have h := Real.log_le_log (by positivity) hlarge
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [Real.log_mul (by norm_num) hxpos.ne']
    linarith
  have herr : Real.log (4*x+2) + Real.log 2 ≤ x/16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (4*x+2)/128 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128)]
  have lower : (5/2)*x ≤ (Nat.primeCounting ⌊4*x⌋₊ : ℝ)*Real.log x := by
    have hπ := (div_le_iff₀ hlog₄).mp (Chebyshev.pi_ge' (by linarith : 1 < 4*x))
    nlinarith only [herr, hπ, hxpos.le,
      mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ 4*x),
      mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg (Nat.primeCounting ⌊4*x⌋₊))]
  have upper : (Nat.primeCounting ⌊x⌋₊ : ℝ)*Real.log x ≤ (3/2)*x := by
    refine ((le_div_iff₀ hlog).mp (hX x ((le_max_left _ _).trans hx))).trans ?_
    rw [hdouble]
    exact mul_le_mul_of_nonneg_right (by linarith) hxpos.le
  have hsub := Nat.primesLE_mono (Nat.floor_mono (by linarith : x ≤ 4*x))
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  have he : ((primesInQuadInterval x).card : ℝ) + Nat.primeCounting ⌊x⌋₊ =
      Nat.primeCounting ⌊4*x⌋₊ := by exact_mod_cast hcard
  rw [div_le_iff₀ hlog]
  calc x ≤ (Nat.primeCounting ⌊4*x⌋₊ : ℝ)*Real.log x -
        (Nat.primeCounting ⌊x⌋₊ : ℝ)*Real.log x := by linarith
       _ = _ := by rw [← he]; ring

end GoldbachBridge.RoughReflection
