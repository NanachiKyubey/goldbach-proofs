import Goldbach.Defs

/-!
# Goldbach.ModelMajorAux3: sums over the residues `d a mod q`

Mathlib-only.  For `gcd(a, q) = 1` the residues `d a mod q` over a block of `q` consecutive
`d` are a permutation of `0, …, q - 1`.  With `resBound q r = q/r + q/(q - r)` this gives
`∑_{d ≤ Q0} resBound q (d a mod q) ≤ (⌊Q0/q⌋ + 1) · 2q(1 + log q)`.
-/

namespace Goldbach

namespace ModelMajor

open Finset

/-- `q/r + q/(q - r)` (real division; equal to `1` at `r = 0`). -/
noncomputable def resBound (q r : ℕ) : ℝ :=
  (q : ℝ) / (r : ℝ) + (q : ℝ) / ((q : ℝ) - (r : ℝ))

theorem resBound_nonneg (q r : ℕ) (hr : r ≤ q) : 0 ≤ resBound q r := by
  unfold resBound
  have h : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr
  have h1 : 0 ≤ (q : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg r)
  have h2 : 0 ≤ (q : ℝ) / ((q : ℝ) - (r : ℝ)) :=
    div_nonneg (Nat.cast_nonneg q) (by linarith)
  linarith

/-- Multiplication by `a` coprime to `q` permutes the residues modulo `q`. -/
theorem sum_range_mul_mod {M : Type*} [AddCommMonoid M] (q a : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime a q) (g : ℕ → M) :
    ∑ d ∈ range q, g (d * a % q) = ∑ r ∈ range q, g r := by
  have hinj : Set.InjOn (fun d => d * a % q) (range q : Set ℕ) := by
    intro d1 h1 d2 h2 h
    have h1' : d1 < q := mem_range.mp (mem_coe.mp h1)
    have h2' : d2 < q := mem_range.mp (mem_coe.mp h2)
    have hmod : Nat.ModEq q (d1 * a) (d2 * a) := h
    have h3 : Nat.ModEq q d1 d2 :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) hmod
    have h4 : d1 % q = d2 % q := h3
    rwa [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h4
  have himg : (range q).image (fun d => d * a % q) = range q := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨d, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · exact (card_image_of_injOn hinj).ge
  calc ∑ d ∈ range q, g (d * a % q)
      = ∑ r ∈ (range q).image (fun d => d * a % q), g r := (sum_image hinj).symm
    _ = ∑ r ∈ range q, g r := by rw [himg]

/-- `M` full periods. -/
theorem sum_range_mul_mod_periods (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q)
    (g : ℕ → ℝ) (M : ℕ) :
    ∑ d ∈ range (M * q), g (d * a % q) = (M : ℝ) * ∑ r ∈ range q, g r := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e1 : (M + 1) * q = M * q + q := by ring
    have h : ∑ x ∈ range q, g ((M * q + x) * a % q) = ∑ x ∈ range q, g (x * a % q) := by
      apply sum_congr rfl
      intro x _
      have e2 : (M * q + x) * a = x * a + M * a * q := by ring
      rw [e2, Nat.add_mul_mod_self_right]
    rw [e1, sum_range_add, ih, h, sum_range_mul_mod q a hq hcop g]
    push_cast
    ring

/-- `H_n ≤ 1 + log n`. -/
theorem sum_inv_succ_le (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simpa [harmonic] using h

/-- One full period: `∑_{r < q} (q/r + q/(q - r)) ≤ 2q(1 + log q)`. -/
theorem sum_resBound_le (q : ℕ) :
    ∑ r ∈ range q, resBound q r ≤ 2 * (q : ℝ) * (1 + Real.log q) := by
  have hH := sum_inv_succ_le q
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h1 : ∑ r ∈ range q, (r : ℝ)⁻¹ ≤ ∑ i ∈ range q, ((i : ℝ) + 1)⁻¹ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
      rw [sum_range_succ', sum_range_succ]
      simp only [Nat.cast_zero, inv_zero, add_zero, Nat.cast_add, Nat.cast_one]
      have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have h2 : ∑ r ∈ range q, ((q : ℝ) - (r : ℝ))⁻¹ = ∑ j ∈ range q, ((j : ℝ) + 1)⁻¹ := by
    rw [← sum_range_reflect (fun j : ℕ => ((j : ℝ) + 1)⁻¹) q]
    apply sum_congr rfl
    intro r hr
    have hr' : r < q := mem_range.mp hr
    have h3 : q - 1 - r + 1 + r = q := by omega
    have h4 : ((q - 1 - r + 1 + r : ℕ) : ℝ) = (q : ℝ) := by rw [h3]
    push_cast at h4
    have e : ((q - 1 - r : ℕ) : ℝ) + 1 = (q : ℝ) - (r : ℝ) := by linarith
    rw [e]
  have e1 : ∑ r ∈ range q, resBound q r =
      (q : ℝ) * ∑ r ∈ range q, (r : ℝ)⁻¹ +
        (q : ℝ) * ∑ r ∈ range q, ((q : ℝ) - (r : ℝ))⁻¹ := by
    unfold resBound
    rw [sum_add_distrib, mul_sum, mul_sum]
    simp only [div_eq_mul_inv]
  rw [e1, h2]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans hH) hq0
  have h6 := mul_le_mul_of_nonneg_left hH hq0
  linarith

/-- The sum over `d ≤ Q0` of the residue bound. -/
theorem sum_resBound_mod_le (Q0 q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) ≤
      ((Q0 / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log q)) := by
  have hsub : Icc 1 Q0 ⊆ range ((Q0 / q + 1) * q) := by
    intro d hd
    have hdQ := (mem_Icc.mp hd).2
    have h1 := Nat.div_add_mod Q0 q
    have h2 := Nat.mod_lt Q0 hq
    have h3 : (Q0 / q + 1) * q = q * (Q0 / q) + q := by ring
    rw [mem_range, h3]
    omega
  calc ∑ d ∈ Icc 1 Q0, resBound q (d * a % q)
      ≤ ∑ d ∈ range ((Q0 / q + 1) * q), resBound q (d * a % q) :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => resBound_nonneg q _ (Nat.mod_lt _ hq).le)
    _ = ((Q0 / q + 1 : ℕ) : ℝ) * ∑ r ∈ range q, resBound q r :=
        sum_range_mul_mod_periods q a hq hcop (resBound q) (Q0 / q + 1)
    _ ≤ ((Q0 / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_left (sum_resBound_le q) (Nat.cast_nonneg _)

end ModelMajor

end Goldbach
