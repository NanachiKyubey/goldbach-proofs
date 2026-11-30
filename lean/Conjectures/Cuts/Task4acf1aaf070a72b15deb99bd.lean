import Mathlib

/-!
# Cut `L-goldbach-cut-4acf1aaf070a72b15deb99bd`

Main-term lower bound on the dyadic shift band `I = [k/4+1, k/2]`.

For `x2 ∈ I` and `k ≥ 2` we have `x2 ≤ k/2 ≤ k - 1`, hence
`2 ^ x2 ≤ 2 ^ (k-1) = 2 ^ k / 2` (as reals), so
`2 ^ k - 2 ^ x2 ≥ 2 ^ k / 2`.  Both branches of the model weight are at least
`(2 ^ k - 2 ^ x2) / 2 ≥ 2 ^ k / 4` (the `3 ∣ ·` branch has weight `4/3 ≥ 1/2`).
Summing the pointwise bound over `I` gives `(1/4) * |I| * 2 ^ k`.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task4acf1aaf070a72b15deb99bd_aux

theorem main (x1 : ℕ) (hx : 2 ≤ x1) :
    (1 / 4 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤
      ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)),
        if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then
          (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ)
        else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ) := by
  set S := Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))
  have hpow : ∀ x2 ∈ S, (2 : ℝ) ^ x2 ≤ (2 : ℝ) ^ x1 / 2 := by
    intro x2 hx2
    have hle : x2 ≤ x1 / 2 := (Finset.mem_Icc.mp hx2).2
    have hxm : x2 ≤ x1 - 1 := by omega
    have hstep : (2 : ℝ) ^ x2 ≤ (2 : ℝ) ^ (x1 - 1) :=
      pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hxm)
    have hsplit : (2 : ℝ) ^ x1 = (2 : ℝ) ^ (x1 - 1) * 2 := by
      have h1 : x1 - 1 + 1 = x1 := by omega
      conv_lhs => rw [← h1]
      exact pow_succ (2 : ℝ) (x1 - 1)
    linarith
  have key : ∀ x2 ∈ S,
      (1 / 4 : ℝ) * (2 : ℝ) ^ x1 ≤
        if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then
          (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ)
        else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ) := by
    intro x2 hx2
    have hx2le : x2 ≤ x1 := by
      have hle : x2 ≤ x1 / 2 := (Finset.mem_Icc.mp hx2).2
      omega
    have hnat : (2 : ℕ) ^ x2 ≤ (2 : ℕ) ^ x1 := Nat.pow_le_pow_right (by norm_num) hx2le
    have hcast : ((↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) : ℝ)) = (2 : ℝ) ^ x1 - (2 : ℝ) ^ x2 := by
      rw [Nat.cast_sub hnat]
      push_cast
      ring
    rw [hcast]
    have hhalf := hpow x2 hx2
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ x1 := by positivity
    split_ifs
    · linarith
    · linarith
  calc (1 / 4 : ℝ) * ↑S.card * (2 : ℝ) ^ x1
      = ∑ _x2 ∈ S, (1 / 4 : ℝ) * (2 : ℝ) ^ x1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ x2 ∈ S,
        if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then
          (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ)
        else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ) :=
        Finset.sum_le_sum key

end Conjectures.Cuts.Task4acf1aaf070a72b15deb99bd_aux

theorem Conjectures.Cuts.Task4acf1aaf070a72b15deb99bd :
∀ᶠ (x1 : ℕ) in Filter.atTop, (1 / 4 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 2] with x1 hx
  exact Conjectures.Cuts.Task4acf1aaf070a72b15deb99bd_aux.main x1 hx
