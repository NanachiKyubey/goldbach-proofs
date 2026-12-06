import Goldbach.SubrootQuarterModel
import Goldbach.BohrCubic
import Goldbach.BohrCubicPullback

/-! Dirichlet approximation in the cubic-rank model and transfer to the integers. -/

namespace Goldbach.SubrootQuarter
open Finset Bogolyubov BohrCubic
open scoped Classical Pointwise

private theorem log_radius {r t : ℕ}
    (hr : (r : ℝ) + 1 ≤ (2 : ℝ)^40 * ((t : ℝ)+1)^ (3 : ℕ)) :
    Real.log (8 * (↑(10 * (r+1) : ℕ) : ℝ)) ≤ 128 * ((t : ℝ)+1) := by
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (t : ℝ)+1)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  push_cast at hh ⊢
  rw [show 8 * (10 * ((r : ℝ)+1)) = 80 * ((r : ℝ)+1) by ring,
    Real.log_mul (by norm_num) (by positivity)]
  linarith only [hh, hl, h2, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 80), Nat.cast_nonneg (α := ℝ) t]

/-- A homogeneous progression in `3B-3B` with a fourth-power logarithmic
bound on the size of the original integer set. -/
theorem integer_progression (B : Finset ℤ) (D : ℝ) (hB : B.Nonempty) (hD : 1 ≤ D)
    (hdiff : ((B-B).card : ℝ) ≤ D * B.card) :
    ∃ (e : ℤ) (L : ℕ), (L = 0 ∨ e ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → j*e ∈ (B+B+B)-(B+B+B)) ∧
      Real.log B.card ≤ (9 + (2 : ℝ)^40 * 202^3 * (128*202 + 1)) *
        (1 + Real.log D + Real.log (2*(L : ℝ)+1)) ^ (4 : ℕ) := by
  obtain ⟨N, hN, S, f, t, hSB, hf, hA, hden, hbN, ht⟩ :=
    model_data B hB (s := 9) (by decide) (by decide) hD hdiff
  let : Fact N.Prime := ⟨hN⟩
  obtain ⟨F, hr, hin⟩ := dense_bohr_binary (S.image f) hA t (by simpa [ZMod.card] using hden)
  let K := 10 * (F.card+1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨d, L, hd, hdir, hlen⟩ := bohr_progression F hK
  have hin' (j : ℤ) (hj : |j| ≤ (L : ℤ)) :
      j • d ∈ (S.image f + S.image f + S.image f)-(S.image f + S.image f + S.image f) := by
    have hclose : InBohr F (1 / (10 * (F.card + 1 : ℝ))) (j • d) := by
      simpa only [K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hdir j hj
    simpa only [Finset.mem_sub, Finset.mem_add] using hin _ hclose
  obtain ⟨e, he, hmem⟩ := pullback_nine hf.invFunOn hd hin'
  have hthree := add_subset_add (add_subset_add hSB hSB) hSB
  refine ⟨e, L, he, fun j hj => sub_subset_sub hthree hthree (hmem j hj), ?_⟩
  exact model_log_bound hN.pos hK hB.card_pos hbN hD ht (by positivity) (by norm_num) hr (log_radius hr)
    (by simpa [ZMod.card] using hlen)

end Goldbach.SubrootQuarter
