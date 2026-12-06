import Goldbach.DigitsDefs
import Goldbach.DigitsMomentAuxStep
import Goldbach.DigitsMomentAuxL1

/-!
# Goldbach.DigitsMoment: Lemma 5.1 in discrete form (module M2 of Theorem D_g)

Two theorems against the frozen interfaces of `Goldbach.DigitsDefs`:

* `Goldbach.dg_moment_of (hs : dg_split) : dg_moment`.  The moment recursion: if the one-digit
  average `localAvg g b p t = (1/g) ∑_{c<g} ‖f((c+t)/g)‖^p` is `≤ M` for all `t ∈ [0,1)`, then
  `g^{-K} ∑_{ℓ<g^K} ‖S_{A_k}(ℓ/g^K)‖^p ≤ M^k` for every `k ≤ K`.  Induction on `k`, generalizing
  `K`; with `D = g^{K'}` write `ℓ = D c + x`, so `ℓ/(D g) = (c + x/D)/g` and, by 1-periodicity,
  `S_{k+1}(ℓ/(D g)) = f((c + x/D)/g) · S_k(x/D)` (`Goldbach.DigitsMomentAuxStep`).
  The only hypothesis is `dg_split` (at `j = 1`); `M ≥ 0` follows from the bound at `t = 0`.
* `Goldbach.dg_local_l1_of : dg_local_l1`.  The one-digit average at `p = 1` is `≤ 4 + log g`
  (`Goldbach.DigitsMomentAuxL1`); no hypothesis.

Natural subtraction never occurs in the statements.  In the proofs it appears only in guarded
witnesses (`K - 1` from `k + 1 ≤ K`, `g - 2` from `3 ≤ g`) and on the reflected index `n - 1 - i`
with `i < n` (`Goldbach.DigitsMomentAuxL1`).
-/

namespace Goldbach

open Finset Filter
open Goldbach.Digits
open scoped Classical

noncomputable section

/-- **M2.** Moment recursion (Lemma 5.1, discrete form): a uniform bound `M` for the one-digit
average bounds the discrete `p`-th moment of `S_{A_k}` at level `K ≥ k` by `M ^ k`. -/
theorem dg_moment_of (hs : dg_split) : dg_moment := by
  intro g b k K p M hg hp hkK hM
  have hg0 : 0 < g := by omega
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg0
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ (hM 0 le_rfl one_pos)
    unfold localAvg
    positivity
  induction k generalizing K with
  | zero =>
    have h1 : moment g b 0 K p = 1 := by
      have hpos : (0 : ℝ) < ((g ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hg0 K
      unfold moment
      simp only [DigitsMoment.digitSum_zero, norm_one, Real.one_rpow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      exact div_self hpos.ne'
    rw [h1, pow_zero]
  | succ k ih =>
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have ih' := ih K' (by omega)
    have hD : 0 < g ^ K' := pow_pos hg0 K'
    have hDR : (0 : ℝ) < ((g ^ K' : ℕ) : ℝ) := by exact_mod_cast hD
    unfold moment at ih' ⊢
    rw [pow_succ g K', DigitsMoment.sum_step hs g b k (g ^ K') hg0 hD p]
    set T : ℝ := ∑ x ∈ range (g ^ K'), ‖digitSum g b k ((x : ℝ) / ((g ^ K' : ℕ) : ℝ))‖ ^ p
      with hT
    have hnum : ∑ x ∈ range (g ^ K'), ‖digitSum g b k ((x : ℝ) / ((g ^ K' : ℕ) : ℝ))‖ ^ p *
        ∑ c ∈ range g, ‖digitPoly g b (((c : ℝ) + (x : ℝ) / ((g ^ K' : ℕ) : ℝ)) / g)‖ ^ p ≤
        T * (M * g) := by
      rw [hT, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hxD : x < g ^ K' := Finset.mem_range.mp hx
      have ht0 : (0 : ℝ) ≤ (x : ℝ) / ((g ^ K' : ℕ) : ℝ) := by positivity
      have ht1 : (x : ℝ) / ((g ^ K' : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hDR]
        exact_mod_cast hxD
      have hl := hM _ ht0 ht1
      unfold localAvg at hl
      rw [div_le_iff₀ hgR] at hl
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have hTle : T ≤ M ^ k * ((g ^ K' : ℕ) : ℝ) := by
      rwa [div_le_iff₀ hDR] at ih'
    have hden : (0 : ℝ) < ((g ^ K' * g : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hD hg0
    rw [div_le_iff₀ hden]
    calc _ ≤ T * (M * g) := hnum
      _ ≤ (M ^ k * ((g ^ K' : ℕ) : ℝ)) * (M * g) :=
          mul_le_mul_of_nonneg_right hTle (by positivity)
      _ = M ^ (k + 1) * ((g ^ K' * g : ℕ) : ℝ) := by push_cast; ring

/-- **M2.** The one-digit `L¹` average is at most `Mbound g = 4 + log g` (`g ≥ 3`). -/
theorem dg_local_l1_of : dg_local_l1 := by
  intro g b hg hb t ht0 ht1
  exact DigitsMoment.localAvg_one_le g b hg hb t ht0 ht1

/-- Plumbing of M3: `dg_moment_of` and `dg_local_l1_of` give the `L¹` moment at level `K = k + 1`
with `M = Mbound g` (given only `dg_split`). -/
example (hs : dg_split) (g b k : ℕ) (hg : 3 ≤ g) (hb : b < g) :
    moment g b k (k + 1) 1 ≤ Mbound g ^ k :=
  dg_moment_of hs g b k (k + 1) 1 (Mbound g) (by omega) one_pos (by omega)
    (fun t h0 h1 => dg_local_l1_of g b hg hb t h0 h1)

end
end Goldbach
