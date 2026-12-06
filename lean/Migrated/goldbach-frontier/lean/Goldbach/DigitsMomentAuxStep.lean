import Goldbach.DigitsDefs
import Goldbach.ModelMajorAux2

/-!
# Goldbach.DigitsMomentAuxStep: the digit step of the moment recursion (module M2, part 1)

Elementary lemmas behind `dg_moment_of` (`Goldbach.DigitsMoment`):

* `sum_range_mul_eq`: `∑_{ℓ < D g} F ℓ = ∑_{c < g} ∑_{x < D} F (D c + x)` (no Mathlib lemma);
* `digitSum_add_nat`: `S_k(θ + c) = S_k(θ)` for `c : ℕ` (all frequencies are natural numbers);
* `digitSum_zero`: `S_0 = 1`;
* `digitSum_succ`: the digit step `S_{k+1}(α) = f(α) · S_k(g α)`, from `dg_split`;
* `sum_step`: with `ℓ = D c + x`, `ℓ/(D g) = (c + x/D)/g`, the full sum of `‖S_{k+1}‖^p` over `ℓ < D g`
  equals `∑_{x<D} ‖S_k(x/D)‖^p · ∑_{c<g} ‖f((c + x/D)/g)‖^p`.

Only `dg_split` is used (as a hypothesis); no real analysis.
-/

namespace Goldbach

open Finset Filter
open Goldbach.Digits
open scoped Classical

noncomputable section

namespace DigitsMoment

/-- Reindexing `range (D g)` by `ℓ = D c + x`. -/
theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (F : ℕ → M) (D g : ℕ) :
    ∑ ℓ ∈ range (D * g), F ℓ = ∑ c ∈ range g, ∑ x ∈ range D, F (D * c + x) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h : D * (g + 1) = D * g + D := by ring
    rw [h, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- One-periodicity of the digit sum (frequencies are natural numbers). -/
theorem digitSum_add_nat (g b k : ℕ) (θ : ℝ) (c : ℕ) :
    digitSum g b k (θ + c) = digitSum g b k θ := by
  unfold digitSum
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : (a : ℝ) * (θ + c) = ((a * c : ℕ) : ℝ) + (a : ℝ) * θ := by push_cast; ring
  rw [h, ModelMajor.e_natCast_add]

/-- `S_0 = 1`. -/
theorem digitSum_zero (g b : ℕ) (θ : ℝ) : digitSum g b 0 θ = 1 := by
  simp [digitSum, digitSet, e]

/-- The digit step, from `dg_split` at `j = 1`. -/
theorem digitSum_succ (hs : dg_split) (g b k : ℕ) (α : ℝ) :
    digitSum g b (k + 1) α = digitPoly g b α * digitSum g b k ((g : ℝ) * α) := by
  have h := hs g b 1 k α
  rw [Nat.add_comm k 1, h.1, h.2, pow_one]

/-- The termwise identity for `ℓ = D c + x`. -/
theorem norm_step_rpow (hs : dg_split) (g b k D c x : ℕ) (hg : 0 < g) (hD : 0 < D) (p : ℝ) :
    ‖digitSum g b (k + 1) (((D * c + x : ℕ) : ℝ) / ((D * g : ℕ) : ℝ))‖ ^ p =
      ‖digitSum g b k ((x : ℝ) / (D : ℝ))‖ ^ p *
        ‖digitPoly g b (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g)‖ ^ p := by
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hθ : ((D * c + x : ℕ) : ℝ) / ((D * g : ℕ) : ℝ) =
      ((c : ℝ) + (x : ℝ) / (D : ℝ)) / g := by
    push_cast
    field_simp
  have hgθ : (g : ℝ) * (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g) = (x : ℝ) / (D : ℝ) + c := by
    field_simp
    ring
  rw [digitSum_succ hs, hθ, hgθ, digitSum_add_nat, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]

/-- The sum of `‖S_{k+1}‖^p` over `ℓ < D g` as a double sum over `(x, c)`. -/
theorem sum_step (hs : dg_split) (g b k D : ℕ) (hg : 0 < g) (hD : 0 < D) (p : ℝ) :
    ∑ ℓ ∈ range (D * g), ‖digitSum g b (k + 1) ((ℓ : ℝ) / ((D * g : ℕ) : ℝ))‖ ^ p =
      ∑ x ∈ range D, ‖digitSum g b k ((x : ℝ) / (D : ℝ))‖ ^ p *
        ∑ c ∈ range g, ‖digitPoly g b (((c : ℝ) + (x : ℝ) / (D : ℝ)) / g)‖ ^ p := by
  refine (sum_range_mul_eq _ D g).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact norm_step_rpow hs g b k D c x hg hD p

end DigitsMoment

end
end Goldbach
