import Goldbach.DigitsDefs
import Goldbach.DigitsErrorAuxConv
import Goldbach.DigitsErrorAuxThreshold
import Goldbach.MajorArcSqrt
import Goldbach.ModelMajor

/-!
# Goldbach.DigitsError: the error term from `Exc.sup_bound_half` (module M3 of Theorem D_g)

Deliverables (all in namespace `Goldbach`):

* `dg_convolution_of : dg_convolution`  (proved in `Goldbach.DigitsErrorAuxConv`);
* `dg_threshold_of : dg_threshold`      (the real analysis is `Goldbach.DigitsErrorAuxThreshold`);
* `dg_error_of (hm : dg_moment) (hl : dg_local_l1) (hd : dg_digits) : dg_error`.

Proof of `dg_error_of`: under `H : DirichletLZerosOnLine`, the kernel-checked
`Exc.sup_bound_half` (the chain of `Goldbach.Main`) gives
`sup_α ‖expSum vM N α - expSum (model (Q0par N)) N α‖ ≤ C₁ tpar N ^ 9 (log N)^A` and
`tpar N ^ 9 = N^{3/4}`.  With `k = ⌊log_g N⌋`, `K = g^{k+1} > N`, `F = vM - model (Q0par N)`
and `S = dset g b N ⊆ [0, N)`, the inversion `dg_convolution` gives
`K |∑_{a ∈ S} F(N - a)| ≤ sup · ∑_{ℓ < K} ‖S_A(ℓ/K)‖ = sup · K · moment g b k (k+1) 1`, and
`dg_moment` at `p = 1` with `dg_local_l1` bounds the moment by `M(g)^k`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits

namespace DigitsError

/-- `expSum` is additive (the `sub` twin of `Fourier.expSum_add`). -/
lemma expSum_sub (f g : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum (fun m => f m - g m) N α = expSum f N α - expSum g N α := by
  unfold expSum
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  ring

/-- The convolution sum `∑_{a ∈ S} (Λ - Λ*)(N - a)` as a complex number. -/
lemma sum_F_eq (S : Finset ℕ) (Q0 N : ℕ) :
    ∑ a ∈ S, (vM (N - a) - model Q0 (N - a)) =
      (((∑ a ∈ S, ArithmeticFunction.vonMangoldt (N - a)) -
          ∑ a ∈ S, modelR Q0 (N - a) : ℝ) : ℂ) := by
  push_cast
  rw [Finset.sum_sub_distrib]
  rfl

/-- Abstract `L^∞ · L¹` bound from the inversion formula: if `‖S_F(α)‖ ≤ σ` for all `α`, `S ⊆ [0,N)`,
`N ≤ K`, and `∑_{ℓ<K} ‖S(ℓ/K)‖ ≤ K μ`, then `‖∑_{a∈S} F(N−a)‖ ≤ σ μ`. -/
lemma conv_bound (F : ℕ → ℂ) (N K : ℕ) (S : Finset ℕ) (hK : 0 < K) (hNK : N ≤ K)
    (hS : ∀ a ∈ S, a < N) (σ μ : ℝ)
    (hσ : ∀ α : ℝ, ‖expSum F N α‖ ≤ σ)
    (hμ : ∑ ℓ ∈ range K, ‖∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))‖ ≤ (K : ℝ) * μ) :
    ‖∑ a ∈ S, F (N - a)‖ ≤ σ * μ := by
  have h := dg_convolution_of F N K S hK hNK hS
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (hσ 0)
  have h1 : ‖(K : ℂ) * ∑ a ∈ S, F (N - a)‖ = (K : ℝ) * ‖∑ a ∈ S, F (N - a)‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have h2 : ‖∑ ℓ ∈ range K, expSum F N ((ℓ : ℝ) / K) *
        (∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))) * e (-((N : ℝ) * ((ℓ : ℝ) / K)))‖ ≤
      σ * ((K : ℝ) * μ) := by
    calc _ ≤ ∑ ℓ ∈ range K, ‖expSum F N ((ℓ : ℝ) / K) *
              (∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))) * e (-((N : ℝ) * ((ℓ : ℝ) / K)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ range K, σ * ‖∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))‖ := by
          refine sum_le_sum fun ℓ _ => ?_
          rw [norm_mul, norm_mul, ModelMajor.norm_e, mul_one]
          exact mul_le_mul_of_nonneg_right (hσ _) (norm_nonneg _)
      _ = σ * ∑ ℓ ∈ range K, ‖∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))‖ := by rw [← mul_sum]
      _ ≤ σ * ((K : ℝ) * μ) := mul_le_mul_of_nonneg_left hμ hσ0
  rw [h] at h1
  rw [h1] at h2
  have h3 : (K : ℝ) * ‖∑ a ∈ S, F (N - a)‖ ≤ (K : ℝ) * (σ * μ) := by
    calc (K : ℝ) * ‖∑ a ∈ S, F (N - a)‖ ≤ σ * ((K : ℝ) * μ) := h2
      _ = (K : ℝ) * (σ * μ) := by ring
  exact le_of_mul_le_mul_left h3 hKpos

end DigitsError

/-- **`dg_threshold`** (module M3): the numerical facts behind `g ≥ 10^5`. -/
theorem dg_threshold_of : dg_threshold := by
  intro g hg
  have h5 : (100000 : ℕ) ≤ g := by simpa using hg
  have hx' : (100000 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h5
  exact DigitsError.threshold_real hx'

/-- **`dg_error`** (module M3): the error term `|∑_{a∈A}(Λ - Λ*)(N - a)| ≤ C N^{3/4} (log N)^B M(g)^k`
under GRH, from `Exc.sup_bound_half`, the inversion `dg_convolution` and the discrete `L¹` moment. -/
theorem dg_error_of (hm : dg_moment) (hl : dg_local_l1) (hd : dg_digits) : dg_error := by
  intro H
  obtain ⟨C₁, A, hC₁, hsup⟩ := Exc.sup_bound_half (majorArcSqrtBound H)
    modelMajorArcBoundSharp modelWeightBound totientLowerBound
  refine ⟨C₁, A, hC₁, ?_⟩
  intro g b N hg hb hN hgN
  have hg1 : 1 < g := by omega
  have hg2 : 2 ≤ g := by omega
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hgk : g ^ kdig g N ≤ N := Nat.pow_log_le_self g hN0.ne'
  have hNk : N < g ^ (kdig g N + 1) := Nat.lt_pow_succ_log_self hg1 N
  have hlt : ∀ a ∈ dset g b N, a < N := by
    intro a ha
    have h1 := (hd g b (kdig g N) hg2 hb).2.1 ha
    exact lt_of_lt_of_le (Finset.mem_range.1 h1) hgk
  have hKpos : 0 < g ^ (kdig g N + 1) := pow_pos (by omega) _
  have hKposR : (0 : ℝ) < ((g ^ (kdig g N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hKpos
  -- the discrete L¹ moment of `S_A`
  have hmom : moment g b (kdig g N) (kdig g N + 1) 1 ≤ Mbound g ^ kdig g N :=
    hm g b (kdig g N) (kdig g N + 1) 1 (Mbound g) hg2 one_pos (by omega)
      (fun t h0 h1 => hl g b hg hb t h0 h1)
  have hμ : ∑ ℓ ∈ range (g ^ (kdig g N + 1)),
      ‖∑ a ∈ dset g b N, e ((a : ℝ) * ((ℓ : ℝ) / ((g ^ (kdig g N + 1) : ℕ) : ℝ)))‖ ≤
        ((g ^ (kdig g N + 1) : ℕ) : ℝ) * Mbound g ^ kdig g N := by
    unfold moment at hmom
    rw [div_le_iff₀ hKposR] at hmom
    simp only [Real.rpow_one] at hmom
    calc _ ≤ _ := hmom
      _ = _ := mul_comm _ _
  -- the sup bound
  have hσ : ∀ α : ℝ, ‖expSum (fun m => vM m - model (Exc.Q0par N) m) N α‖ ≤
      C₁ * Exc.tpar N ^ 9 * Real.log N ^ A := by
    intro α
    rw [DigitsError.expSum_sub]
    exact hsup N hN α
  have hbound := DigitsError.conv_bound (fun m => vM m - model (Exc.Q0par N) m) N
    (g ^ (kdig g N + 1)) (dset g b N) hKpos hNk.le hlt _ _ hσ hμ
  have hF := DigitsError.sum_F_eq (dset g b N) (Exc.Q0par N) N
  rw [hF, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hbound' : |digitLam g b N - digitModel g b N| ≤
      C₁ * Exc.tpar N ^ 9 * Real.log N ^ A * Mbound g ^ kdig g N := hbound
  rw [Exc.tpar_pow9] at hbound'
  exact hbound'

end Goldbach
