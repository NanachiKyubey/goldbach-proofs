import Goldbach.Linnik4Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Module 4P · the parity-split pair identities

`ℓ² · sameEnergy = Σ_{ν, μ ≤ ℓ, ν ≡ μ (2)} Re R(|2^ν - 2^μ|)` and
`ℓ² · mixEnergy = Σ_{ν, μ ≤ ℓ, ν ≢ μ (2)} Re R(|2^ν - 2^μ|)`, `R(h) = subCount f_W f_W N h`
(circle orthogonality, as `lk_pair_identity_of`, for an arbitrary sequence).
-/

namespace Goldbach

open Filter Finset Linnik Linnik4 MeasureTheory
open scoped Classical

noncomputable section

namespace Linnik4Pairs

local notation "conjC" => starRingEnd ℂ

@[fun_prop]
lemma continuous_e' : Continuous e := by
  unfold e
  fun_prop

@[fun_prop]
lemma continuous_expSum' (a : ℕ → ℂ) (N : ℕ) : Continuous (expSum a N) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

lemma integrable_haar' {u : ℝ → ℂ} (hu : Continuous u) : Integrable u haar :=
  hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma integral_double_sum' {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℝ → ℂ) (hu : ∀ i j, Continuous (u i j)) :
    (∫ α, ∑ i ∈ s, ∑ j ∈ t, u i j α ∂haar) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ α, u i j α ∂haar := by
  rw [integral_finsetSum s (fun i _ =>
    integrable_haar' (continuous_finsetSum t fun j _ => hu i j))]
  exact sum_congr rfl fun i _ => integral_finsetSum t fun j _ => integrable_haar' (hu i j)

lemma integral_integer_phase' (k : ℤ) :
    (∫ α, e ((k : ℝ)*α) ∂haar) = if k = 0 then 1 else 0 := by
  rw [haar, circle, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · simp [hk, e]
  have hcast : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp : ∀ α : ℝ, e ((k : ℝ)*α) = Complex.exp (((k : ℂ)*(2*Real.pi*Complex.I))*α) := by
    intro α
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [hp]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_mul_complex
    (mul_ne_zero hcast (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero))]
  simp [hk, Complex.exp_int_mul_two_pi_mul_I]

lemma integral_subCount' (a : ℕ → ℂ) (N h : ℕ) :
    (∫ α, expSum a N α * conjC (expSum a N α) * e ((h : ℝ)*α) ∂haar) =
      subCount a a N h := by
  let S := Icc 1 N
  have hS : S.filter (fun i => i + h ≤ N) = Icc 1 (N - h) := by
    ext i
    simp only [S, mem_filter, mem_Icc]
    omega
  calc
    _ = ∫ α, ∑ i ∈ S, ∑ j ∈ S, (a i * conjC (a j)) *
        e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) ∂haar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        simp only [S, expSum, map_sum, map_mul]
        rw [sum_mul]
        simp only [sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have he : e ((i : ℝ)*α) * e (-((j : ℝ)*α)) * e ((h : ℝ)*α) =
            e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) := by
          rw [← Fourier.e_add, ← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [Fourier.conj_e, ← he]
        ring
    _ = ∑ i ∈ S, ∑ j ∈ S,
        if (i : ℤ) - j + h = 0 then a i * conjC (a j) else 0 := by
      rw [integral_double_sum' _ _ _ (fun _ _ => by fun_prop)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_integer_phase']
      split_ifs <;> simp
    _ = ∑ i ∈ S, if i + h ≤ N then a i * conjC (a (i+h)) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      by_cases hih : i + h ≤ N
      · rw [if_pos hih, sum_eq_single (i+h)]
        · rw [if_pos (by omega)]
        · intro j _ hj
          rw [if_neg (by omega)]
        · intro hn
          exact (hn (mem_Icc.mpr ⟨by omega, hih⟩)).elim
      · rw [if_neg hih]
        refine sum_eq_zero fun j hj => if_neg ?_
        have hj' := mem_Icc.mp hj
        omega
    _ = _ := by rw [← sum_filter, hS, subCount]

lemma integral_correlation' (a : ℕ → ℂ) (N b c : ℕ) :
    (∫ α, expSum a N α * conjC (expSum a N α) * e (((b : ℝ) - c)*α) ∂haar).re =
      (subCount a a N (Nat.dist b c)).re := by
  rcases le_total c b with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.cast_sub h, integral_subCount']
  · have heq (α : ℝ) :
        expSum a N α * conjC (expSum a N α) * e (((b : ℝ) - c)*α) =
          conjC (expSum a N α * conjC (expSum a N α) * e (((c : ℝ) - b)*α)) := by
      rw [map_mul, map_mul, Complex.conj_conj, Fourier.conj_e]
      rw [show -(((c : ℝ) - b)*α) = ((b : ℝ) - c)*α by ring]
      ring
    simp_rw [heq]
    rw [integral_conj, Complex.conj_re, Nat.dist_eq_sub_of_le h, ← Nat.cast_sub h,
      integral_subCount']

/-- `Σ_{ν ∈ Icc, P ν} e(2^ν α)`. -/
def Gp (l : ℕ) (P : ℕ → Prop) [DecidablePred P] (α : ℝ) : ℂ :=
  ∑ ν ∈ Icc 1 l, if P ν then e ((2 : ℝ)^ν * α) else 0

lemma Ge_eq (l : ℕ) (α : ℝ) : Ge l α = Gp l (fun ν => Even ν) α := by
  unfold Ge Gp evens; rw [sum_filter]

lemma Go_eq (l : ℕ) (α : ℝ) : Go l α = Gp l (fun ν => Odd ν) α := by
  unfold Go Gp odds; rw [sum_filter]

lemma Gp_mul_conj (l : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (α : ℝ) :
    Gp l P α * conjC (Gp l Q α) = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if P ν ∧ Q μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0 := by
  unfold Gp
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => ?_
  by_cases hP : P ν <;> by_cases hQ : Q μ <;> simp only [hP, hQ, if_true, if_false,
    and_true, and_false, true_and, false_and, map_zero, mul_zero, zero_mul]
  rw [Fourier.conj_e, ← Fourier.e_add]
  congr 1
  push_cast
  ring

/-- The general identity: `∫ |F|² Σ c_{νμ} e((2^ν - 2^μ) α)` against a `{0,1}` mask. -/
lemma integral_mask (a : ℕ → ℂ) (N l : ℕ) (P : ℕ → ℕ → Prop) [∀ ν μ, Decidable (P ν μ)] :
    (∫ α, expSum a N α * conjC (expSum a N α) * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      (if P ν μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) ∂haar).re =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        if P ν μ then (subCount a a N (Nat.dist (2^ν) (2^μ))).re else 0 := by
  have h1 : ∀ α, expSum a N α * conjC (expSum a N α) * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      (if P ν μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, (if P ν μ then expSum a N α * conjC (expSum a N α) *
        e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    rw [mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [integral_double_sum' _ _ _ (fun ν μ => by
    split_ifs <;> fun_prop)]
  rw [Complex.re_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun μ _ => ?_
  split_ifs
  · exact integral_correlation' a N _ _
  · simp

theorem same_identity (κ : ℝ) (X : ℕ) :
    let l := ell (Y X)
    (l : ℝ)^2 * sameEnergy κ X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 = μ % 2 then (subCount (fW κ X) (fW κ X) (Y X) (Nat.dist (2^ν) (2^μ))).re
      else 0 := by
  intro l
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  let A : ℝ → ℂ := fun α => FW κ X α * conjC (FW κ X α)
  have hpar : ∀ ν μ : ℕ, ((Even ν ∧ Even μ) ∨ (Odd ν ∧ Odd μ)) ↔ ν % 2 = μ % 2 := by
    intro ν μ
    rw [Nat.even_iff, Nat.even_iff, Nat.odd_iff, Nat.odd_iff]
    omega
  have key : ∀ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
      (‖(uv l α).1‖^2 + ‖(uv l α).2‖^2)) : ℝ)) : ℂ) =
      A α * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 = μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    have hs : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 = μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0)) =
        Gp l (fun ν => Even ν) α * conjC (Gp l (fun ν => Even ν) α) +
          Gp l (fun ν => Odd ν) α * conjC (Gp l (fun ν => Odd ν) α) := by
      rw [Gp_mul_conj, Gp_mul_conj, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun μ _ => ?_
      by_cases h1 : Even ν ∧ Even μ
      · have h2 : ¬ (Odd ν ∧ Odd μ) := fun h => (Nat.not_odd_iff_even.mpr h1.1) h.1
        rw [if_pos ((hpar ν μ).mp (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : Odd ν ∧ Odd μ
        · rw [if_pos ((hpar ν μ).mp (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (fun h => ((hpar ν μ).mpr h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
    rw [hs, ← Ge_eq, ← Go_eq]
    simp only [A, uv, Complex.mul_conj', norm_div, Complex.norm_natCast]
    push_cast
    field_simp
    try ring
  have hint : (l : ℝ)^2 * sameEnergy κ X =
      (∫ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
        (‖(uv l α).1‖^2 + ‖(uv l α).2‖^2)) : ℝ)) : ℂ) ∂haar).re := by
    rw [integral_complex_ofReal, Complex.ofReal_re, sameEnergy, integral_const_mul]
  rw [hint, integral_congr_ae (Eventually.of_forall key)]
  exact integral_mask (fW κ X) (Y X) l (fun ν μ => ν % 2 = μ % 2)

theorem mix_identity (κ : ℝ) (X : ℕ) :
    let l := ell (Y X)
    (l : ℝ)^2 * mixEnergy κ X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 then (subCount (fW κ X) (fW κ X) (Y X) (Nat.dist (2^ν) (2^μ))).re
      else 0 := by
  intro l
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  let A : ℝ → ℂ := fun α => FW κ X α * conjC (FW κ X α)
  have hpar : ∀ ν μ : ℕ, ((Even ν ∧ Odd μ) ∨ (Odd ν ∧ Even μ)) ↔ ν % 2 ≠ μ % 2 := by
    intro ν μ
    rw [Nat.even_iff, Nat.even_iff, Nat.odd_iff, Nat.odd_iff]
    omega
  have key : ∀ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
      (2 * ((uv l α).1 * conjC (uv l α).2).re)) : ℝ)) : ℂ) =
      A α * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    have hs : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0)) =
        Gp l (fun ν => Even ν) α * conjC (Gp l (fun ν => Odd ν) α) +
          Gp l (fun ν => Odd ν) α * conjC (Gp l (fun ν => Even ν) α) := by
      rw [Gp_mul_conj, Gp_mul_conj, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun μ _ => ?_
      by_cases h1 : Even ν ∧ Odd μ
      · have h2 : ¬ (Odd ν ∧ Even μ) := fun h => (Nat.not_odd_iff_even.mpr h1.1) h.1
        rw [if_pos ((hpar ν μ).mp (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : Odd ν ∧ Even μ
        · rw [if_pos ((hpar ν μ).mp (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (fun h => ((hpar ν μ).mpr h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
    rw [hs, ← Ge_eq, ← Go_eq]
    have hre : ((2 * ((uv l α).1 * conjC (uv l α).2).re : ℝ) : ℂ) =
        (Ge l α * conjC (Go l α) + Go l α * conjC (Ge l α)) / ((l : ℂ)^2) := by
      have : ((2 * ((uv l α).1 * conjC (uv l α).2).re : ℝ) : ℂ) =
          (uv l α).1 * conjC (uv l α).2 + conjC ((uv l α).1 * conjC (uv l α).2) := by
        rw [Complex.add_conj]; try (push_cast; ring)
      rw [this]
      simp only [uv, map_div₀, map_mul, Complex.conj_conj, map_natCast]
      field_simp
      try ring
    have hF : ((‖FW κ X α‖^2 : ℝ) : ℂ) = A α := by
      simp only [A, Complex.mul_conj']; push_cast; ring
    push_cast [hre] at hF ⊢
    rw [← hF]
    field_simp
    try ring
  have hint : (l : ℝ)^2 * mixEnergy κ X =
      (∫ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
        (2 * ((uv l α).1 * conjC (uv l α).2).re)) : ℝ)) : ℂ) ∂haar).re := by
    rw [integral_complex_ofReal, Complex.ofReal_re, mixEnergy, integral_const_mul]
  rw [hint, integral_congr_ae (Eventually.of_forall key)]
  exact integral_mask (fW κ X) (Y X) l (fun ν μ => ν % 2 ≠ μ % 2)

end Linnik4Pairs
end
end Goldbach
