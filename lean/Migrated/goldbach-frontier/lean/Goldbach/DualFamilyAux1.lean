import Goldbach.MajorArcGRHAux

/-!
# Goldbach.DualFamilyAux1

Parseval for Dirichlet characters on the reduced residues `(ZMod N)ˣ`, in the form used for the
dual-family exceptional set (`Goldbach.DualFamily`).

Everything here is unconditional and Mathlib-only.  The finite Fourier tools `gcoef`,
`sum_norm_sq_gcoef` come from `Goldbach.MajorArcGRHAux`.

* `corr F`: the autocorrelation `c ↦ ∑_y F(y) F(c y)` of a real function on the reduced residues;
* `gcoef_corr`: the character coefficients of `corr F` are `‖gcoef F χ‖²`;
* `abstract_bound`: the real-number algebra (variance identity from Parseval);
* `card_mul_sq_le`: if `corr F` vanishes on a set `B` of units and `‖gcoef F χ‖² ≤ A` for every
  `χ ≠ 1`, then `|B| · (S²/φ)² ≤ A · ∑ F²` with `S = ∑_y F(y)`.
-/

namespace Goldbach.DualFamily

open Finset

section Parseval

variable {N : ℕ} [NeZero N]

/-- The autocorrelation of a real function `F` on the reduced residues: `∑_y F(y) F(c y)`. -/
noncomputable def corr (F : ZMod N → ℝ) (c : ZMod N) : ℝ :=
  ∑ y : (ZMod N)ˣ, F (y : ZMod N) * F (c * (y : ZMod N))

lemma gcoef_one (F : ZMod N → ℂ) :
    gcoef F (1 : DirichletCharacter ℂ N) = ∑ y : (ZMod N)ˣ, F (y : ZMod N) := by
  unfold gcoef
  exact Finset.sum_congr rfl fun y _ => by rw [MulChar.one_apply_coe, one_mul]

lemma conj_gcoef_real (F : ZMod N → ℝ) (χ : DirichletCharacter ℂ N) :
    (starRingEnd ℂ) (gcoef (fun a => (F a : ℂ)) χ) =
      ∑ z : (ZMod N)ˣ, χ (z : ZMod N) * (F (z : ZMod N) : ℂ) := by
  rw [conj_gcoef]
  exact Finset.sum_congr rfl fun z _ => by rw [Complex.conj_ofReal]

lemma gcoef_shift (F : ZMod N → ℝ) (χ : DirichletCharacter ℂ N) (y : (ZMod N)ˣ) :
    ∑ c : (ZMod N)ˣ, χ ((c⁻¹ : (ZMod N)ˣ) : ZMod N) * (F ((c : ZMod N) * (y : ZMod N)) : ℂ) =
      χ (y : ZMod N) * gcoef (fun a => (F a : ℂ)) χ := by
  unfold gcoef
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun c => ?_)
  have hc : χ (y : ZMod N) * χ (((c * y)⁻¹ : (ZMod N)ˣ) : ZMod N) =
      χ ((c⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [← map_mul, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, Units.val_mul]
  rw [← mul_assoc, hc]

/-- The character coefficients of the autocorrelation are the squared moduli of those of `F`. -/
theorem gcoef_corr (F : ZMod N → ℝ) (χ : DirichletCharacter ℂ N) :
    gcoef (fun c => ((corr F c : ℝ) : ℂ)) χ =
      ((‖gcoef (fun a => (F a : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : gcoef (fun c => ((corr F c : ℝ) : ℂ)) χ =
      (∑ y : (ZMod N)ˣ, χ (y : ZMod N) * (F (y : ZMod N) : ℂ)) *
        gcoef (fun a => (F a : ℂ)) χ := by
    calc gcoef (fun c => ((corr F c : ℝ) : ℂ)) χ
        = ∑ c : (ZMod N)ˣ, ∑ y : (ZMod N)ˣ,
            (F (y : ZMod N) : ℂ) *
              (χ ((c⁻¹ : (ZMod N)ˣ) : ZMod N) * (F ((c : ZMod N) * (y : ZMod N)) : ℂ)) := by
          unfold gcoef
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold corr
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y : (ZMod N)ˣ, ∑ c : (ZMod N)ˣ,
            (F (y : ZMod N) : ℂ) *
              (χ ((c⁻¹ : (ZMod N)ˣ) : ZMod N) * (F ((c : ZMod N) * (y : ZMod N)) : ℂ)) :=
          Finset.sum_comm
      _ = ∑ y : (ZMod N)ˣ, (F (y : ZMod N) : ℂ) *
            (χ (y : ZMod N) * gcoef (fun a => (F a : ℂ)) χ) :=
          Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, gcoef_shift]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2, ← conj_gcoef_real F χ, Complex.conj_mul']
  norm_cast

/-- Variance identity from Parseval, in abstract real form.  `W` is a function on a finite set
`ι` of cardinality `φ`, `a` a nonnegative function on a finite set `κ` with a distinguished point
`k₀`, `∑_k a_k² = φ ∑ W²` (Plancherel) and `∑ W = a_{k₀}` (the mean).  If `a_k ≤ A` away from `k₀`
and `W` vanishes on `B`, then `|B| m² φ ≤ A ∑_k a_k` with `m = a_{k₀}/φ`. -/
lemma abstract_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : ℝ) (hφ : 0 < φ) (hcard : (Fintype.card ι : ℝ) = φ)
    (W : ι → ℝ) (a : κ → ℝ) (k₀ : κ) (A : ℝ)
    (ha0 : ∀ k, 0 ≤ a k) (hA0 : 0 ≤ A) (hA : ∀ k, k ≠ k₀ → a k ≤ A)
    (P2 : ∑ k, a k ^ 2 = φ * ∑ c, W c ^ 2) (hT : ∑ c, W c = a k₀)
    (B : Finset ι) (hB : ∀ c ∈ B, W c = 0) :
    φ * ((B.card : ℝ) * (a k₀ / φ) ^ 2) ≤ A * ∑ k, a k := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = a k₀ / φ := ⟨_, rfl⟩
  rw [← hm]
  have hmφ : m * φ = a k₀ := by rw [hm]; exact div_mul_cancel₀ _ hφ.ne'
  have hexp : ∑ c, (W c - m) ^ 2 = ∑ c, W c ^ 2 - 2 * m * ∑ c, W c + φ * m ^ 2 := by
    have h : ∀ c, (W c - m) ^ 2 = W c ^ 2 - 2 * m * W c + m ^ 2 := fun c => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h1 : a k₀ ^ 2 + ∑ k ∈ Finset.univ.erase k₀, a k ^ 2 = ∑ k, a k ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun k => a k ^ 2) (Finset.mem_univ k₀)
  have hvar : φ * ∑ c, (W c - m) ^ 2 = ∑ k ∈ Finset.univ.erase k₀, a k ^ 2 := by
    have h2 : ∑ k ∈ Finset.univ.erase k₀, a k ^ 2 = ∑ k, a k ^ 2 - a k₀ ^ 2 := by
      linarith
    rw [hexp, hT, h2, P2, ← hmφ]
    ring
  have hsub : ∑ k ∈ Finset.univ.erase k₀, a k ^ 2 ≤ A * ∑ k, a k := by
    calc ∑ k ∈ Finset.univ.erase k₀, a k ^ 2
        ≤ ∑ k ∈ Finset.univ.erase k₀, A * a k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h3 := hA k (Finset.ne_of_mem_erase hk)
          have h4 := ha0 k
          nlinarith
      _ = A * ∑ k ∈ Finset.univ.erase k₀, a k := (Finset.mul_sum _ _ _).symm
      _ ≤ A * ∑ k, a k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun k _ _ => ha0 k)) hA0
  have hB1 : ∑ c ∈ B, (W c - m) ^ 2 = (B.card : ℝ) * m ^ 2 := by
    have h : ∀ c ∈ B, (W c - m) ^ 2 = m ^ 2 := fun c hc => by rw [hB c hc, zero_sub, neg_sq]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hB2 : ∑ c ∈ B, (W c - m) ^ 2 ≤ ∑ c, (W c - m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => sq_nonneg _)
  calc φ * ((B.card : ℝ) * m ^ 2) = φ * ∑ c ∈ B, (W c - m) ^ 2 := by rw [hB1]
    _ ≤ φ * ∑ c, (W c - m) ^ 2 := mul_le_mul_of_nonneg_left hB2 hφ.le
    _ = ∑ k ∈ Finset.univ.erase k₀, a k ^ 2 := hvar
    _ ≤ A * ∑ k, a k := hsub

/-- **Parseval counting bound.**  Let `F` be a real function on `ZMod N`, `S = ∑_{y ∈ (ZMod N)ˣ} F(y)`
and `m = S²/φ(N)`.  If `‖gcoef F χ‖² ≤ A` for every character `χ ≠ 1` and the autocorrelation
`∑_y F(y) F(c y)` vanishes for every `c` in a set `B` of units, then `|B| m² ≤ A ∑_y F(y)²`. -/
theorem card_mul_sq_le (F : ZMod N → ℝ) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → ‖gcoef (fun a => (F a : ℂ)) χ‖ ^ 2 ≤ A)
    (B : Finset (ZMod N)ˣ) (hB : ∀ c ∈ B, corr F (c : ZMod N) = 0) :
    (B.card : ℝ) * ((∑ y : (ZMod N)ˣ, F (y : ZMod N)) ^ 2 / (N.totient : ℝ)) ^ 2 ≤
      A * ∑ y : (ZMod N)ˣ, F (y : ZMod N) ^ 2 := by
  classical
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcard : (Fintype.card (ZMod N)ˣ : ℝ) = (N.totient : ℝ) := by
    rw [ZMod.card_units_eq_totient]
  -- Plancherel for `F`
  have P1 : ∑ χ : DirichletCharacter ℂ N, ‖gcoef (fun a => (F a : ℂ)) χ‖ ^ 2 =
      (N.totient : ℝ) * ∑ y : (ZMod N)ˣ, F (y : ZMod N) ^ 2 := by
    have h := sum_norm_sq_gcoef (q := N) (fun a => (F a : ℂ))
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  -- Plancherel for the autocorrelation
  have P2 : ∑ χ : DirichletCharacter ℂ N, (‖gcoef (fun a => (F a : ℂ)) χ‖ ^ 2) ^ 2 =
      (N.totient : ℝ) * ∑ c : (ZMod N)ˣ, corr F (c : ZMod N) ^ 2 := by
    have h := sum_norm_sq_gcoef (q := N) (fun c => ((corr F c : ℝ) : ℂ))
    simpa only [gcoef_corr, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  -- the mean
  have hS : ∑ c : (ZMod N)ˣ, corr F (c : ZMod N) =
      ‖gcoef (fun a => (F a : ℂ)) (1 : DirichletCharacter ℂ N)‖ ^ 2 := by
    have h := gcoef_corr F (1 : DirichletCharacter ℂ N)
    rw [gcoef_one (fun c => ((corr F c : ℝ) : ℂ))] at h
    exact_mod_cast h
  have hS2 : ‖gcoef (fun a => (F a : ℂ)) (1 : DirichletCharacter ℂ N)‖ ^ 2 =
      (∑ y : (ZMod N)ˣ, F (y : ZMod N)) ^ 2 := by
    have h : gcoef (fun a => (F a : ℂ)) (1 : DirichletCharacter ℂ N) =
        ((∑ y : (ZMod N)ˣ, F (y : ZMod N) : ℝ) : ℂ) := by
      simp [gcoef_one]
    rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have key : (N.totient : ℝ) * ((B.card : ℝ) * ((∑ y : (ZMod N)ˣ, F (y : ZMod N)) ^ 2 /
      (N.totient : ℝ)) ^ 2) ≤ A * ((N.totient : ℝ) * ∑ y : (ZMod N)ˣ, F (y : ZMod N) ^ 2) := by
    have h := abstract_bound (ι := (ZMod N)ˣ) (κ := DirichletCharacter ℂ N)
      (N.totient : ℝ) hφ hcard (fun c => corr F (c : ZMod N))
      (fun χ => ‖gcoef (fun a => (F a : ℂ)) χ‖ ^ 2) 1 A (fun χ => sq_nonneg _) hA0
      (fun χ hχ => hA χ hχ) P2 hS B hB
    simpa only [hS2, P1] using h
  have : (N.totient : ℝ) * ((B.card : ℝ) * ((∑ y : (ZMod N)ˣ, F (y : ZMod N)) ^ 2 /
      (N.totient : ℝ)) ^ 2) ≤ (N.totient : ℝ) * (A * ∑ y : (ZMod N)ˣ, F (y : ZMod N) ^ 2) := by
    calc _ ≤ _ := key
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hφ

end Parseval

end Goldbach.DualFamily
