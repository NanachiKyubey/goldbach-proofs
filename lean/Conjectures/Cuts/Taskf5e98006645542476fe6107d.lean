import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

/-!
# L-goldbach-cut-f5e98006645542476fe6107d

Under the GRH hypothesis of the statement, the principal character `χ₀ mod d` satisfies
`‖ψ(y, χ₀) − y‖ ≤ √y (log y)² / (8π) + ω(d) log y` for `100 ≤ y`, `3 ≤ d`, `d² < y`.

Route:
* the GRH hypothesis specialised to modulus `1` gives the zero-free half plane for `riemannZeta`
  (via `DirichletCharacter.LFunction_modOne_eq`), hence the RH form required by the accepted
  module `Conjectures.Goldbach.RhSchoenfeldPsi` (Schoenfeld's explicit bound for `ψ`);
* the imprimitive defect `ψ(y, χ₀ mod d) − ψ(y)` is bounded by `ω(d) log y`; the non-coprime
  von Mangoldt mass estimate comes from the accepted module
  `Conjectures.Goldbach.FiniteFixedNonunitMangoldt` and the per-term estimate follows the pattern
  of the accepted modules `Conjectures.Goldbach.GmPrimitiveEulerLoss` and
  `Conjectures.Goldbach.PrimitiveInducedDiscrepancy`;
* the triangle inequality finishes.
-/

namespace Conjectures.Cuts.Taskf5e98006645542476fe6107d_aux

/-- The GRH hypothesis of the statement implies the RH hypothesis used by Schoenfeld. -/
lemma rh_of_grh
    (hGRH : ∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h

/-- Non-coprime von Mangoldt mass in `Icc 1 N`, adapted from
`Conjectures.Goldbach.GmPrimitiveEulerLoss`. -/
lemma noncoprime_Icc_le (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
  have h := Conjectures.Goldbach.FiniteFixedNonunitMangoldt q N hq hN
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q) ⊆
      (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q) := by
    intro n hn
    obtain ⟨hn1, hbad⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn1; omega), hbad⟩
  calc
    _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ _ := h

/-- The imprimitive defect of the principal character mod `d`. -/
lemma defect (d : ℕ) [NeZero d] (y : ℝ) (hy : 1 ≤ y) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)‖ ≤
      (d.primeFactors.card : ℝ) * Real.log y := by
  have hq1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hN1 : 1 ≤ ⌊y⌋₊ := by
    exact_mod_cast (Nat.le_floor (by linarith : (1 : ℝ) ≤ y))
  have estimate (n : ℕ) :
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)‖ ≤
        if ¬ Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else 0 := by
    by_cases hc : Nat.Coprime n d
    · have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hc
      rw [if_neg (fun h => h hc), MulChar.one_apply hu, sub_self, mul_zero, norm_zero]
    · have hz : (1 : DirichletCharacter ℂ d) (n : ZMod d) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact hc
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      rw [if_pos hc, hz, zero_sub, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hΛ]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n * 1 := by gcongr; norm_num
        _ = _ := by ring
  have h1 : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)‖) ≤
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊y⌋₊).filter (fun n => ¬ Nat.Coprime n d),
        ArithmeticFunction.vonMangoldt n := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
          (if ¬ Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else 0) :=
        Finset.sum_le_sum (fun n _ => estimate n)
      _ = _ := (Finset.sum_filter _ _).symm
  refine (norm_sum_le _ _).trans (h1.trans ?_)
  refine (noncoprime_Icc_le d ⌊y⌋₊ hq1 hN1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith)))
    (Nat.cast_nonneg _)

end Conjectures.Cuts.Taskf5e98006645542476fe6107d_aux

theorem Conjectures.Cuts.Taskf5e98006645542476fe6107d :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3], (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 ^ (2 : ℕ) < x2 → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * (1 : DirichletCharacter ℂ x3) ↑x8 - ↑x2‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) + ↑x3.primeFactors.card * Real.log x2 := by
  intro hGRH y d _ hy hd hdy
  have hRH := Conjectures.Cuts.Taskf5e98006645542476fe6107d_aux.rh_of_grh hGRH
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH y (by linarith)
  have hdef := Conjectures.Cuts.Taskf5e98006645542476fe6107d_aux.defect d y (by linarith)
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (1 : DirichletCharacter ℂ d) (n : ZMod d)) =
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)) +
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsplit : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (1 : DirichletCharacter ℂ d) (n : ZMod d)) -
      (y : ℂ) =
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)) +
      (((∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - (y : ℂ)) := by
    rw [hsum, Complex.ofReal_sum]
    ring
  have htri : ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (1 : DirichletCharacter ℂ d) (n : ZMod d)) -
      (y : ℂ)‖ ≤
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ d) (n : ZMod d) - 1)‖ +
      ‖((∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) - (y : ℂ)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hreal : ‖((∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
      (y : ℂ)‖ = |(∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) - y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hshape : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) =
      Real.sqrt y * ((Real.log y) ^ 2 / (8 * Real.pi)) := by ring
  linarith
