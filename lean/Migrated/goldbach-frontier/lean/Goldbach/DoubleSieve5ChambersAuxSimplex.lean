import Goldbach.DoubleSieve5Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Lebesgue volume and monomials on the simplex in eliminated-coordinate
measure. In particular there is no Euclidean surface-area factor. -/

namespace Goldbach.DS5Chambers

open Finset Set MeasureTheory
open scoped Classical

noncomputable section

def positiveSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ t}

def fillSimplex {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (t - ∑ i, x i) x

def simplexMonomial {n : ℕ} (p : Fin (n + 1) → ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, fillSimplex t x i ^ p i

private theorem simplexMonomial_eq {n : ℕ} (p : Fin (n + 1) → ℕ) (t : ℝ)
    (x : Fin n → ℝ) :
    simplexMonomial p t x = (∏ i : Fin n, x i ^ p i.castSucc) *
      (t - ∑ i, x i) ^ p (Fin.last n) := by
  simp [simplexMonomial, Fin.prod_univ_castSucc, fillSimplex]

private theorem continuous_monomial {n : ℕ} (p : Fin (n + 1) → ℕ) (t : ℝ) :
    Continuous (simplexMonomial p t) := by
  rw [show simplexMonomial p t = _ from funext (simplexMonomial_eq p t)]
  fun_prop

theorem isClosed_positiveSimplex (n : ℕ) (t : ℝ) : IsClosed (positiveSimplex n t) := by
  have he : positiveSimplex n t =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | (∑ i, x i) ≤ t} := by
    ext x
    simp [positiveSimplex]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem isCompact_positiveSimplex (n : ℕ) (t : ℝ) : IsCompact (positiveSimplex n t) := by
  apply (isCompact_Icc (α := Fin n → ℝ) (a := 0) (b := fun _ => t)).of_isClosed_subset
    (isClosed_positiveSimplex _ _)
  intro x hx
  exact ⟨hx.1, fun i =>
    (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2⟩

private theorem beta_nat (a b : ℕ) (t : ℝ) :
    (∫ x : ℝ in 0..t, x ^ a * (t - x) ^ b) =
      t ^ (a + b + 1) * (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_zero, zero_add]
    field_simp
  | succ b ih =>
    let u := fun x : ℝ => (t - x) ^ (b + 1)
    let v := fun x : ℝ => x ^ (a + 1) / ((a : ℝ) + 1)
    let du := fun x : ℝ => -(((b : ℝ) + 1) * (t - x) ^ b)
    have hu (x : ℝ) : HasDerivAt u (du x) x := by
      have h := (((hasDerivAt_id x).const_sub t).pow (b + 1))
      change HasDerivAt u (((b + 1 : ℕ) : ℝ) * (t - x) ^ (b + 1 - 1) * (-1)) x at h
      simpa [du, Nat.cast_add] using h
    have hv (x : ℝ) : HasDerivAt v (x ^ a) x := by
      simpa [v, id, Nat.cast_add, show (a : ℝ) + 1 ≠ 0 by positivity, mul_comm] using
        ((hasDerivAt_id x).pow (a + 1)).div_const ((a : ℝ) + 1)
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := u) (v := v) (u' := du) (v' := fun x => x ^ a) (a := 0) (b := t)
      (by unfold u; fun_prop) (by unfold v; fun_prop)
      (fun x _ => hu x) (fun x _ => hv x) ((by unfold du; fun_prop : Continuous du).intervalIntegrable ..)
      ((continuous_pow a).intervalIntegrable ..)
    have huEnd : u t * v t - u 0 * v 0 = 0 := by simp [u, v]
    rw [huEnd, zero_sub] at hh
    have hd (x : ℝ) : du x * v x =
        (-((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (t - x) ^ b) := by
      dsimp [du, v]
      ring
    simp_rw [hd, intervalIntegral.integral_const_mul, ih (a + 1)] at hh
    rw [show (fun x : ℝ => x ^ a * (t - x) ^ (b + 1)) = fun x => u x * x ^ a by
      funext x
      exact mul_comm _ _, hh]
    rw [show a + (b + 1) + 1 = a + 1 + b + 1 by omega]
    simp only [Nat.factorial_succ b, Nat.factorial_succ a, Nat.cast_mul, Nat.cast_succ]
    field_simp

private theorem mem_positiveSimplex_cons {n : ℕ} {a t : ℝ} {x : Fin n → ℝ} :
    Fin.cons a x ∈ positiveSimplex (n + 1) t ↔ a ∈ Icc 0 t ∧ x ∈ positiveSimplex n (t - a) := by
  simp only [positiveSimplex, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha, hx⟩, ht⟩
    have h : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
    exact ⟨⟨ha, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨ha, _⟩, hx, ht⟩
    exact ⟨⟨ha, hx⟩, by linarith⟩

private theorem monomial_cons {n : ℕ} (p : Fin (n + 2) → ℕ) (t a : ℝ) (x : Fin n → ℝ) :
    simplexMonomial p t (Fin.cons a x) = a ^ p 0 * simplexMonomial (p ∘ Fin.succ) (t - a) x := by
  simp only [simplexMonomial_eq, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, Function.comp_apply, mul_assoc]
  rw [sub_add_eq_sub_sub]

private theorem simplex_fubini {n : ℕ} (p : Fin (n + 2) → ℕ) (t : ℝ) :
    (∫ x in positiveSimplex (n + 1) t, simplexMonomial p t x) =
      ∫ a in Icc 0 t, a ^ p 0 *
        (∫ x in positiveSimplex n (t - a), simplexMonomial (p ∘ Fin.succ) (t - a) x) := by
  let F := (positiveSimplex (n + 1) t).indicator (simplexMonomial p t)
  have hF : Integrable F volume :=
    ((continuous_monomial p t).continuousOn.integrableOn_compact
      (isCompact_positiveSimplex _ _)).integrable_indicator (isClosed_positiveSimplex _ _).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hFub : Integrable (fun ax => F (e.symm ax)) ((volume : Measure ℝ).prod
      (volume : Measure (Fin n → ℝ))) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hF
  have hE (a : ℝ) (x : Fin n → ℝ) : e.symm (a, x) = Fin.cons a x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← integral_indicator (isClosed_positiveSimplex _ _).measurableSet]
  change (∫ x, F x) = _
  rw [← (he.symm e).integral_comp' F]
  change (∫ x, F (e.symm x) ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))) = _
  rw [integral_prod _ hFub, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ Icc (0 : ℝ) t
  · rw [indicator_of_mem ha, ← integral_const_mul, ← integral_indicator (isClosed_positiveSimplex n _).measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    rw [hE]
    by_cases hx : x ∈ positiveSimplex n (t - a)
    · rw [show F (Fin.cons a x) = _ from indicator_of_mem (mem_positiveSimplex_cons.mpr ⟨ha, hx⟩) _,
        indicator_of_mem hx, monomial_cons]
    · rw [show F (Fin.cons a x) = 0 from
        indicator_of_notMem (fun h => hx (mem_positiveSimplex_cons.mp h).2) _,
        indicator_of_notMem hx]
  · rw [indicator_of_notMem ha]
    have hz (x : Fin n → ℝ) : F (e.symm (a, x)) = 0 := by
      rw [hE]
      exact indicator_of_notMem (fun h => ha (mem_positiveSimplex_cons.mp h).1) _
    simp [hz]

/-- The simplex monomial formula in (n) free coordinates, including the
dependent last coordinate among the factors. -/
theorem integral_simplexMonomial {n : ℕ} (p : Fin (n + 1) → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in positiveSimplex n t, simplexMonomial p t x) =
      t ^ (n + ∑ i, p i) * (∏ i, (p i).factorial : ℝ) / ((n + ∑ i, p i).factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
    have hs : positiveSimplex 0 t = univ := by ext x; simp [positiveSimplex, ht]
    simp [hs, simplexMonomial_eq, measureReal_def, volume_pi, Measure.pi_empty_univ,
      Nat.factorial_ne_zero]
  | succ n ih =>
    let q := p ∘ Fin.succ
    let m := n + ∑ i, q i
    rw [simplex_fubini]
    calc
      _ = ∫ a in Icc (0 : ℝ) t, a ^ p 0 * ((t - a) ^ m *
          (∏ i, (q i).factorial : ℝ) / (m.factorial : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
        rw [ih q (sub_nonneg.mpr ha.2)]
      _ = (∫ a : ℝ in 0..t, a ^ p 0 * (t - a) ^ m) *
          (∏ i, (q i).factorial : ℝ) / (m.factorial : ℝ) := by
        simp_rw [← mul_div_assoc, ← mul_assoc, integral_div, integral_mul_const,
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht]
      _ = _ := by
        rw [beta_nat, Fin.prod_univ_succ (f := fun i => ((p i).factorial : ℝ)), Fin.sum_univ_succ]
        have he : p 0 + m + 1 = n + 1 + (p 0 + ∑ i : Fin (n + 1), p i.succ) := by dsimp [m, q]; omega
        rw [he]
        field_simp
        simp [q]

/-- Volume of the unit simplex in eliminated coordinates. -/
theorem positiveSimplex_volume (n : ℕ) :
    volume.real (positiveSimplex n 1) = 1 / (n.factorial : ℝ) := by
  simpa [simplexMonomial] using
    (integral_simplexMonomial (fun _ : Fin (n + 1) => 0) (t := 1) zero_le_one)

/-- Every barycentric coordinate has mean (1/(n+1)) on the unit simplex. -/
theorem positiveSimplex_first {n : ℕ} (i : Fin (n + 1)) :
    (∫ x in positiveSimplex n 1, fillSimplex 1 x i) = 1 / ((n + 1).factorial : ℝ) := by
  let p (j : Fin (n + 1)) := if j = i then 1 else 0
  have hi : simplexMonomial p 1 = fun x => fillSimplex 1 x i := by
    funext x
    unfold simplexMonomial
    simp_rw [p, pow_ite, pow_one, pow_zero]
    simp
  have hsum : (∑ j, p j) = 1 := by simp [p]
  have hprod : ∏ j, ((p j).factorial : ℝ) = 1 := by simp [p, apply_ite Nat.factorial]
  simpa [hi, hsum, hprod] using integral_simplexMonomial p (t := 1) zero_le_one

end

end Goldbach.DS5Chambers
