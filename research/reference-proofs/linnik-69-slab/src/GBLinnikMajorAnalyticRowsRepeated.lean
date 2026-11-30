import GBLinnikWeilDecompAssembly
import GBLinnikMajorAnalyticXiRow

open Complex Finset
namespace GBLinnikMajorAnalyticRowsRepeated
open GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
  GBLinnikMajorAnalyticHadamardBridge GBLinnikMajorAnalyticActualRow

/-- Repetition by true multiplicity preserves the entire positive row. -/
theorem repeat_hasSum {ι : Type*} (m : ι → ℕ) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {A : ℝ} (h : HasSum (fun i => (m i:ℝ)*f i) A) :
    HasSum (fun j : (Σ i : ι, Fin (m i)) => f j.1) A := by
  let g : (Σ i : ι, Fin (m i)) → ℝ := fun j => f j.1
  have hinner (i : ι) : (∑' _ : Fin (m i), f i) = (m i:ℝ)*f i := by
    simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
  have hs : Summable g := by
    refine (summable_sigma_of_nonneg (f:=g) (fun j => hf j.1)).mpr ⟨?_,?_⟩
    · intro i
      exact (hasSum_fintype _).summable
    · simpa only [g,hinner] using h.summable
  have hv : ∑' j, g j = A := by
    rw [hs.tsum_sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => f i)).summable)]
    simpa only [g,hinner] using h.tsum_eq
  exact hv ▸ hs.hasSum

noncomputable def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : zeros χ) : ℕ :=
  analyticOrderNatAt χ.LFunction s.val

abbrev Repeated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  Σ s : zeros χ, Fin (multiplicity χ s)

theorem primitive_repeat_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (t : ℝ) :
    HasSum (fun j : Repeated χ => 4/(4+(t-j.1.val.im)^2))
      (2*(logDeriv (completion χ) (point (5/2) t)).re) := by
  apply repeat_hasSum (multiplicity χ) (fun i : zeros χ => 4/(4+(t-i.val.im)^2)) (fun _ => by positivity)
  have h := dirichlet_row χ hχ hp hGRH (actual_canonical χ hχ hp hGRH) (σ:=5/2) (by norm_num) t
  norm_num [lorentz,multiplicity] at h ⊢
  exact h

noncomputable def rowBudget (q : ℕ) (t : ℝ) : ℝ :=
    Real.log ((q:ℝ)*(|t|+4))+1

theorem rowBudget_nonneg {q : ℕ} [NeZero q] (t : ℝ) : 0 ≤ rowBudget q t := by
  have hQ : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog : 0 ≤ Real.log ((q:ℝ)*(|t|+4)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg t]))
  unfold rowBudget
  linarith

/-- Genuine nonprincipal row for any finite collection of repeated analytic zeros.
It has the manuscript's per-ordinate logarithmic weight. -/
theorem primitive_finite_budget {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (t : ℝ)
    (S : Finset (Repeated χ)) :
    (∑ j ∈ S, 4/(4+(t-j.1.val.im)^2)) ≤ rowBudget q t := by
  have h := primitive_repeat_row χ hχ hp hGRH t
  calc
    _ ≤ ∑' j : Repeated χ, 4/(4+(t-j.1.val.im)^2) :=
      h.summable.sum_le_tsum S (fun _ _ => by positivity)
    _ = _ := h.tsum_eq
    _ ≤ _ := GBLinnikWeilDecompAssembly.completion_row_upper χ hχ t

end GBLinnikMajorAnalyticRowsRepeated

#print axioms GBLinnikMajorAnalyticRowsRepeated.primitive_finite_budget
