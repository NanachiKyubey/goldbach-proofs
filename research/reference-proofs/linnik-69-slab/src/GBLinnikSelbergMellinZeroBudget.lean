import GBLinnikSelbergMellinShiftedRows
import GBLinnikSelbergMellinRect

open Complex MeasureTheory
noncomputable section
namespace GBLinnikSelbergMellinZeroBudget
open GBLinnikSelbergMellinIBP GBLinnikSelbergMellinStrip GBLinnikSelbergMellinPrime
open GBLinnikSelbergMellinShiftedRows GBLinnikMajorAnalyticPoissonMoments
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikMajorAnalyticPrincipalBudget GBLinnikMajorAnalyticXiCore XiZeros

lemma zero_ave {N δ : ℝ} (hN : 0<N) (hδ : δ≤1)
    (hM₀ : moment δ (f δ) (-1/2) ≤ 61/100)
    (hM₂ : moment δ (f2 δ) (3/2) ≤ 32/5)
    {z : ℂ} (hz : z.re=1/2) :
    ‖kernel N δ z‖ ≤ ((8/5)*Real.sqrt N)*ave z.im := by
  have he : z = point (1/2) z.im := by
    apply Complex.ext
    · simpa [point,mul_re] using hz
    · simp [point,mul_im]
  have h := kernel_le hδ hM₀ hM₂ z.im
  rw [← he] at h
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,hz,← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N)).trans_eq (by ring)

theorem abstract_budget {ι : Type*} (ρ : ι→ℂ) (m : ι→ℕ) (hρ : ∀ i, (ρ i).re=1/2)
    {N δ : ℝ} (hN : 0<N) (hδ : δ≤1)
    (hM₀ : moment δ (f δ) (-1/2) ≤ 61/100)
    (hM₂ : moment δ (f2 δ) (3/2) ≤ 32/5)
    (b Cp Cm : ℝ)
    (hp : HasSum (fun i => (m i:ℝ)*K (5/2-(ρ i).im)) Cp)
    (hn : HasSum (fun i => (m i:ℝ)*K (-5/2-(ρ i).im)) Cm)
    (hbp : Cp ≤ b) (hbn : Cm ≤ b) :
    ‖∑' i, (m i:ℂ)*kernel N δ (ρ i)‖ ≤ ((8/5)*Real.sqrt N)*b := by
  let A : ℝ := (8/5)*Real.sqrt N
  have hA : 0≤A := by unfold A; positivity
  have hav (i : ι) :
      (m i:ℝ)*ave (ρ i).im =
        ((m i:ℝ)*K (5/2-(ρ i).im) + (m i:ℝ)*K (-5/2-(ρ i).im))/2 := by
    unfold ave K
    rw [show (5/2-(ρ i).im)^2 = ((ρ i).im-5/2)^2 by ring,
      show (-5/2-(ρ i).im)^2 = ((ρ i).im+5/2)^2 by ring]
    ring
  have hA' : HasSum (fun i => A*((m i:ℝ)*ave (ρ i).im)) (A*((Cp+Cm)/2)) := by
    simpa only [hav] using ((hp.add hn).div_const (2:ℝ)).mul_left A
  have hbound (i : ι) : ‖(m i:ℂ)*kernel N δ (ρ i)‖ ≤ A*((m i:ℝ)*ave (ρ i).im) := by
    rw [norm_mul,Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_left (zero_ave hN hδ hM₀ hM₂ (hρ i)) (Nat.cast_nonneg (α:=ℝ) (m i)) using 1
    unfold A
    ring
  have hS := Summable.of_nonneg_of_le (fun i => norm_nonneg ((m i:ℂ)*kernel N δ (ρ i)))
    hbound hA'.summable
  apply (norm_tsum_le_tsum_norm hS).trans
  refine (hS.tsum_le_tsum hbound hA'.summable).trans ?_
  rw [hA'.tsum_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) hA

 theorem nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N) (hδ : δ≤1)
    (hM₀ : moment δ (f δ) (-1/2) ≤ 61/100)
    (hM₂ : moment δ (f2 δ) (3/2) ≤ 32/5) :
    ‖∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*kernel N δ r.val‖ ≤
      ((8/5)*Real.sqrt N)*rowBudget q (5/2) := by
  apply abstract_budget (Subtype.val : zeros χ → ℂ)
    (fun r => analyticOrderNatAt χ.LFunction r.val) (GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH)
    hN hδ hM₀ hM₂ (rowBudget q (5/2))
    _ _ (primitive_group_row χ hχ hp hGRH (5/2)) (primitive_group_row χ hχ hp hGRH (-5/2))
  · exact GBLinnikWeilDecompAssembly.completion_row_upper χ hχ (5/2)
  · convert GBLinnikWeilDecompAssembly.completion_row_upper χ hχ (-5/2) using 1
    norm_num [rowBudget]

theorem principal (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N) (hδ : δ≤1)
    (hM₀ : moment δ (f δ) (-1/2) ≤ 61/100)
    (hM₂ : moment δ (f2 δ) (3/2) ≤ 32/5) :
    ‖∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*kernel N δ r.val‖ ≤
      ((8/5)*Real.sqrt N)*(rowBudget 1 (5/2)+32/15) := by
  apply abstract_budget (Subtype.val : NontrivialZero→ℂ)
    (fun r => analyticOrderNatAt riemannZeta r.val) (xi_zero_re hGRH)
    hN hδ hM₀ hM₂ (rowBudget 1 (5/2)+32/15)
    _ _ (principal_group_row hGRH (5/2)) (principal_group_row hGRH (-5/2))
  · exact xi_row_budget (5/2)
  · convert xi_row_budget (-5/2) using 1
    norm_num [rowBudget]

end GBLinnikSelbergMellinZeroBudget
#print axioms GBLinnikSelbergMellinZeroBudget.nonprincipal
#print axioms GBLinnikSelbergMellinZeroBudget.principal
