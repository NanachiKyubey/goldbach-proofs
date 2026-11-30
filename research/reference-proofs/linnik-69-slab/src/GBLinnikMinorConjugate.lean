import GBLinnikSmallJoint
import GBLinnikMajorAnalyticGammaLaplace
import Mathlib.NumberTheory.MulChar.Duality
import GBLinnikE2SignedGamma
import GBLinnikMajorAnalyticActualRow
import GBLinnikWeilJointShape
import GBLinnikMajorAnalyticCriticalGamma

open Complex Finset
open scoped ComplexConjugate BigOperators
noncomputable section
namespace GBLinnikMinorConjugate
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticActualRow
  GBLinnikMajorAnalyticCompletedZeros.Primitive

private theorem iterated_conj {f : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun x => conj (f (conj x))) z = conj (iteratedDeriv n f (conj z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    rw [show iteratedDeriv n (fun x => conj (f (conj x))) =
      (fun x => conj (iteratedDeriv n f (conj x))) from funext ih]
    have ha : ∀ k x, AnalyticAt ℂ (iteratedDeriv k f) x := by
      intro k x
      induction k with
      | zero => simpa using hf x
      | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
    have hh := ((ha n (conj z)).differentiableAt.hasDerivAt).conj_conj
    simpa [Function.comp_def] using hh.deriv

theorem order_conj {f g : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    (hg : ∀ x, AnalyticAt ℂ g x) (h : ∀ x, g x = conj (f (conj x))) (z : ℂ) :
    analyticOrderAt g (conj z) = analyticOrderAt f z := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg (conj z))]
  rw [show g = _ from funext h]
  simp only [iterated_conj hf, Complex.conj_conj]
  constructor
  · intro hh i hi
    exact (map_eq_zero_iff _ Complex.conjCLE.injective).mp (hh i hi)
  · intro hh i hi
    rw [hh i hi, map_zero]

variable {q : ℕ} [NeZero q]

def zeroConj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : zeros χ ≃ zeros χ⁻¹ where
  toFun z := ⟨conj z.val, by rw [completion_conj_inv χ hχ, Complex.conj_conj, z.property, map_zero]⟩
  invFun z := ⟨conj z.val, by
    have h := completion_conj_inv χ hχ z.val
    rw [z.property] at h
    exact (map_eq_zero_iff _ (Complex.conjCLE.injective)).mp h.symm⟩
  left_inv z := Subtype.ext (Complex.conj_conj _)
  right_inv z := Subtype.ext (Complex.conj_conj _)

theorem zeroConj_im (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (z : zeros χ) :
    (zeroConj χ hχ z).val.im = -z.val.im := by simp [zeroConj]

theorem zeroConj_mult (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (z : zeros χ) :
    mult χ⁻¹ (zeroConj χ hχ z) = mult χ z := by
  have hi : χ⁻¹ ≠ 1 := by simpa using hχ
  exact congrArg ENat.toNat (order_conj
    (fun x => (completion_differentiable χ hχ).analyticAt x)
    (fun x => (completion_differentiable χ⁻¹ hi).analyticAt x)
    (completion_conj_inv χ hχ) z.val)

theorem zeros_conjugate_tsum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (f : ℝ → ℝ) :
    (∑' z : zeros χ⁻¹, (mult χ⁻¹ z : ℝ)*f z.val.im) =
    ∑' z : zeros χ, (mult χ z : ℝ)*f (-z.val.im) := by
  rw [← (zeroConj χ hχ).tsum_eq]
  simp only [zeroConj_im, zeroConj_mult]

open GBLinnikE2SignedGamma (Z Z_re Z_im Z_nonzero norm_Z)
open GBLinnikMajorAnalyticCriticalGamma (rho gammaKernel_norm_sq)
open GBLinnikWeilEndpoint (joint jointLog)
open GBLinnikWeilJointShape (shape exp_jointLog_factor)

def normalizedResidue (lam u t : ℝ) : ℝ :=
  Real.sqrt (2*lam/Real.pi) * ‖Complex.Gamma (rho t)*(Z lam u)^(-rho t)‖

private theorem arg_eq {lam : ℝ} (hl : 0<lam) (u : ℝ) :
    (Z lam u).arg = Real.arctan u := by
  have hB : GBLinnikE2ActualCover.B u = Real.log (√(1+|u|^2)) := by
    rw [Real.log_sqrt (by positivity),sq_abs]; rfl
  rcases le_total 0 u with h | h
  · rw [GBLinnikE2SignedGamma.arg_Z_pos hl h,one_mul,hB,GBLinnikMajorAnalyticLogAngle.theta_eq_arctan (abs_nonneg u),
      abs_of_nonneg h]
  · rw [GBLinnikE2SignedGamma.arg_Z_neg hl h,neg_one_mul,hB,GBLinnikMajorAnalyticLogAngle.theta_eq_arctan (abs_nonneg u),
      abs_of_nonpos h,Real.arctan_neg,neg_neg]

theorem normalizedResidue_eq {lam : ℝ} (hl : 0<lam) (u t : ℝ) :
    normalizedResidue lam u t =
      Real.sqrt (2 / Real.cosh (Real.pi*t)) * shape u * Real.exp (t*Real.arctan u) := by
  unfold normalizedResidue
  unfold shape
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    gammaKernel_norm_sq (Z_nonzero hl u), arg_eq hl, norm_Z hl,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simp only [GBLinnikE2ActualCover.B, Nat.cast_ofNat]
  rw [show (2:ℝ)* (-(1/4)*Real.log (1+u^2))= -(Real.log (1+u^2)/2) by ring,
    Real.exp_neg, show (2:ℝ)*(t*Real.arctan u)=2*Real.arctan u*t by ring]
  field_simp

theorem normalized_pair {lam : ℝ} (hl : 0<lam) (u t : ℝ) :
    (normalizedResidue lam u t + normalizedResidue lam u (-t))/2 = joint |t| |u| := by
  rw [normalizedResidue_eq hl, normalizedResidue_eq hl]
  simp only [mul_neg, neg_mul, Real.cosh_neg]
  unfold joint
  rw [exp_jointLog_factor]
  have hcosh (x y : ℝ) : Real.cosh (|x| * |y|) = Real.cosh (x*y) := by
    rw [← abs_mul]
    rcases le_total 0 (x*y) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  have hAt : Real.arctan |u| = |Real.arctan u| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]
    · rw [abs_of_nonpos h, Real.arctan_neg, abs_of_nonpos (show Real.arctan u ≤ 0 by rw [← neg_nonneg, ← Real.arctan_neg]; exact Real.arctan_nonneg.mpr (neg_nonneg.mpr h))]
  rw [hAt,hcosh]
  have hPI : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi*t) := by
    simpa only [abs_of_pos Real.pi_pos] using hcosh Real.pi t
  rw [hPI,show shape |u| = shape u by simp [shape, sq_abs],Real.cosh_eq (t*Real.arctan u)]
  ring

def residueSum (χ : DirichletCharacter ℂ q) (lam u : ℝ) : ℂ :=
  ∑' z : zeros χ, (mult χ z : ℂ) *
    (Complex.Gamma (rho z.val.im)*(Z lam u)^(-rho z.val.im))

def jointZeroSum (χ : DirichletCharacter ℂ q) (u : ℝ) : ℝ :=
  ∑' z : zeros χ, (mult χ z : ℝ) * joint |z.val.im| |u|

private theorem nonneg_normalized (lam u t : ℝ) : 0 ≤ normalizedResidue lam u t := by
  unfold normalizedResidue
  positivity

theorem residue_pair_bound (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {lam : ℝ} (hl : 0<lam) (u : ℝ)
    (hs : Summable fun z : zeros χ => (mult χ z : ℝ) * joint |z.val.im| |u|) :
    Real.sqrt (2*lam/Real.pi) * (‖residueSum χ lam u‖ + ‖residueSum χ⁻¹ lam u‖)/2
    ≤ jointZeroSum χ u := by
  let M (z : zeros χ) := (mult χ z : ℝ)
  let A (z : zeros χ) := M z * normalizedResidue lam u z.val.im
  let B (z : zeros χ) := M z * normalizedResidue lam u (-z.val.im)
  let J (z : zeros χ) := M z * joint |z.val.im| |u|
  have hA (z) : 0≤A z := mul_nonneg (Nat.cast_nonneg _) (nonneg_normalized ..)
  have hB (z) : 0≤B z := mul_nonneg (Nat.cast_nonneg _) (nonneg_normalized ..)
  have hEq (z) : A z + B z = 2*J z := by
    dsimp [A,B,J]
    linear_combination 2 * M z * normalized_pair hl u z.val.im
  have hSA : Summable A := Summable.of_nonneg_of_le hA (fun z => by
    linarith only [hEq z,hB z]) (hs.mul_left 2)
  have hSB : Summable B := Summable.of_nonneg_of_le hB (fun z => by
    linarith only [hEq z,hA z]) (hs.mul_left 2)
  have hSInv : Summable (fun z : zeros χ⁻¹ => (mult χ⁻¹ z : ℝ) *
      normalizedResidue lam u z.val.im) := by
    rw [← (zeroConj χ hχ).summable_iff]
    simpa only [Function.comp_def,zeroConj_im,zeroConj_mult] using hSB
  have hnorm (ψ : DirichletCharacter ℂ q) (hS : Summable fun z : zeros ψ =>
      (mult ψ z : ℝ) * normalizedResidue lam u z.val.im) :
      Real.sqrt (2*lam/Real.pi) * ‖residueSum ψ lam u‖ ≤
      ∑' z : zeros ψ, (mult ψ z : ℝ) * normalizedResidue lam u z.val.im := by
    have hP : 0 < √(2*lam/Real.pi) := by positivity
    unfold residueSum
    simp_rw [normalizedResidue, ← mul_left_comm (√(2*lam/Real.pi)), ← Complex.norm_natCast,
      ← norm_mul] at hS ⊢
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ hP.le
    exact norm_tsum_le_tsum_norm ((summable_mul_left_iff hP.ne').mp hS)
  have hna : √(2*lam/Real.pi)*‖residueSum χ lam u‖ ≤ ∑' z, A z := hnorm χ hSA
  have hnb := hnorm χ⁻¹ hSInv
  rw [zeros_conjugate_tsum χ hχ] at hnb
  change √(2*lam/Real.pi)*‖residueSum χ⁻¹ lam u‖ ≤ ∑' z, B z at hnb
  have he : (∑' z, A z)+(∑' z, B z) = 2*jointZeroSum χ u := by
    rw [← hSA.tsum_add hSB]
    simp only [hEq,tsum_mul_left]
    rfl
  linarith only [hna,hnb,he]

/-- The finite character average can be replaced by the two-sign bound:
the permutation preserves the coefficients (e.g. equal Gauss norms). -/
theorem finite_average {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (r j w : ι → ℝ) (hw : ∀ i, 0≤w i) (he : ∀ i, w (e i) = w i)
    (h : ∀ i, (r i + r (e i))/2 ≤ j i) :
    (∑ i, w i * r i) ≤ ∑ i, w i * j i := by
  classical
  have hperm : (∑ i, w i * r (e i)) = ∑ i, w i * r i := by
    simpa only [he] using e.sum_comp (fun i => w i*r i)
  calc
    _ = (∑ i, w i * ((r i + r (e i))/2)) := by
      simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
      rw [hperm]
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem residueSum_eq_actual (χ : DirichletCharacter ℂ q) (hχ : χ≠1)
    (hp : χ.IsPrimitive) (hGRH : GBLinnikMajorAnalyticCompletedZeros.rightNonvanishing)
    (lam u : ℝ) :
    residueSum χ lam u =
    ∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℂ) *
      GBLinnikMajorAnalyticGammaLaplace.K (Z lam u) z.val := by
  unfold residueSum GBLinnikMajorAnalyticGammaLaplace.K
  apply tsum_congr
  intro z
  rw [mult_eq_actual χ hχ hp hGRH]
  have hz : rho z.val.im = z.val := by
    apply Complex.ext
    · rw [GBLinnikMajorAnalyticCriticalGamma.rho_re, zero_re χ hχ hp hGRH]
    · exact GBLinnikMajorAnalyticCriticalGamma.rho_im _
  rw [hz, mul_comm (Gamma z.val)]

abbrev PrimitiveNonprincipal (q : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ≠1 ∧ χ.IsPrimitive}

def primitiveInv (q : ℕ) : PrimitiveNonprincipal q ≃ PrimitiveNonprincipal q where
  toFun χ := ⟨χ.val⁻¹, by simpa using χ.property.1, χ.property.2.inv⟩
  invFun χ := ⟨χ.val⁻¹, by simpa using χ.property.1, χ.property.2.inv⟩
  left_inv χ := Subtype.ext (inv_inv _)
  right_inv χ := Subtype.ext (inv_inv _)

theorem gauss_average (ψ : AddChar (ZMod q) ℂ) {lam : ℝ} (hl : 0<lam) (u : ℝ)
    (hs : ∀ χ : PrimitiveNonprincipal q,
      Summable fun z : zeros χ.val => (mult χ.val z : ℝ) * joint |z.val.im| |u|) :
    letI := Fintype.ofFinite (PrimitiveNonprincipal q)
    (∑ χ : PrimitiveNonprincipal q,
      ‖gaussSum χ.val ψ‖ * (√(2*lam/Real.pi)*‖residueSum χ.val lam u‖))
    ≤ ∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖ * jointZeroSum χ.val u := by
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  apply finite_average (primitiveInv q)
  · intro χ
    exact norm_nonneg _
  · intro χ
    exact χ.val.norm_gaussSum_inv ψ
  · intro χ
    change ((√(2*lam/Real.pi)*‖residueSum χ.val lam u‖) +
      √(2*lam/Real.pi)*‖residueSum χ.val⁻¹ lam u‖)/2 ≤ jointZeroSum χ.val u
    rw [← mul_add]
    exact residue_pair_bound χ.val χ.property.1 hl u (hs χ)

theorem gauss_average_small (ψ : AddChar (ZMod q) ℂ)
    (hGRH : GBLinnikMajorAnalyticCompletedZeros.rightNonvanishing)
    {lam u U : ℝ} (hl : 0<lam) (hu : |u|≤U)
    (hs : ∀ χ : PrimitiveNonprincipal q,
      Summable fun z : zeros χ.val => (analyticOrderNatAt χ.val.LFunction z.val : ℝ) *
        GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im|) :
    letI := Fintype.ofFinite (PrimitiveNonprincipal q)
    (∑ χ : PrimitiveNonprincipal q,
      ‖gaussSum χ.val ψ‖ * (√(2*lam/Real.pi) *
        ‖∑' z : zeros χ.val, (analyticOrderNatAt χ.val.LFunction z.val : ℂ) *
          GBLinnikMajorAnalyticGammaLaplace.K (Z lam u) z.val‖))
    ≤ ∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖ *
      ∑' z : zeros χ.val, (analyticOrderNatAt χ.val.LFunction z.val : ℝ) *
        GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im| := by
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  have hmult (χ : PrimitiveNonprincipal q) (z : zeros χ.val) :
      mult χ.val z = analyticOrderNatAt χ.val.LFunction z.val :=
    mult_eq_actual χ.val χ.property.1 χ.property.2 hGRH z
  have hnn (χ : PrimitiveNonprincipal q) (z : zeros χ.val) :
      0≤(analyticOrderNatAt χ.val.LFunction z.val : ℝ)*joint |z.val.im| |u| := by
    unfold joint
    positivity
  have hle (χ : PrimitiveNonprincipal q) (z : zeros χ.val) :
      (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*joint |z.val.im| |u|
      ≤ (analyticOrderNatAt χ.val.LFunction z.val : ℝ) *
        GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im| :=
    mul_le_mul_of_nonneg_left (GBLinnikSmallJoint.dominates_joint (abs_nonneg _) hu
      (abs_nonneg _)) (Nat.cast_nonneg _)
  have hS (χ : PrimitiveNonprincipal q) := Summable.of_nonneg_of_le (hnn χ) (hle χ) (hs χ)
  calc
    _ ≤ ∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖*jointZeroSum χ.val u := by
      have hre (χ : PrimitiveNonprincipal q) := residueSum_eq_actual χ.val χ.property.1 χ.property.2 hGRH lam u
      simpa only [hre] using
        gauss_average ψ hl u (fun χ => by simpa only [hmult] using hS χ)
    _ ≤ _ := by
      apply sum_le_sum
      intro χ _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold jointZeroSum
      simp only [hmult χ]
      exact (hS χ).tsum_le_tsum (hle χ) (hs χ)

#print axioms zeros_conjugate_tsum
#print axioms normalized_pair
#print axioms residue_pair_bound
#print axioms finite_average
#print axioms residueSum_eq_actual
#print axioms gauss_average
#print axioms gauss_average_small
end GBLinnikMinorConjugate
