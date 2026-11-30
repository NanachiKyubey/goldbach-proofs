import GBLinnikWeilActualDecaySpecialize
import GBLinnikWeilEulerBound

open MeasureTheory Set Finset
open scoped FourierTransform
namespace GBLinnikWeilPrimePenaltyBound
open Real GBLinnikWeilActualDecay GBLinnikWeilFormula GBLinnikWeilPrimeBridge
open GBLinnikWeilDirichletPrime
noncomputable section

theorem W0_antitone (V : ℝ) (hv : 0 < V) : AntitoneOn (W0 V) (Icc 0 V) := by
  have hd (x : ℝ) := W0_deriv hv x
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  unfold W1
  have hb : 0 < b V := by unfold b; exact div_pos pi_pos hv
  have hz : 0 ≤ 1-x/V := sub_nonneg.mpr ((div_le_one hv).mpr (le_of_lt hx.2))
  have hs : 0 ≤ sin (b V*x) := by
    apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hb.le (le_of_lt hx.1))
    have hi := mul_le_mul_of_nonneg_left (le_of_lt hx.2) hb.le
    have hV : b V*V = π := div_mul_cancel₀ π hv.ne'
    exact hi.trans_eq hV
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hz) hs

theorem Wreal_nonneg (V : ℝ) (hv : 0 < V) (u : ℝ) : 0 ≤ Wreal V u := by
  unfold Wreal
  by_cases hu : u ∈ Icc (-V) V
  · rw [indicator_of_mem hu]
    have hV : W0 V V = 0 := by simpa [g] using g_V hv 0
    rw [← hV]
    have h := abs_le.mpr hu
    exact W0_antitone V hv ⟨abs_nonneg _,h⟩ ⟨hv.le,le_rfl⟩ h
  · rw [indicator_of_notMem hu]

theorem Wreal_antitone (V : ℝ) (hv : 0 < V) : AntitoneOn (Wreal V) (Ici 0) := by
  intro x hx y hy hxy
  by_cases hyV : y ≤ V
  · have hxV := hxy.trans hyV
    have hxx : x ∈ Icc (-V) V := ⟨by linarith only [hv,hx.out],hxV⟩
    have hyy : y ∈ Icc (-V) V := ⟨by linarith only [hv,hy.out],hyV⟩
    unfold Wreal
    rw [indicator_of_mem hxx,indicator_of_mem hyy,abs_of_nonneg (show 0 ≤ x from hx),abs_of_nonneg (show 0 ≤ y from hy)]
    exact W0_antitone V hv ⟨hx,hxV⟩ ⟨hy,hyV⟩ hxy
  · rw [W_support V y (lt_of_not_ge hyV)]
    exact Wreal_nonneg V hv x

/-- The exact finite prime penalty used by the verifier; independent of
the character and the frequency shift. -/
def P (V : ℝ) : ℝ :=
  ∑ n ∈ range ⌊rexp V⌋₊,
    2 * ArithmeticFunction.vonMangoldt (n+1) *
      Wreal V (Real.log (n+1)) * rexp (-Real.log (n+1)/2)

theorem prime_penalty_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (V τ : ℝ) (hv : 0 < V) :
    - (finitePenalty χ τ V (Wreal V)).re / π ≤ P V := by
  have hπ := pi_pos
  apply (div_le_iff₀ hπ).2
  unfold finitePenalty P
  rw [Complex.re_sum, ← sum_neg_distrib, sum_mul]
  apply sum_le_sum
  intro n hn
  let v := Real.log (n+1)
  let w := Wreal V v
  let z := (2*π:ℝ) • (c χ n * e v τ * w * rexp (-v/2))
  have h := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  have hc : ‖c χ n‖ ≤ ArithmeticFunction.vonMangoldt (n+1) := by
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one _)
      ArithmeticFunction.vonMangoldt_nonneg
  have hw : 0 ≤ w := Wreal_nonneg V hv _
  have hz : ‖z‖ ≤ (2*π)*ArithmeticFunction.vonMangoldt (n+1)*w*rexp (-v/2) := by
    dsimp only [z]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_mul,norm_mul,norm_mul,norm_e,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (Real.exp_nonneg _),mul_one]
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) (Real.exp_nonneg (-v/2)))
      (show 0 ≤ 2*π by positivity)
    convert H using 1 <;> ring
  change -z.re ≤ (2*ArithmeticFunction.vonMangoldt (n+1)*w*rexp (-v/2))*π
  exact h.trans (hz.trans_eq (by ring))

#print axioms Wreal_antitone
#print axioms prime_penalty_le
end
end GBLinnikWeilPrimePenaltyBound
