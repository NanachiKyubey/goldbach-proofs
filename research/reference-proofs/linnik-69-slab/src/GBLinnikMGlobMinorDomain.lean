import GBLinnikMGlobConvolvedSquarefree
import GBLinnikMajorIndexSqfree

open MeasureTheory Set Real
namespace LinnikMajorIndex

/-- On the chosen period, every squarefree rational of denominator at most Q
which is closer than L is in the listed major arcs. Integer translates do not
cross a boundary: negative rationals of denominator ≤Q are at least 1/Q from 0. -/
theorem minor_width_sqfree {θ Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0≤L)
    (hsep : 8*L*Q^2<1) (hθ : θ∈Ioc (-L) (1-L))
    (hminor : θ∉major ⌊Q⌋₊ L)
    {r : ℚ} (hsf : Squarefree r.den) (hq : (r.den:ℝ)≤Q) :
    L ≤ |θ-(r:ℝ)| := by
  by_contra! hclose
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hone : (1:ℝ)≤Q := (show (1:ℝ)≤r.den by exact_mod_cast r.pos).trans hq
  have hsmall : 2*L < 1/(r.den:ℝ) := by
    apply (lt_div_iff₀ hd).mpr
    have h1 := mul_le_mul_of_nonneg_left hq (show 0≤2*L by positivity)
    have h2 := mul_le_mul_of_nonneg_left hone (show 0≤L*Q by positivity)
    nlinarith only [h1,h2,hsep, mul_nonneg hL hQ]
  obtain ⟨hθl,hθr⟩ := hθ
  have hR : 0 ≤ r ∧ r < 1 := by
    constructor
    · by_contra! hr
      have hrR : (r:ℝ)<0 := by exact_mod_cast hr
      have hgap := LinnikArcGeometry.rat_separation (s:=(0:ℚ)) hr.ne
      simp only [Rat.den_zero,Nat.cast_one,mul_one,Rat.cast_zero,sub_zero,abs_of_neg hrR] at hgap
      linarith only [hgap,hsmall,hθl,(abs_lt.mp hclose).2]
    · have hrR : (r:ℝ)<1 := by linarith only [hθr,(abs_lt.mp hclose).1]
      exact_mod_cast hrR
  obtain ⟨i,hi,he⟩ := sqfree_center_exists hR hsf ((Nat.le_floor_iff hQ).mpr hq)
  apply hminor
  simp only [major,mem_iUnion]
  refine ⟨i,hi,?_⟩
  unfold arc
  rw [he,mem_Ioc]
  exact ⟨by linarith only [(abs_lt.mp hclose).1],by linarith only [(abs_lt.mp hclose).2]⟩

#print axioms minor_width_sqfree
end LinnikMajorIndex

namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters
open scoped Classical

/-- Global-pole convolution bound on the exact finite odd+half-shift major-arc
complement in the selected period. No width assumption for unsupported centers. -/
theorem convolved_global_actual_minor {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    (hmax : N≤2^143) {θ Q0 D : ℝ} (hQ0 : 0<Q0) (hD : 16≤D)
    (hsep : 8*(D/(N:ℝ))*Q0^2<1)
    (hθ : θ∈Ioc (-(D/(N:ℝ))) (1-D/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major ⌊Q0⌋₊ (D/(N:ℝ))) :
    ‖∫ v, kern v*globalPole N (shifted N θ v)‖ ≤
      max (7*(N:ℝ)/(2*Q0)) ((N:ℝ)/(2*π*D*(D^2-1))) +
      (14*Qglob N/π)*2.081 +
      (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) := by
  apply convolved_global_minor_sqfree hN hmax hQ0 hD
  intro r hr hq
  have hpos := N_pos_real hN
  have hL : 0≤D/(N:ℝ) := div_nonneg (by linarith) hpos.le
  have hh := LinnikMajorIndex.minor_width_sqfree hQ0.le hL hsep hθ hminor hr hq
  rw [abs_mul,abs_of_pos hpos,mul_comm (N:ℝ)]
  exact (div_le_iff₀ hpos).mp hh

#print axioms convolved_global_actual_minor
end GBLinnikMGlobPointwise
