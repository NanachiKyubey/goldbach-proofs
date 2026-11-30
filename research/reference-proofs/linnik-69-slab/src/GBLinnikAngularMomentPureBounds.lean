import GBLinnikAngularMomentPureSound
open Finset
namespace GBLinnikAngularMomentHistogram

theorem pureEval_eq (qs : Finset ℕ) (Q M A j : ℕ) (W : List (ℕ × ℤ))
    (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q)
    (hw : weightsList qs Q M (List.range (Q+1)) = W) :
    anchorNatEval qs Q M A j = GBLinnikAngularMomentPure.moment A j W := by
  rw [pure_moment,←hw,numericMoment_eq _ _ _ _ _ hqs]

theorem pureAnchor2_le (qs : Finset ℕ) (Q M A : ℕ) (W : List (ℕ × ℤ))
    (hA : 4≤A) (hM : 0<M) (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q)
    (hW : ∀ q ∈ qs, q.totient^2 ∣ M)
    (hw : weightsList qs Q M (List.range (Q+1)) = W)
    (b : ℚ)
    (h : ((GBLinnikAngularMomentPure.moment A 2 W:ℤ):ℚ)/((M:ℚ)*(Wscale A:ℚ)^2) ≤ b) :
    anchorMomentR qs A 2 ≤ (b:ℝ) := by
  rw [anchorEval2 qs Q M A hA hM hqs hW,pureEval_eq qs Q M A 2 W hqs hw]
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  exact h'

theorem pureAnchor4_le (qs : Finset ℕ) (Q M A : ℕ) (W : List (ℕ × ℤ))
    (hA : 4≤A) (hM : 0<M) (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q)
    (hW : ∀ q ∈ qs, q.totient^2 ∣ M)
    (hw : weightsList qs Q M (List.range (Q+1)) = W)
    (b : ℚ)
    (h : ((GBLinnikAngularMomentPure.moment A 4 W:ℤ):ℚ)/((M:ℚ)*(Wscale A:ℚ)^4) ≤ b) :
    anchorMomentR qs A 4 ≤ (b:ℝ) := by
  rw [anchorEval4 qs Q M A hA hM hqs hW,pureEval_eq qs Q M A 4 W hqs hw]
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  exact h'

theorem pureAnchor0_le (qs : Finset ℕ) (A : ℕ) (hqs : ∀ q ∈ qs, 0<q)
    (b : ℚ) (h : ∑ q ∈ qs, (1:ℚ)/(q.totient:ℚ) ≤ b) : anchorMomentR qs A 0 ≤ (b:ℝ) := by
  rw [anchorEval0 qs A hqs]
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  exact h'

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.pureAnchor4_le
