import GBLinnikMajorAnalyticCompactTwins

namespace GBLinnikMajorAnalyticCompactRowScale
open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
noncomputable section

/-- Rational side conditions sufficient for every integer in a closed tracked
row; only the final transcendental-to-rational error comparison is separate. -/
structure Row where
  lo : ℕ
  hi : ℕ
  Q : ℕ
  delta : ℚ
  capU : ℚ
  Y : ℕ
  deriving DecidableEq, Repr

def good (r : Row) : Prop :=
  10^20≤r.lo ∧ r.lo≤r.hi ∧ 0<r.Q ∧ r.Q≤2^100 ∧ 0≤r.delta ∧
  60≤r.capU ∧ (r.Q:ℚ)*r.capU≤r.Y ∧ (r.Y:ℚ) ≤ (5/6:ℚ)*r.lo ∧
  r.capU^4≤r.lo ∧ (3.14159265358979323847:ℚ)*(5/3)*(r.delta+16)≤r.capU

theorem good_scales (r : Row) (hr : good r) {N : ℕ} (hN : r.lo≤N) :
    let L := (r.delta:ℝ)/(N:ℝ)
    let U := (r.capU:ℝ)
    10^20≤N ∧ 0<r.Q ∧ r.Q≤2^100 ∧ 0≤L ∧ 60≤U ∧
    (r.Q:ℝ)*U≤(r.Y:ℝ) ∧ (r.Y:ℝ)≤(N:ℝ)/(6/5) ∧ U≤(N:ℝ)^(1/4:ℝ) ∧
      2*Real.pi*L/paramN N+16*shiftRate≤U := by
  intro L U
  obtain ⟨hr1,_,hQ,hQ',hδ,hU,hQU,hY,hNx,hCover⟩ := hr
  have hNr' := hr1.trans hN
  have hNp : 0<N := by omega
  have hNr : 0<(N:ℝ) := by exact_mod_cast hNp
  have hNr0 : (r.lo:ℝ)≤N := by exact_mod_cast hN
  have hδ' : 0≤(r.delta:ℝ) := by exact_mod_cast hδ
  have hU' : 60≤U := by unfold U; exact_mod_cast hU
  have hL : 0≤L := by unfold L; positivity
  refine ⟨hNr',hQ,hQ',hL,hU',?_,?_,?_,?_⟩
  · unfold U
    exact_mod_cast hQU
  · have hY' := Rat.cast_le (K:=ℝ).mpr hY
    push_cast at hY'
    linarith
  · have h0 : 0≤U := by linarith
    have hNQ : U^4≤(r.lo:ℝ) := by unfold U; exact_mod_cast hNx
    have he : ((N:ℝ)^(1/4:ℝ))^4=(N:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hNr.le]
      norm_num
    apply (pow_le_pow_iff_left₀ h0 (by positivity) (by decide : (4:ℕ)≠0)).mp
    rw [he]
    exact hNQ.trans hNr0
  · have hShow := Rat.cast_le (K:=ℝ).mpr hCover
    push_cast at hShow
    have he : 2*Real.pi*L/paramN N+16*shiftRate =
        Real.pi*(5/3)*((r.delta:ℝ)+16) := by
      unfold L paramN shiftRate
      field_simp [hNr.ne']
      <;> ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (by norm_num : (0:ℝ)≤5/3))
      (by positivity)).trans hShow

end
end GBLinnikMajorAnalyticCompactRowScale
#print axioms GBLinnikMajorAnalyticCompactRowScale.good_scales
