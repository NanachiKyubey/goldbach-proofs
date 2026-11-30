import GBLinnikShortQ0ArithmeticAgreement
import GBLinnikShortQ0Gateway
import GBLinnikShortQ0Targets

open Set MeasureTheory
noncomputable section
namespace GBLinnikShortQ0NumericTransfer
open GBLinnikGatedAxisWide GBLinnikTransfer GBLinnikShortQ0Shape
open GBLinnikShortQ0Targets GBLinnikShortQ0ArithmeticAgreement
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTableArithmetic
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge

theorem moment_of_number {L M K : ℕ} (hM : 9≤M) (q : Fin 4)
    (a b c : List ℕ)
    (ha : wideHalf 8 (tilt q/3)=a) (hb : wideHalf 8 (2*tilt q/3)=b)
    (hc : wideHalf 8 (tilt q)=c)
    (hn : GBLinnikShortQ0Numeric.total L (M-9+1) M K a b c ≤ num L q)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Ico 0 1)
    (hg : ∀ x∈E,∀ k≤K,¬extremeCylinder M (Int.fract ((2:ℝ)^k*x))) :
    (∫ x in E,Real.exp (axisSignal (tilt q/3) 1 (coeffs L (tilt q)) x)) ≤ (moment L q:ℝ) := by
  obtain ⟨ht,ht'⟩ := tilt_range q
  have ht'' : 0≤tilt q/3 ∧ tilt q/3≤54/25 := ⟨by positivity,by linarith⟩
  have h := wide_half_integral (B:=8) (M:=M) (K:=K) (by decide) hM
    (coeffs L (tilt q)) (tilt q/3) (coeffs_nonneg_bound _ ht.le ht') ht'' hE hsub hg
  dsimp only at h
  simp only [coeffs,List.map_cons,List.map_append,List.map_replicate,List.map_nil,ha,hb,hc] at h
  rw [show axisScale=(2:ℕ)^80 by rfl,←sum_agree L (M-9+1) M K a b c] at h
  have hn' : (GBLinnikShortQ0Numeric.total L (M-9+1) M K a b c:ℝ)≤num L q := by exact_mod_cast hn
  have hb := h.trans (div_le_div_of_nonneg_right hn' (by positivity))
  unfold moment
  push_cast
  simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_add,coeffs, show 80+(8+1)=89 by decide] using hb

theorem actual_of_number {N : ℕ} {p : Record × Item} {a₀ : Cap}
    {i : Fin 104} (b₀ : CertifiedCase i) (j : ℕ) (q : Fin 4)
    (hK : 4≤slab N) (hcap : lookupCap p.1.cell=some a₀)
    (hB : 9≤bits a₀.L)
    (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    (s : ScalarOK b₀ (slab N) j q)
    (a b c : List ℕ)
    (ha : wideHalf 8 (tilt q/3)=a) (hb : wideHalf 8 (2*tilt q/3)=b)
    (hc : wideHalf 8 (tilt q)=c)
    (hn : GBLinnikShortQ0Numeric.total (slab N) (bits a₀.L-9+1)
      (bits a₀.L) (count a₀.L-1) a b c ≤ num (slab N) q) :
    (volume (domain N p ∩ directionBad N b₀.layers[j]! 0)).toReal ≤
      (b₀.eps[j]!:ℝ)*probabilityWeight 0 := by
  obtain ⟨he,hx,hu⟩ := s
  have hguard : ∀ x∈guardUnit N p, ∀ k≤count a₀.L-1, ¬extremeCylinder
      (bits a₀.L) (Int.fract ((2:ℝ)^k*x)) := by
    intro x hx k hk
    have hn : 0<count a₀.L := by unfold count; split <;> decide
    exact guards_on_unit hcap hx (by omega)
  exact GBLinnikShortQ0Gateway.actual_from_moment (p:=p) b₀.layers[j]! hK hL hL'
    (tilt_range q).1 he hx hu
    (moment_of_number hB q a b c ha hb hc hn (guardUnit_meas N p) (fun _ h => h.2) hguard)

#print axioms actual_of_number
end GBLinnikShortQ0NumericTransfer
