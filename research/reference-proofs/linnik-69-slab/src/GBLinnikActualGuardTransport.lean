import GBLinnikOverlayFinalGateway
import GBLinnikDirectionMomentLink

open MeasureTheory Set
noncomputable section
namespace GBLinnikActualGuardTransport
open GBLinnikDyadicShift GBLinnikDyadicOverlayGate GBLinnikDyadicPaddedCaps
open GBLinnikTransfer GBLinnikDyadicFinalCharge GBLinnikOverlayFinalGateway
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual
open GBLinnikDirectionMomentLink GBLinnikMajorAnalyticCompactEndpointCaps
open LinnikMajorIndex (major)

def domain (N : ℕ) (p : Record × Item) : Set ℝ :=
  let L := exactDelta p.2 N / (N:ℝ)
  Ioc (-L) (1-L) \ excluded N p

theorem domain_meas (N : ℕ) (p : Record × Item) : MeasurableSet (domain N p) := by
  apply measurableSet_Ioc.diff
  exact (GBLinnikMajorAnalyticCompactGeometryPull.measurable_major _ _).union (cellOmitted_meas _ _)

def guardUnit (N : ℕ) (p : Record × Item) : Set ℝ :=
  transported (domain N p) (exactDelta p.2 N/(N:ℝ)) ∩ Ico 0 1

theorem guardUnit_meas (N : ℕ) (p : Record × Item) : MeasurableSet (guardUnit N p) := by
  unfold guardUnit transported
  refine MeasurableSet.inter ?_ measurableSet_Ico
  exact ((domain_meas _ _).inter measurableSet_Ioi).union
    ((GBLinnikSmallPadMoments.translation_emb 1).measurable ((domain_meas _ _).inter measurableSet_Iic))

theorem guards_on_actual_domain {N : ℕ} {p : Record × Item} {a : Cap}
    (hcap : lookupCap p.1.cell = some a) {x : ℝ} (hx : x ∈ domain N p)
    {k : ℕ} (hk : k < count a.L) :
    ¬ extremeCylinder (bits a.L) (Int.fract ((2:ℝ)^k*x)) := by
  intro h
  apply hx.2
  apply Or.inr
  unfold cellOmitted
  rw [hcap]
  exact ⟨⟨hx.1, fun hh => hx.2 (Or.inl hh)⟩,⟨k,hk,h⟩⟩

theorem guards_on_unit {N : ℕ} {p : Record × Item} {a : Cap}
    (hcap : lookupCap p.1.cell = some a) {x : ℝ} (hx : x ∈ guardUnit N p)
    {k : ℕ} (hk : k < count a.L) :
    ¬ extremeCylinder (bits a.L) (Int.fract ((2:ℝ)^k*x)) := by
  have h : x ∈ domain N p ∨ x-1 ∈ domain N p := by
    rcases hx.1 with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases h with h|h
  · exact guards_on_actual_domain hcap h hk
  · intro hh
    have hb : bad (count a.L) (bits a.L) x := ⟨k,hk,hh⟩
    have hper := bad_period (count a.L) (bits a.L) (x-1)
    rw [sub_add_cancel] at hper
    obtain ⟨i,hi,he⟩ := hper.mp hb
    exact guards_on_actual_domain hcap h hi he

theorem guardUnit_integral {N : ℕ} {p : Record × Item}
    (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    {g : ℝ→ℝ} (hG : Continuous g) (hGP : Function.Periodic g 1) :
    (∫ x in guardUnit N p, g x) = ∫ x in domain N p, g x := by
  let L := exactDelta p.2 N/(N:ℝ)
  have hsub : domain N p ⊆ Ioc (-L) (1-L) := sdiff_subset
  have hunit := (transport hG hGP (domain_meas _ _) hL hL' hsub).2.1
  have hh : Ico (0:ℝ) 1 =ᵐ[(volume : Measure ℝ)] Icc 0 1 := Ico_ae_eq_Icc' (by norm_num)
  have hcon : guardUnit N p =ᵐ[(volume : Measure ℝ)] transported (domain N p) L := by
    filter_upwards [hh] with x hx
    change (x∈transported (domain N p) L ∧ x∈Ico (0:ℝ) 1) ↔ (x∈transported (domain N p) L)
    rw [hx]
    exact ⟨And.left,fun h => ⟨h,hunit h⟩⟩
  exact (setIntegral_congr_set hcon).trans
    (transport_integral hG hGP (domain_meas _ _) hL hL' hsub)

#print axioms guards_on_unit
#print axioms guardUnit_integral
end GBLinnikActualGuardTransport
