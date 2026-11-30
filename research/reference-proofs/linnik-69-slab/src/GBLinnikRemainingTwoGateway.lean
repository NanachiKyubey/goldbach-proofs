import GBLinnikOverlayAllowance
import GBLinnikActualEnergyCertified
import GBLinnikMajorAnalyticCompactRemainingCertified

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikRemainingTwoGateway
open GBLinnikOverlayAllowance GBLinnikOverlayFinalGateway GBLinnikRootPolygonBridge
open GBLinnikActualEnergyCertified GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikPolygon.Batch GBLinnikRevisedBudget
open GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikTable GBLinnikPaperInterface
open GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikOuterActual
open LinnikMajorIndex (major)

set_option maxHeartbeats 0 in
theorem eRows_length : GBLinnikEnergyRowData.rows.length=104 := by decide +kernel

def energyAt (k : Fin 104) : GBLinnikEnergyRowData.RowItem :=
  GBLinnikEnergyRowData.rows[k.val]'(eRows_length.symm ▸ k.isLt)

theorem energyAt_mem (k : Fin 104) : energyAt k ∈ GBLinnikEnergyRowData.rows :=
  List.getElem_mem ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem energyAt_keys (k : Fin 104) :
    (energyAt k).1.1=(pairAt k).2.1 ∧ (energyAt k).1.2=(pairAt k).2.2.1 ∧
      (energyAt k).2.2=(pairAt k).1 := by
  have h : ∀ j : Fin 104, (energyAt j).1.1=(pairAt j).2.1 ∧
    (energyAt j).1.2=(pairAt j).2.2.1 ∧ (energyAt j).2.2=(pairAt j).1 := by decide +kernel
  exact h k

theorem energyTight_checked {N : ℕ} (hN : baseN<N) (hG : rightNonvanishing)
    {c : Cell} (hc : admissibleCell N c) :
    energyTight N (pairAt (archiveIndex c hc.1)) := by
  let k := archiveIndex c hc.1
  let p := pairAt k
  let x := energyAt k
  obtain ⟨hs,hr,hw⟩ := energyAt_keys k
  have hp : p∈pairs := pairAt_mem k
  have hi := (List.of_mem_zip hp).2
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hc' : p.1.cell = c := (congrArg Record.cell (pairAt_match k)).trans (archiveIndex_spec c hc.1).1
  have hpA := of_decide_eq_true ((List.all_eq_true.mp aligned) _ hp)
  have hK : slab N=x.1.1 := hc.2.1.symm.trans ((congrArg Cell.L hc').symm.trans (hpA.1.trans hs.symm))
  have hQ₀ : GBLinnikEnergyRowData.lowerQ x.1.1 x.1.2 = lowerQ p.2 := by
    change GBLinnikEnergyRowData.lowerQ (energyAt k).1.1 (energyAt k).1.2=_
    rw [hs,hr]
    rfl
  have hQ := (exactQ_bounds p.2 hi hlo hhi).2.1
  have h := energy_row (energyAt_mem k) hG hN hK
    ((congrArg GBLinnikMajorAnalyticCompactRowScale.Row.lo hr).trans_le hlo)
    (hhi.trans_eq (congrArg GBLinnikMajorAnalyticCompactRowScale.Row.hi hr).symm)
    (hQ₀.trans_le hQ) (exactDelta p.2 N/(N:ℝ))
  rw [hw] at h
  exact h

def exceptionalSmallPlus (N : ℕ) (p : Record × Item) : Prop :=
  exceptionalAngular N p.1.cell.L p.1.degree (cutFor p.1.cell.L) ≤ (p.1.exceptionalMajor:ℝ)+4/1000

theorem actual_angle_extra {N : ℕ} {p : Record × Item} (hp : p∈pairs)
    (hN : p.2.2.1.lo≤N) (hHi : N ≤ p.2.2.1.hi) (hK : p.1.cell.L=slab N)
    (hExc : exceptionalSmallPlus N p) : angularWithAllowance N p := by
  unfold angularWithAllowance
  dsimp only
  let q := exactQ p.2 N
  let L := exactDelta p.2 N/(N:ℝ)
  have hi := (List.of_mem_zip hp).2
  have h20 := (item_good p.2 hi).1.trans hN
  have hN0 : 0<N := by omega
  obtain ⟨hQ,hQ₀,hQ₁⟩ := exactQ_bounds p.2 hi hN hHi
  have hqq : 1≤q := hQ.trans_le hQ₀
  have hq : (q:ℝ) ≤ p.2.2.1.Q := by exact_mod_cast hQ₁
  obtain ⟨hL,_,hL₁,hL₂⟩ := exact_radius_scales p.2 hi hN hHi
  have hDis : 8*L*(q:ℝ)^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
      (by positivity : 0≤8*L)).trans_lt hL₂
  have hb : cutFor p.1.cell.L≤q := (remainingRows_checked p hp).2.2.2.1.trans hQ₀
  have hB : 1≤cutFor p.1.cell.L := by unfold cutFor; split <;> decide
  have he := outsideCharge_bound hN0 hqq hL (hL₁.trans (by norm_num)) hDis (d:=p.1.degree)
  rw [←hK,angularTail_split hB hb] at he
  have hx := remaining_record p hp hN hHi
    (fun i h_i h_s => lagItem_one i h_i h_s primeProduct2048_eq)
  have hsum := add_le_add hExc hx
  have hf := he.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  apply hf.trans_eq
  change _ = ((p.1.exceptionalMajor:ℝ)+(p.1.remainingMajor:ℝ)+4/1000)*((3/4:ℝ)*N)
  ring

set_option maxHeartbeats 2000000 in
theorem frozen_from_exceptional_and_directions
    (h : printedGRH → ∀ N c, baseN < N → Even N → slab N∈Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, let k := archiveIndex c hc.1;
        exceptionalSmallPlus N (pairAt k) ∧ directionClaim N k) :
    frozen := by
  apply frozen_from_budget_allowance
  intro hG N c hN hEven hSl hc
  let k := archiveIndex c hc.1
  obtain ⟨hEx,hDir⟩ := h hG N c hN hEven hSl hc
  have hp : (pairAt k).1.cell = c :=
    (congrArg Record.cell (pairAt_match k)).trans (archiveIndex_spec c hc.1).1
  have hK : (pairAt k).1.cell.L=slab N := (congrArg Cell.L hp).trans hc.2.1
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  exact ⟨actual_angle_extra (pairAt_mem k) hlo hhi hK hEx,energyTight_checked hN hG hc,hDir⟩

#print axioms energyTight_checked
#print axioms actual_angle_extra
#print axioms frozen_from_exceptional_and_directions
end GBLinnikRemainingTwoGateway
