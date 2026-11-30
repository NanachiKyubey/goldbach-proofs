import GBLinnikRemainingTwoGateway
import GBLinnikOverlaySlackSix
import GBLinnikDirectionReflectionGate

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikSlackSixGateway
open GBLinnikOverlayAllowance GBLinnikOverlayFinalGateway GBLinnikRootPolygonBridge
open GBLinnikActualEnergyCertified GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikPolygon.Batch GBLinnikRevisedBudget
open GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikTable GBLinnikPaperInterface
open GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikOuterActual
open LinnikMajorIndex (major)

open GBLinnikOverlaySlackSix GBLinnikRemainingTwoGateway

def exceptionalSlackSix (N : ℕ) (p : Record × Item) : Prop :=
  exceptionalAngular N p.1.cell.L p.1.degree (cutFor p.1.cell.L) ≤ (p.1.exceptionalMajor:ℝ)+spare p

theorem actual_angle_slack_six {N : ℕ} {p : Record × Item} (hp : p∈pairs)
    (hN : p.2.2.1.lo≤N) (hHi : N ≤ p.2.2.1.hi) (hK : p.1.cell.L=slab N)
    (hExc : exceptionalSlackSix N p) : angularWithSlackSix N p := by
  unfold angularWithSlackSix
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
  change _ = ((p.1.exceptionalMajor:ℝ)+(p.1.remainingMajor:ℝ)+spare p)*((3/4:ℝ)*N)
  ring

open GBLinnikDirectionReflectionGate
set_option maxHeartbeats 3000000 in
theorem frozen_from_slack_six_and_representatives
    (h : printedGRH → ∀ N c, baseN < N → Even N → slab N∈Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, let k := archiveIndex c hc.1;
        exceptionalSlackSix N (pairAt k) ∧ representativeClaim N k) : frozen := by
  apply frozen_from_budget_slack_six
  intro hG N c hN hEven hSl hc
  let k := archiveIndex c hc.1
  obtain ⟨hEx,hDir⟩ := h hG N c hN hEven hSl hc
  have hp : (pairAt k).1.cell = c :=
    (congrArg Record.cell (pairAt_match k)).trans (archiveIndex_spec c hc.1).1
  have hK : (pairAt k).1.cell.L=slab N := (congrArg Cell.L hp).trans hc.2.1
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  exact ⟨actual_angle_slack_six (pairAt_mem k) hlo hhi hK hEx,energyTight_checked hN hG hc,
    direction_from_representatives hc hDir⟩

#print axioms frozen_from_slack_six_and_representatives
end GBLinnikSlackSixGateway
