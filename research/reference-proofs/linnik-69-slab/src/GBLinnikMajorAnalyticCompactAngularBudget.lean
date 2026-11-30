import GBLinnikMajorAnalyticCompactAngularCutSplit
import GBLinnikMajorAnalyticCompactRemainingRows

open Finset Nat LinnikMajorIndex
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikTableArithmetic GBLinnikRevisedBudget GBLinnikSlabs GBLinnikOuterActual

theorem outside_budget_from_exc_and_caps (p : Record × Item) (hp : p∈GBLinnikRevisedBudget.pairs) {N : ℕ}
    (hN : p.2.2.1.lo≤N) (hHi : N ≤ p.2.2.1.hi) (hK : p.1.cell.L=slab N)
    (hExc : exceptionalAngular N p.1.cell.L p.1.degree (cutFor p.1.cell.L) ≤ (p.1.exceptionalMajor:ℝ))
    (hCaps : ∀ i∈lagItems, 0 < i.1 →
      absLagCap 255 i.1 ≤ (i.2.2.1:ℝ)/10^9 ∧ absLagCap 500 i.1 ≤ (i.2.2.2:ℝ)/10^9) :
    let q := exactQ p.2 N
    let L := exactDelta p.2 N/(N:ℝ)
    outsideCharge N p.1.degree q L (major q L) (major 1 L) ≤
      ((3/4:ℝ)*N)*((p.1.exceptionalMajor:ℝ)+(p.1.remainingMajor:ℝ)) := by
  intro q L
  have hi := (List.of_mem_zip hp).2
  have hG := item_good p.2 hi
  have h20 := hG.1.trans hN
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
  have he := outsideCharge_bound hN0 hqq hL (hL₁.trans (by norm_num)) hDis
    (d:=p.1.degree)
  rw [←hK,angularTail_split hB hb] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add hExc (remaining_record p hp hN hHi hCaps))
    (by positivity))

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.outside_budget_from_exc_and_caps
