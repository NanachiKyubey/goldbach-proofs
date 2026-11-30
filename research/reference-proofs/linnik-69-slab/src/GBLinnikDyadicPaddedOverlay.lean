import GBLinnikDyadicPaddedCaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Finset
namespace GBLinnikDyadicPaddedOverlay
open GBLinnikDyadicPaddedCaps
open GBLinnikTableArithmetic GBLinnikTableSlack GBLinnikRevisedBudget

def overlay (r : Record) : Record :=
  match lookupCap r.cell with
  | none => r
  | some a => {r with dyadic := a.result+1/10000}

def table : List Record := revisedTable.map overlay

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem overlay_checked : checked (99/100) table := by decide +kernel

theorem result_bound {a : Cap} (ha : a ∈ rows) : 32≤a.delta ∧ a.result≤1 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

theorem pole_cross {X T : ℝ} (hx : 0≤X) (ht : 0≤T)
    (hX : X≤1/25) (hT : T≤1/10^8) :
    (√X+√T)^2 ≤ X+T+1/10000 := by
  have hsX : √X≤(1/5:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num at hX ⊢; exact hX⟩
  have hsT : √T≤(1/10000:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num at hT ⊢; exact hT⟩
  nlinarith only [sq_sqrt hx,sq_sqrt ht,
    mul_le_mul hsX hsT (Real.sqrt_nonneg _) (show (0:ℝ)≤1/5 by norm_num)]

#print axioms overlay_checked
#print axioms result_bound
#print axioms pole_cross
end GBLinnikDyadicPaddedOverlay
