import GBLinnikMajorAnalyticCompactRemainingNumeric
import GBLinnikRevisedBudget
import GBLinnikMajorAnalyticCompactRowsQ

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikTableArithmetic GBLinnikRevisedBudget
noncomputable section

def remainRowCheck (p : Record × Item) : Prop :=
  4 ≤ p.1.cell.L ∧ p.1.cell.L≤139 ∧ p.1.degree≤10 ∧
  cutFor p.1.cell.L≤lowerQ p.2 ∧
  remainRat p.1.cell.L (cutFor p.1.cell.L) p.2.2.2.1.qlog ≤ p.1.remainingMajor

private instance (p : Record × Item) : Decidable (remainRowCheck p) := by
  unfold remainRowCheck
  infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem remainingBlock0 :
    ((pairs.drop 0).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock1 :
    ((pairs.drop 8).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock2 :
    ((pairs.drop 16).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock3 :
    ((pairs.drop 24).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock4 :
    ((pairs.drop 32).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock5 :
    ((pairs.drop 40).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock6 :
    ((pairs.drop 48).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock7 :
    ((pairs.drop 56).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock8 :
    ((pairs.drop 64).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock9 :
    ((pairs.drop 72).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock10 :
    ((pairs.drop 80).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock11 :
    ((pairs.drop 88).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingBlock12 :
    ((pairs.drop 96).take 8).all (fun i => decide (remainRowCheck i))=true := by decide +kernel

theorem remainingRows_checked (p : Record × Item) (hp : p∈pairs) : remainRowCheck p := by
  have he : pairs.all (fun i => decide (remainRowCheck i))=true := by
    have hs : pairs=((pairs.drop 0).take 8) ++ ((pairs.drop 8).take 8) ++ ((pairs.drop 16).take 8) ++ ((pairs.drop 24).take 8) ++ ((pairs.drop 32).take 8) ++ ((pairs.drop 40).take 8) ++ ((pairs.drop 48).take 8) ++ ((pairs.drop 56).take 8) ++ ((pairs.drop 64).take 8) ++ ((pairs.drop 72).take 8) ++ ((pairs.drop 80).take 8) ++ ((pairs.drop 88).take 8) ++ ((pairs.drop 96).take 8) := by rfl
    nth_rw 1 [hs]
    simp only [List.all_append, remainingBlock0, remainingBlock1, remainingBlock2, remainingBlock3, remainingBlock4, remainingBlock5, remainingBlock6, remainingBlock7, remainingBlock8, remainingBlock9, remainingBlock10, remainingBlock11, remainingBlock12, Bool.and_true]
  exact of_decide_eq_true (List.all_eq_true.mp he p hp)

theorem remaining_record (p : Record × Item) (hp : p∈pairs) {N : ℕ}
    (hN : p.2.2.1.lo≤N) (hHi : N ≤ p.2.2.1.hi)
    (hP : ∀ i∈lagItems, 0 < i.1 →
      absLagCap 255 i.1 ≤ (i.2.2.1:ℝ)/10^9 ∧ absLagCap 500 i.1 ≤ (i.2.2.2:ℝ)/10^9) :
    remainingAngular N p.1.cell.L p.1.degree (cutFor p.1.cell.L) (exactQ p.2 N) ≤
      (p.1.remainingMajor:ℝ) := by
  obtain ⟨h1,h2,hd,hb,hC⟩ := remainingRows_checked p hp
  have hi := (List.of_mem_zip hp).2
  have hG := item_good p.2 hi
  have h20 := hG.1.trans hN
  obtain ⟨hq,hq2,hq3⟩ := exactQ_bounds p.2 hi hN hHi
  have hc := (numeric_caps p.2 hi).1.1
  have hCap : p.2.2.1.Q≤(2:ℕ)^p.2.2.2.1.qlog := by exact_mod_cast hc
  have hb' : cutFor p.1.cell.L=255 ∨ cutFor p.1.cell.L=500 := by unfold cutFor; split <;> simp
  have h := remainRat_sound (qlog:=p.2.2.2.1.qlog)
    (show 2<N by omega) h1 h2 hd (hb.trans hq2) hb' (hq3.trans hCap) (hq.trans_le hq2) hP
  exact h.trans (by exact_mod_cast hC)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.remaining_record
