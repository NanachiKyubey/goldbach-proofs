import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag3 :
    ((lagItems.drop 18).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag4 :
    ((lagItems.drop 24).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag5 :
    ((lagItems.drop 30).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
