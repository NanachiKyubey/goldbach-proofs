import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag6 :
    ((lagItems.drop 36).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag7 :
    ((lagItems.drop 42).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag8 :
    ((lagItems.drop 48).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
