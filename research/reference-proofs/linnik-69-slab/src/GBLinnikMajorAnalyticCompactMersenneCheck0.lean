import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag0 :
    ((lagItems.drop 0).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag1 :
    ((lagItems.drop 6).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag2 :
    ((lagItems.drop 12).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
