import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag15 :
    ((lagItems.drop 90).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag16 :
    ((lagItems.drop 96).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag17 :
    ((lagItems.drop 102).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
