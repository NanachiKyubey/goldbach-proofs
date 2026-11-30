import GBLinnikMajorAnalyticCompactMersenneCheckBase

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedLag18 :
    ((lagItems.drop 108).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag19 :
    ((lagItems.drop 114).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel
theorem checkedLag20 :
    ((lagItems.drop 120).take 6).all (fun i => decide (lagCheck i))=true := by decide +kernel

end GBLinnikMajorAnalyticCompactGeometryPull
