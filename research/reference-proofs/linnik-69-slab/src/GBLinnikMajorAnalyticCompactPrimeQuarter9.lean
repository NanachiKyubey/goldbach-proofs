import GBLinnikMajorAnalyticCompactPrimeFast
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem quarter9 : primeBlock 1600 1664 = 128611106227651318140672686626829 := by
  rw [←fastPrimeBlock_eq]
  decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
