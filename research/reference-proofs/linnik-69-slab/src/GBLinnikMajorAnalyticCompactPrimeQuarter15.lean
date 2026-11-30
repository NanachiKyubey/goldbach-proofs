import GBLinnikMajorAnalyticCompactPrimeFast
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem quarter15 : primeBlock 1984 2048 = 1077080006783590398598378654541161 := by
  rw [←fastPrimeBlock_eq]
  decide +kernel
end GBLinnikMajorAnalyticCompactGeometryPull
