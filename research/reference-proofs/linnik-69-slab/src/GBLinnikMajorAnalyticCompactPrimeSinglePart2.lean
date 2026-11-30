import GBLinnikMajorAnalyticCompactPrimeQuarter8
import GBLinnikMajorAnalyticCompactPrimeQuarter9
import GBLinnikMajorAnalyticCompactPrimeQuarter10
import GBLinnikMajorAnalyticCompactPrimeQuarter11
import GBLinnikMajorAnalyticCompactPrimeSplit64
namespace GBLinnikMajorAnalyticCompactGeometryPull
theorem block6 : primeBlock 1536 1792 = 82864881900674544320472838784478716268775813748807512270236385037584401324739127272741465754824602449200694425983887 := by
  rw [block_split (a:=1536) (b:=1728) (c:=1792) (by decide) (by decide),quarter11]
  rw [block_split (a:=1536) (b:=1664) (c:=1728) (by decide) (by decide),quarter10]
  rw [block_split (a:=1536) (b:=1600) (c:=1664) (by decide) (by decide),quarter9]
  rw [quarter8] <;> decide
end GBLinnikMajorAnalyticCompactGeometryPull
