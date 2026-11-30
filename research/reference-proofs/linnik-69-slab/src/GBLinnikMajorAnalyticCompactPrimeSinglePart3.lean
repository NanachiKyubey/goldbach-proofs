import GBLinnikMajorAnalyticCompactPrimeQuarter12
import GBLinnikMajorAnalyticCompactPrimeQuarter13
import GBLinnikMajorAnalyticCompactPrimeQuarter14
import GBLinnikMajorAnalyticCompactPrimeQuarter15
import GBLinnikMajorAnalyticCompactPrimeSplit64
namespace GBLinnikMajorAnalyticCompactGeometryPull
theorem block7 : primeBlock 1792 2048 = 675229174111935541537857772615646169832571226346907235345531792532681660457577245330290185990815895803 := by
  rw [block_split (a:=1792) (b:=1984) (c:=2048) (by decide) (by decide),quarter15]
  rw [block_split (a:=1792) (b:=1920) (c:=1984) (by decide) (by decide),quarter14]
  rw [block_split (a:=1792) (b:=1856) (c:=1920) (by decide) (by decide),quarter13]
  rw [quarter12] <;> decide
end GBLinnikMajorAnalyticCompactGeometryPull
