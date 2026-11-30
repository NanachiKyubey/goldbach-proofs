import GBLinnikPureDir11OctCaps
namespace GBLinnikPureDir7.Wide11Oct
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem wideCapBlock32 : weightBlockCheck 32 = true := by decide +kernel
end GBLinnikPureDir7.Wide11Oct
