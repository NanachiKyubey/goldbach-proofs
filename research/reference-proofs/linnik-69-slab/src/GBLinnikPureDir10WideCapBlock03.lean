import GBLinnikPureDir10WideCaps
namespace GBLinnikPureDir7.Wide10
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem wideCapBlock03 : weightBlockCheck 3 = true := by decide +kernel
end GBLinnikPureDir7.Wide10
