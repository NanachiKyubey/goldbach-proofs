import GBLinnikHighAxisShard
import GBLinnikAxisHighBaseData
namespace GBLinnikAxisHigh
open GBLinnikHighAxisShard GBLinnikGateFree
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check0 : check 1 0 (1/60) base 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check1 : check 1 0 (1/60) base 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check2 : check 1 0 (1/60) base 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check3 : check 1 0 (1/60) base 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check4 : check 1 0 (1/60) base 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check5 : check 1 0 (1/60) base 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check6 : check 1 0 (1/60) base 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem check7 : check 1 0 (1/60) base 7=true := by decide +kernel
end GBLinnikAxisHigh
