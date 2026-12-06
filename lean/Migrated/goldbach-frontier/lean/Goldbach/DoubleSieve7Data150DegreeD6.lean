import Goldbach.DoubleSieve7Data150DegreeD6Checked
import Goldbach.DoubleSieve7Data150DegreeD6Distinct
import Goldbach.DoubleSieve7Data150DegreeD6Volume
import Goldbach.DoubleSieve7FiniteRules
import Goldbach.DoubleSieve6Data225RuleD6S2Exact
import Goldbach.DoubleSieve6Data225RuleD6S3Exact
import Goldbach.DoubleSieve6Data225RuleD6S4Exact
import Goldbach.DoubleSieve6Data225RuleD6S5Exact

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem w150D6Packets_rules : ∀ s ∈ [1, 2, 3, 4, 5], ((massRule 6 s).cubature 6).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ruleD6S1_exact
  · exact compactRuleD6S2_exact
  · exact compactRuleD6S3_exact
  · exact compactRuleD6S4_exact
  · exact compactRuleD6S5_exact

end Goldbach.DS7.Finite
