import Goldbach.DoubleSieve6MassRuleEnumeration

/-! The three order-one rules absent from the compact225 replay. -/

namespace Goldbach.DS7.Finite

open DS6.Finite

private def firstOrderCheck (k common : ℕ) : Bool :=
  (massRule k 1).denCheck common && (momentRows k 3).all ((massRule k 1).checkMoment common)

theorem ruleD2S1_checked : firstOrderCheck 2 4 = true := by decide +kernel
theorem ruleD5S1_checked : firstOrderCheck 5 35 = true := by decide +kernel
theorem ruleD6S1_checked : firstOrderCheck 6 24 = true := by decide +kernel

private theorem firstOrderExact (n common : ℕ) (h : firstOrderCheck (n + 1) common = true) :
    ((massRule (n + 1) 1).cubature (n + 1)).Exact 3 :=
  massRule_exact_from_rows n 1 common (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2

theorem ruleD2S1_exact : ((massRule 2 1).cubature 2).Exact 3 := firstOrderExact 1 4 ruleD2S1_checked
theorem ruleD5S1_exact : ((massRule 5 1).cubature 5).Exact 3 := firstOrderExact 4 35 ruleD5S1_checked
theorem ruleD6S1_exact : ((massRule 6 1).cubature 6).Exact 3 := firstOrderExact 5 24 ruleD6S1_checked

end Goldbach.DS7.Finite
